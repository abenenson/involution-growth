module

public import Av1324Involution.Thin

/-! # Finite pair encoding of an arbitrary arm -/

@[expose] public section
namespace Av1324Involution.Cell

open Finset

/-- Rounding levels at a step with k further steps available. -/
def levels (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * T * (levels T k + 2)

/-- Total number of scalar entries along a path. -/
def scalars (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 3 + (levels T (k+1) + 2) + scalars T k

/-- A small strip is recorded only once. -/
def overhead (n r T k : ℕ) :=
  (n+1) ^ (scalars T k) * (fee n (n/T)^2) ^ (k+1) * (fee n r ^ 2 * 16 ^ r)

variable {n r T k d : ℕ}


theorem scale (hp : 0 < T) (big : levels T (k+1) ≤ n) :
    levels T k ≤ n ∧ ∃ e, 0 < e ∧ n < levels T (k+1) * e ∧
      (levels T k + 2) * e ≤ n / T := by
  have hq : 0 < levels T (k+1) := by rw [levels]; positivity
  let a := n / levels T (k+1)
  have ha : 1 ≤ a := (Nat.le_div_iff_mul_le hq).mpr (by simpa)
  refine ⟨le_trans ?_ big,a+1,by omega,Nat.lt_mul_div_succ _ hq,?_⟩
  · rw [levels]
    exact le_trans (by omega : levels T k ≤ levels T k + 2)
      (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.le_div_iff_mul_le hp]
  calc
    _ ≤ (levels T k + 2) * (2*a) * T := by gcongr; omega
    _ = a * levels T (k+1) := by rw [levels]; ac_rfl
    _ ≤ n := Nat.div_mul_le_self _ _

theorem overhead_le (n r T k) :
    fee n (n/T)^2 * (fee n r ^ 2 * 16 ^ r) ≤ overhead n r T k := by
  have hp := fee_pos n (n/T)
  unfold overhead
  exact Nat.mul_le_mul_right _ ((Nat.le_self_pow (by omega : k+1 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

theorem overhead_succ (n r T k) :
    overhead n r T (k+1) = (n+1)^3 * ((n+1)^(levels T (k+1)+2) *
      (fee n (n/T)^2 * overhead n r T k)) := by
  unfold overhead
  rw [scalars,pow_add,pow_add,pow_succ (fee n (n/T)^2)]
  ac_rfl

variable {u v h l b c : ℕ}

/-- Thin a finite family until every ordered pair has a legal splice.
The common deletion set is indexed before any vertex is removed. -/
theorem pair (hp : 0 < T) (big : levels T k ≤ n)
    (room : 2*n < l+c+(k+1)*(r+1)) (hd : (levels T k+2)*d ≤ n/T)
    (hn : h ≤ n) {ι : Type} [Fintype ι] [Nonempty ι] (A : ι → Arm n u v h l b c) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ overhead n r T k * m ∧
      ∃ Z : Paired (A ∘ j) d, d = 0 → Z.bad = ∅ := by
  induction k generalizing u v h l b c d ι
  all_goals
    by_cases short : b-l ≤ r
    · have bound : d + (∅ : Finset ℕ).card ≤ n/T := by
        rw [card_empty,add_zero]
        exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hd
      obtain ⟨a,ha,j,hj,op,cl⟩ := thin_lost A _ bound
      let : NeZero a := ⟨ha.ne'⟩
      have plot (i) : Plot n (A (j i)).next :=
        ⟨(A _).back.matchg.flip.sub fun _ _ t ↦ t.1,
          (A _).back.free.flip.sub fun _ _ t ↦ t.1,fun _ _ t ↦ ((A _).back.box t.1).symm⟩
      have cap (i) : (slots n (A (j i)).next.col).card ≤ r := by
        refine (card_le_card (t := Ico l b) ?_).trans (by rw [Nat.card_Ico]; exact short)
        intro x hx
        obtain ⟨_,e⟩ := (mem_cols (plot i) x).mp hx
        exact mem_Ico.mpr ⟨((A _).lo e.1).1,e.2⟩
      obtain ⟨m,hm,w,hw,same⟩ := small _ plot cap
      let : NeZero m := ⟨hm.ne'⟩
      obtain ⟨Z,hZ⟩ := Paired.finish (A := A ∘ (w.trans j))
        (fun i t ↦ op (w i) (w t)) (fun i t ↦ cl (w i) (w t)) same
      rw [Fintype.card_fin] at hw
      refine ⟨m,hm,w.trans j,?_,Z,fun _ ↦ hZ⟩
      apply le_trans _ (Nat.mul_le_mul_right m (overhead_le _ _ _ _))
      rw [mul_assoc]
      exact hj.trans (Nat.mul_le_mul_left _ hw)


  next =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := (A i).le
    have := (A i).stop
    rw [zero_add,one_mul] at room
    omega
  next k ih _ _ =>
    obtain ⟨smallN,e,he,large,budget⟩ := scale hp big
    obtain ⟨a,ha,j,hj,z,y,x,hx,B,f,r'⟩ := thin_step A
    let : NeZero a := ⟨ha.ne'⟩
    obtain ⟨p,ph,t,ht,bad,pay,legal⟩ :=
      thin_profile (A ∘ j) B f hn hx d _ he large
    let : NeZero p := ⟨ph.ne'⟩
    have bill : d + bad.card ≤ n/T := by
      rw [Nat.add_mul,Nat.two_mul] at hd
      omega
    obtain ⟨o,oh,w,hw,op,cl⟩ := thin_lost ((A ∘ j) ∘ t) bad bill
    let : NeZero o := ⟨oh.ne'⟩
    have space : 2*n < c+b+(k+1)*(r+1) := by
      rw [Nat.succ_mul (k+1)] at room
      omega
    obtain ⟨m,hm,s,hs,Z,_⟩ := ih smallN space budget hx ((B ∘ t) ∘ w)
    let emb := ((s.trans w).trans t).trans j
    obtain ⟨Y,hY⟩ := Paired.extend (A := A ∘ emb) Z
      (fun i ↦ f (t (w (s i)))) (fun i ↦ r' (t (w (s i))))
      (fun i l ↦ op (s i) (s l)) (fun i l ↦ cl (s i) (s l))
      (fun i l ↦ legal _ (w (s i)) (w (s l)))
    refine ⟨m,hm,emb,?_,Y,fun eq ↦ ?_⟩
    · rw [Fintype.card_fin] at ht hw hs
      rw [overhead_succ,mul_assoc,mul_assoc,mul_assoc]
      exact hj.trans (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _
        (hw.trans (Nat.mul_le_mul_left _ hs)))))
    · rw [hY]
      rw [eq,mul_zero,add_zero] at pay
      exact card_eq_zero.mp (Nat.eq_zero_of_le_zero pay)

end Av1324Involution.Cell
