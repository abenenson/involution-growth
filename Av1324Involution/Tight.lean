module

public import Av1324Involution.Growth

/-! # A threshold-free comparison

For a shift e use bins of width e+1. Carry the last left witness through
the sweep so the outer height also gives the full left-witness count.
-/

@[expose] public section
namespace Av1324Involution.Cell.Tight
open Finset

section Propagation
variable {P : Cell} {n u v h l b c : ℕ}

/-- Propagation from a prescribed number of closings. -/
theorem propagate (h : Valid P) (uniq : ∀ a x y, P a x → P a y → x = y)
    (v n : ℕ) (hb : ∀ a x, P a x → a < n) :
    ∃ u ≤ n, Cut P u v ∧ (u = 0 ∨ ∃ x < v, P (u-1) x) := by
  classical
  let s := (Finset.range n).filter fun a ↦ ∃ x < v, P a x
  have mem {a x} (ha : P a x) (hx : x < v) : a ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb _ _ ha), x,hx,ha⟩
  by_cases hs : s.Nonempty
  · let c := s.max' hs
    obtain ⟨z,hz,hc⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
    refine ⟨c+1,hb _ _ hc,⟨fun _ _ ha hx ↦ Nat.lt_succ_of_le
      (s.le_max' _ (mem ha hx)),?_⟩,.inr ⟨z,hz,hc⟩⟩
    intro a b x y ha hy ab bc vx vy
    by_cases e : b = c
    · subst b
      have := uniq _ _ _ hy hc
      omega
    exact le_of_not_gt fun xy ↦ h ha hy hc ab (by omega) xy (by omega)
  · exact ⟨0, Nat.zero_le _,⟨fun _ _ ha hx ↦ (hs ⟨_,mem ha hx⟩).elim,
      fun _ _ _ _ _ _ _ e ↦ (Nat.not_lt_zero _ e).elim⟩,.inl rfl⟩

/-- A propagated step counts every through opening at the shared cut. -/
theorem step (A : Arm n u v h l b c) :
    ∃ b' ≤ n, ∃ u' ≤ b', ∃ h' ≤ u', ∃ B : Arm n u' u h' c b' b,
      B.head = A.next ∧ B.tail = A.rest ∧ B.chain.before u = h' := by
  classical
  have hm := A.back.matchg.flip.sub (P := A.next) (fun _ _ e ↦ e.1)
  let s := (Finset.range n).filter A.next.row
  have mem {y i} (e : A.next y i) : y ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (A.back.box e.1).2,_,e⟩
  have stop : ∃ b' ≤ n, c ≤ b' ∧ (∀ y i, A.next y i → y < b') ∧
      (b' = c ∨ ∃ y i, A.next y i ∧ b' = y+1) := by
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
      exact ⟨_,(A.back.box hi.1).2,(A.lo hi.1).2.trans (Nat.le_succ _),
        fun _ _ t ↦ Nat.lt_succ_of_le (s.le_max' _ (mem t)),.inr ⟨_,_,hi,rfl⟩⟩
    exact ⟨c,A.stop,le_rfl,fun _ _ t ↦ (hs ⟨_,mem t⟩).elim,.inl rfl⟩
  obtain ⟨b',bn,cb,hb,last⟩ := stop
  obtain ⟨u',ub,hc,lastLeft⟩ := propagate A.next_valid
     (fun _ _ _ p q ↦ hm.opening p q) u b' hb
  obtain ⟨h',hu,⟨ch⟩⟩ := chain_exists hm hc
  have sub : ∀ y a, A.next.add A.rest y a → A.tail.flip y a :=
    fun _ _ e ↦ e.elim And.left And.left
  refine ⟨b',bn,u',ub,h',hu,⟨A.next,A.rest,⟨A.back.matchg.flip.sub sub,
    A.back.free.flip.sub sub,?_⟩,A.next_valid,hc,ch,?_,fun y i e ↦ ⟨hb y i e,e.2⟩,
    last,bn,cb,A.le⟩,rfl,rfl,?_⟩
  · exact fun _ _ e ↦ (A.back.box (sub _ _ e)).symm
  · exact fun _ _ e ↦ ⟨(A.lo e.1).2,e.2⟩
  change ch.before u = h'
  apply le_antisymm (depth_le _ _)
  by_contra! lt
  change ch.before u < h' at lt
  have e := ch.arc lt
  obtain zero|⟨i,iu,hi⟩ := lastLeft
  · have := e.2.1
    omega
  have neq : ch.op (ch.before u) ≠ u'-1 := by
    intro eq
    rw [← eq] at hi
    exact (e.2.2.trans_eq (hm.opening e.1 hi)).not_gt iu
  exact (lt_irrefl _) (ch.before_iff.mpr ⟨_,_,lt,hi,iu,by have := e.2.1; omega⟩)
end Propagation

section Bins
variable {P Q S T : Cell} {u v w h g : ℕ}
variable (A : Chain P u v h) (B : Chain S w u g)
  (C : Chain Q u v h) (D : Chain T w u g)

theorem safe_of_boundaries {d e q i : ℕ} (he : 0 < e) (large : g < q * e)
    (pa : A.active = C.active) (eq : ∀ k < q, A.boundary B e k = C.boundary D e k)
    (ih : i + d < h) (keep : i ∉ A.discard B d e q) :
    Chain.Safe A C B D d (e-1) i := by
  have ih' : i < h := by omega
  constructor
  · intro lt
    by_contra! le
    exact keep (mem_union_left _ (mem_Ico.mpr ⟨by omega,by omega⟩))
  · by_contra! lt
    let k := C.profile D i / e + 1
    have low : C.profile D i < k * e := Nat.lt_mul_div_succ _ he |>.trans_eq (Nat.mul_comm _ _)
    have high : k * e ≤ C.profile D i + e := by
      unfold k
      rw [Nat.succ_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have bound : A.profile B (i+d) ≤ g := depth_le _ _
    have kq : k < q := Nat.lt_of_mul_lt_mul_right (by omega : k * e < q * e)
    have bot := (C.boundary_iff D (e := e) (k := k) ih').mpr low
    rw [← eq k kq] at bot
    have top : A.boundary B e k ≤ i+d :=
      le_of_not_gt fun l ↦ (A.boundary_iff B ih |>.mp l).not_ge (by omega)
    exact keep (mem_union_right _ (mem_biUnion.mpr
      ⟨k,mem_range.mpr kq,mem_Ico.mpr ⟨by omega,bot⟩⟩))

end Bins

section Thinning
variable {ι : Type} [Fintype ι] [Nonempty ι]
  {n u v h l b c d e u' g b' : ℕ}

theorem thin_step (A : ι → Arm n u v h l b c) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ (n+1)^3 * m ∧
    ∃ z, ∃ y, ∃ x ≤ n, ∃ B : Fin m → Arm n y u x c z b,
      (∀ i, (B i).head = (A (j i)).next) ∧ (∀ i, (B i).tail = (A (j i)).rest) ∧
      (∀ i, (B i).chain.before u = x) := by
  choose z zn y yz x xy B head tail full using fun i ↦ step (A i)
  let key (i) : Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    (⟨z i,Nat.lt_succ_of_le (zn i)⟩,⟨y i,Nat.lt_succ_of_le ((yz i).trans (zn i))⟩,
      ⟨x i,Nat.lt_succ_of_le ((xy i).trans ((yz i).trans (zn i)))⟩)
  obtain ⟨m,hm,j,hj,eq⟩ := thin key
  let : NeZero m := ⟨hm.ne'⟩
  let k := j 0
  have ex (i) : ∃ D : Arm n (y k) u (x k) c (z k) b,
      D.head = (A (j i)).next ∧ D.tail = (A (j i)).rest ∧ D.chain.before u = x k := by
    have ez : z k = z (j i) := congrArg (fun p ↦ p.1.val) (eq 0 i)
    have ey : y k = y (j i) := congrArg (fun p ↦ p.2.1.val) (eq 0 i)
    have ex : x k = x (j i) := congrArg (fun p ↦ p.2.2.val) (eq 0 i)
    rw [ez,ey,ex]
    exact ⟨B _,head _,tail _,full _⟩
  choose D dh dt df using ex
  refine ⟨m,hm,j,?_,z k,y k,x k,(xy k).trans ((yz k).trans (zn k)),D,dh,dt,df⟩
  simpa [pow_succ,mul_assoc] using hj

/-- The rounded profiles determine one common pruning, valid for every
ordered pair and every later choice of erased outer pairs. -/
theorem thin_profile (A : ι → Arm n u v h l b c) (B : ι → Arm n u' u g c b' b)
    (f : ∀ i, (B i).head = (A i).next)
    (full : ∀ i, (B i).chain.before u = g)
    (hn : h ≤ n) (gn : g ≤ n) (d q : ℕ) (he : 0 < e) (large : n < q * e) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ (n+1)^(q+1) * m ∧
    ∃ bad : Finset ℕ, bad.card ≤ d + q*d ∧
      ∀ more i k, Legal (front (A ∘ j) d bad i k) (front (B ∘ j) (e-1) more i k) := by
  let key (i) : Fin (n+1) × (Fin q → Fin (n+1)) :=
    (⟨(A i).chain.active,Nat.lt_succ_of_le ((depth_le _ _).trans hn)⟩,
      fun t ↦ ⟨(A i).chain.boundary (B i).chain e t,
        Nat.lt_succ_of_le ((depth_le _ _).trans hn)⟩)
  obtain ⟨m,hm,j,hj,eq⟩ := thin key
  let : NeZero m := ⟨hm.ne'⟩
  let bad := (A (j 0)).chain.discard (B (j 0)).chain d e q
  have bounds (i k) (t : ℕ) (lt : t < q) :
      (A (j i)).chain.boundary (B (j i)).chain e t =
      (A (j k)).chain.boundary (B (j k)).chain e t :=
    congrArg (fun z ↦ (z.2 ⟨t,lt⟩).val) (eq i k)
  have same (i) : bad = (A (j i)).chain.discard (B (j i)).chain d e q := by
    have p : (A (j 0)).chain.active = (A (j i)).chain.active :=
      congrArg (fun z ↦ z.1.val) (eq 0 i)
    unfold bad Chain.discard
    rw [p]
    congr 1
    exact biUnion_congr rfl fun t ht ↦ by rw [bounds 0 i t (mem_range.mp ht)]
  refine ⟨m,hm,j,?_,bad,Chain.discard_card _ _ _ _ _,?_⟩
  · simpa [Fintype.card_fun,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hj
  intro more i k
  have legal (a) : Legal (A a).head (B a).head := by rw [f]; exact (A a).legal
  exact splice_legal
    ((A (j i)).chain.splice (A (j k)).chain d (· ∉ bad) (A _).cut (A _).cut)
    ((B (j i)).chain.splice (B (j k)).chain (e-1) (· ∉ more) (B _).cut (B _).cut)
    (A _).cut (B _).cut (A _).front (B _).front (legal _) (legal _)
    (Chain.compatible _ _ _ _ (legal _) ((full (j i)).trans (full (j k)).symm)
      fun r rh ok ↦ safe_of_boundaries _ _ _ _ he (gn.trans_lt large)
        (congrArg (fun z ↦ z.1.val) (eq i k)) (bounds i k) rh (same i ▸ ok))

end Thinning

/-- Rounding levels at a step with k further steps available. -/
def levels (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => T * (levels T k + 2)

/-- Total number of scalar entries along a path. -/
def scalars (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 3 + (levels T (k+1) + 1) + scalars T k

/-- A small strip is recorded only once. -/
def overhead (n r T k : ℕ) :=
  (n+1) ^ (scalars T k) * (fee n (n/T)^2) ^ (k+1) * (fee n r ^ 2 * 16 ^ r)

variable {n r T k d : ℕ}

/-- A singleton bin suffices when the outgoing shift is zero. -/
theorem scale (hp : 0 < T) :
    ∃ e, 0 < e ∧ n < levels T (k+1) * e ∧ (levels T k + 2) * (e-1) ≤ n / T := by
  have hq : 0 < levels T (k+1) := by rw [levels]; positivity
  let a := n / levels T (k+1)
  refine ⟨a+1,Nat.succ_pos _,Nat.lt_mul_div_succ _ hq,?_⟩
  rw [Nat.le_div_iff_mul_le hp, Nat.add_sub_cancel]
  calc
    _ = a * levels T (k+1) := by rw [levels]; ac_rfl
    _ ≤ n := Nat.div_mul_le_self _ _

theorem overhead_le (n r T k) :
    fee n (n/T)^2 * (fee n r ^ 2 * 16 ^ r) ≤ overhead n r T k := by
  have hp := fee_pos n (n/T)
  unfold overhead
  exact Nat.mul_le_mul_right _ ((Nat.le_self_pow (by omega : k+1 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by positivity)))

theorem overhead_succ (n r T k) :
    overhead n r T (k+1) = (n+1)^3 * ((n+1)^(levels T (k+1)+1) *
      (fee n (n/T)^2 * overhead n r T k)) := by
  unfold overhead
  rw [scalars,pow_add,pow_add,pow_succ (fee n (n/T)^2)]
  ac_rfl

variable {u v h l b c : ℕ}

/-- Thin a finite family until every ordered pair has a legal splice.
The common deletion set is indexed before any vertex is removed. -/
theorem pair (hp : 0 < T)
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
    obtain ⟨e,he,large,budget⟩ := scale (n := n) (k := k) hp
    obtain ⟨a,ha,j,hj,z,y,x,hx,B,f,r',full⟩ := thin_step A
    let : NeZero a := ⟨ha.ne'⟩
    obtain ⟨p,ph,t,ht,bad,pay,legal⟩ :=
      thin_profile (A ∘ j) B f full hn hx d _ he large
    let : NeZero p := ⟨ph.ne'⟩
    have bill : d + bad.card ≤ n/T := by
      rw [Nat.add_mul,Nat.two_mul] at hd
      omega
    obtain ⟨o,oh,w,hw,op,cl⟩ := thin_lost ((A ∘ j) ∘ t) bad bill
    let : NeZero o := ⟨oh.ne'⟩
    have space : 2*n < c+b+(k+1)*(r+1) := by
      rw [Nat.succ_mul (k+1)] at room
      omega
    obtain ⟨m,hm,s,hs,Z,_⟩ := ih space budget hx ((B ∘ t) ∘ w)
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

attribute [local instance] fintypePerm

/-- Cost of the central cut, profile boundaries and all recorded erasures. -/
def cost (n t T : ℕ) := (n+1)^4 * overhead n (n/t) T t

/-- Every ordered pair in a homogeneous family is encoded, including
the two possible orientations. -/
theorem finite_comparison {n t T : ℕ} (hn : 0 < n) (ht : 0 < t) (hp : 0 < T)
    :
    avInvCount n ^ 2 ≤ cost n t T ^ 2 * avCount n := by
  classical
  let : Nonempty (AvInv n) := Fintype.card_pos_iff.mp (avInvCount_pos n)
  choose m mn u un h hn' b bn A C using center_exists hn
  let key (i) : Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    (⟨_,Nat.lt_succ_of_le (mn i)⟩,⟨_,Nat.lt_succ_of_le (un i)⟩,
      ⟨_,Nat.lt_succ_of_le (hn' i)⟩,⟨_,Nat.lt_succ_of_le (bn i)⟩)
  obtain ⟨a,ha,j,hj,eq⟩ := thin key
  let : NeZero a := ⟨ha.ne'⟩
  let k := j 0
  have ex (i) : ∃ D : Arm n (u k) (n-u k) (h k) (m k) (b k) (n-m k), Center (j i) D := by
    have em : m k = m (j i) := congrArg (fun z ↦ z.1.val) (eq 0 i)
    have eu : u k = u (j i) := congrArg (fun z ↦ z.2.1.val) (eq 0 i)
    have eh : h k = h (j i) := congrArg (fun z ↦ z.2.2.1.val) (eq 0 i)
    have eb : b k = b (j i) := congrArg (fun z ↦ z.2.2.2.val) (eq 0 i)
    rw [em,eu,eh,eb]
    exact ⟨_,C _⟩
  choose D center using ex
  have room : 2*n < m k + (n-m k) + (t+1)*(n/t+1) := by
    have lt : n < t * (n/t+1) := Nat.lt_mul_div_succ n ht
    rw [Nat.succ_mul t,Nat.add_sub_of_le (mn k),two_mul]
    exact Nat.add_lt_add_left (lt.trans_le (Nat.le_add_right _ _)) _
  obtain ⟨s,hs,w,hw,Z,_⟩ := pair hp room (d := 0) (by simp) (hn' k) D
  let : NeZero s := ⟨hs.ne'⟩
  have bound := Z.pair_le (p := j ∘ w) (fun i ↦ center (w i))
    (j.injective.comp w.injective)
  rw [Fintype.card_fin] at hw bound
  have small : avInvCount n ≤ (n+1)^4 * a := by
    simpa [avInvCount,pow_succ,mul_assoc] using hj
  have top : avInvCount n ≤ cost n t T * s := by
    rw [cost,mul_assoc]
    exact small.trans (Nat.mul_le_mul_left _ hw)
  exact (Nat.pow_le_pow_left top 2).trans
    (by rw [mul_pow]; exact Nat.mul_le_mul_left _ bound)

end Av1324Involution.Cell.Tight
