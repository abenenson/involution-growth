module

public import Av1324Involution.Mirror

/-! # A finite comparison between the two counting sequences -/

@[expose] public section
namespace Av1324Involution.Cell

attribute [local instance] fintypePerm

/-- Cost of the central cut, profile boundaries and all recorded erasures. -/
def cost (n t T : ℕ) := (n+1)^4 * overhead n (n/t) T t


theorem avInvCount_pos (n : ℕ) : 0 < avInvCount n :=
  (avCount_pos _).trans_le (half_le n)

/-- Every ordered pair in a homogeneous family is encoded, including
the two possible orientations. -/
theorem finite_comparison {n t T : ℕ} (hn : 0 < n) (ht : 0 < t) (hp : 0 < T)
    (big : levels T t ≤ n) :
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
  obtain ⟨s,hs,w,hw,Z,_⟩ := pair hp big room (d := 0) (by simp) (hn' k) D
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

end Av1324Involution.Cell
