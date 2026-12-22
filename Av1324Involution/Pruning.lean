module

public import Av1324Involution.Shift
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Coarse profiles and pruning

Record one boundary for each level of the rounded profile.
Discard indices whose incoming shift straddles a boundary.
This counts sharp jumps with no regularity assumption on the profile.
-/

@[expose] public section
namespace Av1324Involution.Cell.Chain
open Finset

variable {P Q S T : Cell} {u v w h g : ℕ}
variable (A : Chain P u v h) (B : Chain S w u g)
  (C : Chain Q u v h) (D : Chain T w u g)

/-- A boundary in the rounded profile, at a multiple of the outgoing shift. -/
noncomputable def boundary (e k : ℕ) := depth h fun i ↦ A.profile B i < k * e

theorem boundary_iff {i e k} (ih : i < h) :
    i < A.boundary B e k ↔ A.profile B i < k * e := by
  rw [boundary,lt_depth]
  constructor
  · rintro ⟨j,jh,lt,ij⟩
    rcases ij.eq_or_lt with rfl|lt'
    · exact lt
    exact lt_of_le_of_lt (B.before_mono (A.inc lt' jh).le) lt
  · exact fun lt ↦ ⟨i,ih,lt,le_rfl⟩

/-- The discarded right indices are in intervals immediately before
one of the recorded boundaries, including the activation boundary. -/
noncomputable def discard (d e q : ℕ) : Finset ℕ :=
  Ico (A.active-d) A.active ∪ (range q).biUnion fun k ↦
    Ico (A.boundary B e k - d) (A.boundary B e k)

theorem discard_card (d e q : ℕ) :
    (A.discard B d e q).card ≤ d + q * d := by
  unfold discard
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_biUnion_le.trans ?_))
  · rw [Nat.card_Ico]
    omega
  · refine (Finset.sum_le_sum (g := fun _ ↦ d) ?_).trans_eq (by simp)
    intro k _
    rw [Nat.card_Ico]
    omega

/-- No through pair in the unshifted centre is discarded. -/
@[simp] theorem discard_zero (e q) : A.discard B 0 e q = ∅ :=
  Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa using A.discard_card B 0 e q))

theorem safe_of_boundaries {d e q i : ℕ} (he : 0 < e) (large : g < q * e)
    (pa : A.active = C.active) (eq : ∀ k < q, A.boundary B e k = C.boundary D e k)
    (ih : i + d < h) (keep : i ∉ A.discard B d e q) :
    Safe A C B D d e i := by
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

end Av1324Involution.Cell.Chain
