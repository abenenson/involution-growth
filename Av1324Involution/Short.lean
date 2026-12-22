module

public import Av1324Involution.Patterns

/-! # Skew indecomposable involutions through length four

The lists are exhaustive in both directions. Exchange is the classical
prefix operation. The count identities for it are literature inputs.
-/

@[expose] public section
namespace Av1324Involution.Pattern
open Filter Topology
variable {k : ℕ}

/-- Self-inverse ranks, and a rising pair across every proper nonempty cut. -/
def Eligible (p : Fin k → Fin k) : Prop :=
  (∀ i, p (p i) = i) ∧ ∀ r : Fin k, r.val ≠ 0 → ∃ i j, i < r ∧ r ≤ j ∧ p i < p j

instance (p : Fin k → Fin k) : Decidable (Eligible p) := by unfold Eligible; infer_instance

theorem list_one (p : Fin 1 → Fin 1) : Eligible p ↔ p = id := by
  have e : p = id := Subsingleton.elim _ _
  subst p
  decide

theorem list_two (p : Fin 2 → Fin 2) : Eligible p ↔ p = id := by
  have e : p = ![p 0,p 1] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact (by decide : ∀ a b : Fin 2, Eligible ![a,b] ↔ ![a,b] = id) _ _

theorem list_three (p : Fin 3 → Fin 3) :
    Eligible p ↔ p = id ∨ p = ![0,2,1] ∨ p = ![1,0,2] := by
  have e : p = ![p 0,p 1,p 2] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact (by decide +kernel : ∀ a b c : Fin 3, Eligible ![a,b,c] ↔
    ![a,b,c] = id ∨ ![a,b,c] = ![0,2,1] ∨ ![a,b,c] = ![1,0,2]) _ _ _

theorem list_four (p : Fin 4 → Fin 4) :
    Eligible p ↔ p = id ∨ p = ![1,0,2,3] ∨ p = ![0,1,3,2] ∨ p = ![1,0,3,2] ∨
      p = ![2,1,0,3] ∨ p = ![0,3,2,1] ∨ p = ![0,2,1,3] := by
  have e : p = ![p 0,p 1,p 2,p 3] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact (by decide +kernel : ∀ a b c d : Fin 4, let q := ![a,b,c,d]
    Eligible q ↔ q = id ∨ q = ![1,0,2,3] ∨ q = ![0,1,3,2] ∨ q = ![1,0,3,2] ∨
      q = ![2,1,0,3] ∨ q = ![0,3,2,1] ∨ q = ![0,2,1,3]) _ _ _ _

/-- Reverse an initial identity block on the smallest letters. -/
def Exchange (p q : Fin k → Fin k) (t : ℕ) : Prop :=
  (∀ i, p (p i) = i) ∧ 0 < t ∧ t < k ∧
    ∀ i, if i.val < t then p i = i ∧ (q i).val + i.val + 1 = t else q i = p i

instance (p q : Fin k → Fin k) (t : ℕ) : Decidable (Exchange p q t) := by
  unfold Exchange
  infer_instance

/-- The count-preservation input, restricted to the lengths in question. -/
def Preserves (b : Bool) : Prop :=
  ∀ {k : ℕ}, k ≤ 4 → ∀ (p q : Fin k → Fin k) (t : ℕ), Exchange p q t → count p b = count q b

theorem reduce_three (b : Bool) (h_ext : Preserves b) (p : Fin 3 → Fin 3) (hp : Eligible p) :
    count p b = count (id : Fin 3 → Fin 3) b := by
  have e := (h_ext (by decide : 3 ≤ 4) id ![1,0,2] 2 (by decide)).symm
  rcases (list_three p).mp hp with rfl | rfl | rfl
  · rfl
  · rw [← turn_count,show turn ![0,2,1] = ![1,0,2] by decide]
    exact e
  · exact e

theorem reduce_four (b : Bool) (h_ext : Preserves b) (p : Fin 4 → Fin 4) (hp : Eligible p)
    (other : p ≠ ![0,2,1,3]) : count p b = count (id : Fin 4 → Fin 4) b := by
  have e := (h_ext le_rfl id ![1,0,2,3] 2 (by decide)).symm
  have f := (h_ext le_rfl id ![2,1,0,3] 3 (by decide)).symm
  have g : count ![0,1,3,2] b = count (id : Fin 4 → Fin 4) b := by
    rw [← turn_count,show turn ![0,1,3,2] = ![1,0,2,3] by decide]
    exact e
  rcases (list_four p).mp hp with rfl | rfl | rfl | rfl | rfl | rfl | bad
  · rfl
  · exact e
  · exact g
  · exact (h_ext le_rfl ![0,1,3,2] ![1,0,3,2] 2 (by decide)).symm.trans g
  · exact f
  · rw [← turn_count,show turn ![0,3,2,1] = ![2,1,0,3] by decide]
    exact f
  · exact (other bad).elim

end Av1324Involution.Pattern
