module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Fintype.Prod

/-! # Permutations and involutions avoiding 1324

The four witnesses are ordered positions. The inequalities on their images
specify the classical pattern, with no adjacency condition.
-/

@[expose] public section
namespace Av1324Involution

/-- No subsequence with relative order 1324. -/
def Avoids1324 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → σ i < σ k → σ k < σ j → σ j < σ l → False

instance {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (Avoids1324 σ) :=
  inferInstanceAs (Decidable (∀ i j k l, i < j → j < k → k < l →
    σ i < σ k → σ k < σ j → σ j < σ l → False))

/-- The ordinary avoidance class at size n. -/
abbrev Av (n : ℕ) := {σ : Equiv.Perm (Fin n) // Avoids1324 σ}

/-- The involutions in the avoidance class at size n. -/
abbrev AvInv (n : ℕ) := {σ : Equiv.Perm (Fin n) // Avoids1324 σ ∧ σ * σ = 1}

attribute [local instance] fintypePerm

/-- Number of avoiding permutations. -/
def avCount (n : ℕ) : ℕ := Fintype.card (Av n)

/-- Number of avoiding involutions. -/
def avInvCount (n : ℕ) : ℕ := Fintype.card (AvInv n)

end Av1324Involution
