import Av1324Involution

/-! A consumer importing only the public library. -/

open Av1324Involution Filter Topology
attribute [local instance] fintypePerm

namespace Consumer

/-- Spell out the pattern independently of the library. -/
def avoids {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    σ i < σ k → σ k < σ j → σ j < σ l → False

noncomputable def a (n : ℕ) := Nat.card {σ : Equiv.Perm (Fin n) // avoids σ}

noncomputable def b (n : ℕ) :=
  Nat.card {σ : Equiv.Perm (Fin n) // avoids σ ∧ ∀ i, σ (σ i) = i}

theorem counts : a = avCount ∧ b = avInvCount := by
  constructor
  · funext n
    change Nat.card (Av n) = Fintype.card (Av n)
    exact Nat.card_eq_fintype_card
  · funext n
    have h : (fun σ : Equiv.Perm (Fin n) ↦ avoids σ ∧ ∀ i, σ (σ i) = i) =
        (fun σ ↦ Avoids1324 σ ∧ σ * σ = 1) := by
      funext σ
      apply propext
      exact and_congr Iff.rfl ⟨fun e ↦ Equiv.ext e,fun e i ↦ DFunLike.congr_fun e i⟩
    unfold b
    rw [h]
    exact Nat.card_eq_fintype_card (α := AvInv n)

example :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n : ℕ ↦ (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ ↦ (b n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.sqrt L)) := by
  rw [counts.1,counts.2]
  exact Av1324Involution.involution_growth_rate

example : Tendsto root atTop (𝓝 growth) := tendsto_ordinary
example : Tendsto invRoot atTop (𝓝 (Real.sqrt growth)) := tendsto_involutions
example (n : ℕ) : avCount (n / 2) ≤ avInvCount n := half_le n
example : avCount 4 = 23 ∧ avInvCount 4 = 9 := ⟨avCount_4,avInvCount_4⟩

/- A half-turn reverses both coordinates, including the positions. -/
example (n : ℕ) : Nat.card {p : Av n // ∀ i, p.val i.rev = (p.val i).rev} =
    centroCount n := by
  have e (p : Av n) : (∀ i, p.val i.rev = (p.val i).rev) ↔ rc p.val = p.val := by
    constructor
    · intro h
      ext i : 1
      change (p.val i.rev).rev = p.val i
      rw [h,Fin.rev_rev]
    · intro h i
      have he := DFunLike.congr_fun h i
      simpa [rc] using congrArg Fin.rev he
  simp only [e,centroCount,Nat.card_eq_fintype_card]

example : Pattern.Eligible ![0,2,1,3] := by decide
example : ¬Pattern.Eligible ![2,1,0] := by decide
example : ¬Pattern.Eligible ![0,2,3,1] := by decide

example :
    Pattern.Rate ![0,2,1,3] false growth ∧ Pattern.Rate ![0,2,1,3] true √growth :=
  Pattern.rate_1324

example {A B μ ν g h : ℝ} (ha : Stretch.Form avCount 1 A μ g)
    (hb : Stretch.Form avInvCount (1/2) B ν h) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      |Real.log ((avInvCount n : ℝ)^2 / avCount n)| ≤ C * Real.log n) ↔ ν = √μ :=
  Stretch.polynomial_iff ha hb

end Consumer
