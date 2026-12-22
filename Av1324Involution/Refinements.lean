module

public import Av1324Involution.Fixed
public import Av1324Involution.Tuning
public import Av1324Involution.Sharp

/-! # Quantitative comparison and prescribed fixed points

The sharper finite comparison is `Cell.Tight.finite_comparison`.
The growth rate with prescribed fixed points is `tendsto_fixed`.
The optimum below is for the charged formula alone.
-/

public section
namespace Av1324Involution
open Filter Topology Real

attribute [local instance] fintypePerm

/-- Instance-independent ordinary count. -/
theorem avCount_eq_natCard (n : ℕ) : avCount n = Nat.card (Av n) :=
  Nat.card_eq_fintype_card.symm

/-- Instance-independent involution count. -/
theorem avInvCount_eq_natCard (n : ℕ) : avInvCount n = Nat.card (AvInv n) :=
  Nat.card_eq_fintype_card.symm

/-- Any positive exponential slack suffices at all large sizes. -/
theorem eventual_comparison {R : ℝ} (hr : 1 < R) :
    ∀ᶠ n : ℕ in atTop, (avInvCount n : ℝ)^2 ≤ (R^n)^2 * avCount n := by
  obtain ⟨t,T,ht,hT,cheap⟩ := Cell.cost_rate hr
  filter_upwards [cheap,eventually_ge_atTop (Cell.levels T t),eventually_gt_atTop 0]
    with n hc big hn
  have cmp : (avInvCount n : ℝ)^2 ≤ (Cell.cost n t T : ℝ)^2 * avCount n := by
    exact_mod_cast Cell.finite_comparison hn ht hT big
  exact cmp.trans (by gcongr)

open Cell

/-- Lower bound for every tuning of the smaller formula. A single admissible
tuning of the larger formula realizes the upper bound for both. -/
theorem optimal_record_cost : ∀ᶠ n : ℕ in atTop,
    (∀ t T : ℕ, 0 < t → 0 < T →
      Budget.scale n ≤ 64 * log (Tight.cost n t T) ∧
      log (Tight.cost n t T) ≤ log (cost n t T)) ∧
    ∃ t : ℕ, 0 < t ∧ levels (t^2) t ≤ n ∧ log (cost n t (t^2)) ≤ 1024 * Budget.scale n := by
  filter_upwards [Budget.barrier,Budget.tuning] with n lo hi
  refine ⟨fun t T ht hp ↦ ⟨lo t T ht hp,log_le_log ?_ ?_⟩,hi⟩
  · rw [Budget.tight]
    exact Budget.positive _ _ _ _
  exact_mod_cast Budget.monotone n t T

/-- Same-length comparison with an explicit exponent. -/
theorem quantitative_comparison : ∀ᶠ n : ℕ in atTop,
    (avInvCount n : ℝ) ≤ √(avCount n : ℝ) * exp (1024 * Budget.scale n) := by
  filter_upwards [Budget.tuning,eventually_gt_atTop 0] with n tune hn
  obtain ⟨t,ht,big,b⟩ := tune
  have pos : 0 < (cost n t (t^2) : ℝ) := by rw [Budget.old]; exact Budget.positive _ _ _ _
  have le := (log_le_iff_le_exp pos).mp b
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),mul_comm]
  have cmp : (avInvCount n : ℝ)^2 ≤ (cost n t (t^2) : ℝ)^2 * avCount n := by
    exact_mod_cast finite_comparison hn ht (by positivity) big
  exact cmp.trans (by gcongr)

/-- Uniform version using only the ordinary growth constant. -/
theorem quantitative_growth : ∀ᶠ n : ℕ in atTop,
    (avInvCount n : ℝ) ≤ (√growth)^n * exp (1024 * Budget.scale n) := by
  filter_upwards [quantitative_comparison] with n h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_sqrt (by positivity),← pow_mul,mul_comm n,pow_mul,
    sq_sqrt (zero_lt_one.trans one_lt_growth).le]
  exact avCount_le_pow n

/-- At length 16d+11 the revised scale uses width d+1 and shift d.
The two sweeps of `Cell.Sharp.Side.sweep` stop after one continuation with
identical profile records and identical coordinate losses. -/
theorem sharp_records (d : ℕ) (hd : 0 < d) :
    let X := Sharp.X d
    let Y := Sharp.Y d
    let n := 16*d+11
    let a := X.inner hd
    let b := Y.inner hd
    let s := X.outer hd
    let t := Y.outer hd
    n / Tight.levels 2 2 = d ∧ n / 2 < n-(8*d+3) ∧ n-(8*d+8) ≤ n/2 ∧
    a.active = b.active ∧ s.before (8*d+9) = t.before (8*d+9) ∧
    a.profile s 0 = d ∧ b.profile t 0 = 0 ∧
    (∀ k, a.boundary s (d+1) k = b.boundary t (d+1) k) ∧
    a.discard s 0 (d+1) 16 = ∅ ∧ b.discard t 0 (d+1) 16 = ∅ ∧
    s.lostOp d ∅ = t.lostOp d ∅ ∧ s.lostCl d ∅ = t.lostCl d ∅ := by
  dsimp only
  have q : Tight.levels 2 2 = 16 := by decide
  rw [q]
  exact ⟨by omega,by omega,by omega,by rw [Sharp.Side.active,Sharp.Side.active],
    by rw [Sharp.Side.beta,Sharp.Side.beta],(Sharp.X d).profile hd,(Sharp.Y d).profile hd,
    (Sharp.X d).boundaries (Sharp.Y d) hd,by simp,by simp,(Sharp.X d).lost (Sharp.Y d) hd⟩

end Av1324Involution
