module

public import Av1324Involution.Skew
public import Av1324Involution.Encoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! # Fekete's lemma and the reflection lower bound -/

public section
namespace Av1324Involution
open Filter Topology

/-- Fekete's lemma for the reciprocal counts, bounded away from zero after rooting. -/
theorem ordinary_growth_rate :
    ∃ L : ℝ, 0 < L ∧ Tendsto root atTop (𝓝 L) ∧ ∀ n, root n ≤ L := by
  let u := fun n ↦ (avCount n : ℝ)⁻¹
  have hp (n : ℕ) : 0 < (avCount n : ℝ) := by exact_mod_cast avCount_pos n
  have hn (n : ℕ) : 0 ≤ u n := inv_nonneg.mpr (hp n).le
  have hs : Submultiplicative u := by
    intro i j
    dsimp [u]
    rw [← mul_inv]
    apply inv_anti₀ (mul_pos (hp i) (hp j))
    exact_mod_cast supermul i j
  have ht := hs.tendsto_lim hn
  have hr : (16 : ℝ)⁻¹ ≤ hs.lim := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ne_atTop 0] with n h
    rw [← Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 16⁻¹ by positivity) h, inv_pow]
    apply Real.rpow_le_rpow (by positivity) (inv_anti₀ (hp n) ?_) (by positivity)
    exact_mod_cast avCount_le n
  have hl := lt_of_lt_of_le (by positivity : (0 : ℝ) < 16⁻¹) hr
  have hb (n : ℕ) (h : n ≠ 0) : root n ≤ hs.lim⁻¹ := by
    simpa [root, u, Real.inv_rpow, one_div] using inv_anti₀ hl (hs.lim_le_rpow hn h)
  refine ⟨_, inv_pos.mpr hl, ?_, ?_⟩
  · unfold root
    simpa [root, u, Real.inv_rpow, one_div] using ht.inv₀ hl.ne'
  · intro n
    by_cases h : n = 0
    · simpa [h, root, avCount_1] using hb 1 one_ne_zero
    exact hb n h

/-- Root sequence of the involutions. -/
@[expose] noncomputable def invRoot (n : ℕ) : ℝ := (avInvCount n : ℝ) ^ (1 / (n : ℝ))

/-- Rounding the reflected block down costs nothing in the limit. -/
theorem reflected_limit {L : ℝ} (hp : 0 < L) (ht : Tendsto root atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (avCount (n/2) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.sqrt L)) := by
  have h : Tendsto (fun n : ℕ ↦ ((n/2 : ℕ) : ℝ) / n) atTop (𝓝 (1/2)) := by
    have t := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_mod_div_atTop_nhds_zero_nat (m := 2) (by decide))
    rw [sub_zero] at t
    refine (t.div_const 2).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have e : ((n%2 : ℕ) : ℝ) + 2 * ((n/2 : ℕ) : ℝ) = n := by
      exact_mod_cast Nat.mod_add_div n 2
    field_simp
    linarith
  rw [Real.sqrt_eq_rpow]
  refine ((ht.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))).rpow h
    (.inl hp.ne')).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hq : (0 : ℝ) < ((n/2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  dsimp [root]
  rw [← Real.rpow_mul (by positivity), ← mul_div_assoc, one_div, inv_mul_cancel₀ hq.ne']

attribute [local instance] fintypePerm

theorem invRoot_le (n : ℕ) : invRoot n ≤ root n := by
  have h : avInvCount n ≤ avCount n :=
    Fintype.card_le_of_injective (fun x : AvInv n ↦ (⟨x.val,x.property.1⟩ : Av n))
      (fun _ _ e ↦ Subtype.ext (congrArg (fun a : Av n ↦ a.val) e))
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by positivity)

/-- The lower bound holds along the entire sequence. -/
theorem involution_liminf {L : ℝ} (hp : 0 < L) (ht : Tendsto root atTop (𝓝 L)) :
    Real.sqrt L ≤ liminf invRoot atTop := by
  rw [← (reflected_limit hp ht).liminf_eq]
  apply liminf_le_liminf
  · exact .of_forall fun n ↦ Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast half_le n) (by positivity)
  · exact (reflected_limit hp ht).isBoundedUnder_ge
  · apply IsBoundedUnder.isCoboundedUnder_ge
    obtain ⟨b,hb⟩ := ht.isBoundedUnder_le
    exact ⟨b,(eventually_map.mp hb).mono fun n hn ↦ (invRoot_le n).trans hn⟩

end Av1324Involution
