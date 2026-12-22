module

public import Av1324Involution.Cost
public import Av1324Involution.Limit

/-! # Growth rate of 1324-avoiding involutions -/

public section
namespace Av1324Involution

open Filter Topology


/-- The polynomial and sparse record factors can be absorbed into
any fixed factor greater than one after taking roots. -/
theorem eventually_invRoot_le {R : ℝ} (hr : 1 < R) :
    ∀ᶠ n in atTop, invRoot n ≤ R * Real.sqrt (root n) := by
  obtain ⟨t,T,ht,hT,cheap⟩ := Cell.cost_rate hr
  filter_upwards [cheap,eventually_ge_atTop (Cell.levels T t),eventually_gt_atTop 0]
    with n hc big hn
  have r0 : 0 < R := by linarith
  have cmp : (avInvCount n : ℝ)^2 ≤ (Cell.cost n t T : ℝ)^2 * avCount n := by
    exact_mod_cast Cell.finite_comparison hn ht hT big
  have bound : (avInvCount n : ℝ)^2 ≤ (R^n)^2 * avCount n :=
    cmp.trans (by gcongr)
  have pow := Real.rpow_le_rpow (by positivity) bound
    (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)
  rw [sq,sq,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast r0.le hn.ne'] at pow
  have r : 0 ≤ root n := Real.rpow_nonneg (by positivity) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt r,sq,sq]
  simpa only [invRoot,root,one_div] using pow

theorem invRoot_nonneg (n) : 0 ≤ invRoot n := Real.rpow_nonneg (by positivity) _

/-- The upper comparison holds at any limit of the ordinary root sequence. -/
theorem involution_limsup {L : ℝ} (ht : Tendsto root atTop (𝓝 L)) :
    limsup invRoot atTop ≤ Real.sqrt L := by
  have lower : IsBoundedUnder (· ≥ ·) atTop invRoot :=
    ⟨0,eventually_map.mpr (Eventually.of_forall invRoot_nonneg)⟩
  have aux (R : ℝ) (hr : 1 < R) : limsup invRoot atTop ≤ R * Real.sqrt L := by
    have h := ht.sqrt.const_mul R
    rw [← h.limsup_eq]
    exact limsup_le_limsup (eventually_invRoot_le hr) lower.isCoboundedUnder_le
      h.isBoundedUnder_le
  have t : Tendsto (fun r : ℝ ↦ r * Real.sqrt L) (𝓝[>] 1) (𝓝 (Real.sqrt L)) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).mul_const (Real.sqrt L)
  exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono fun r hr ↦ aux r hr)

/-- The involution root sequence converges to the square root of the ordinary rate. -/
theorem involution_limit {L : ℝ} (hp : 0 < L) (ht : Tendsto root atTop (𝓝 L)) :
    Tendsto invRoot atTop (𝓝 (Real.sqrt L)) := by
  refine tendsto_of_le_liminf_of_limsup_le (involution_liminf hp ht)
    (involution_limsup ht) ?_ ⟨0,eventually_map.mpr (Eventually.of_forall invRoot_nonneg)⟩
  obtain ⟨b,hb⟩ := ht.isBoundedUnder_le
  exact ⟨b,(eventually_map.mp hb).mono fun n hn ↦ (invRoot_le n).trans hn⟩

/-- Existence of the two growth constants and the square-root identity. -/
theorem involution_growth_rate :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun n : ℕ => (avCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun n : ℕ => (avInvCount n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop
        (nhds (Real.sqrt L)) := by
  obtain ⟨L,hp,ht,_⟩ := ordinary_growth_rate
  exact ⟨L,hp,ht,involution_limit hp ht⟩

/-- In particular the involution growth constant exists and is positive. -/
theorem involution_growth_exists : ∃ B : ℝ, 0 < B ∧ Tendsto invRoot atTop (𝓝 B) := by
  obtain ⟨L,hp,_,ht⟩ := involution_growth_rate
  exact ⟨_,Real.sqrt_pos.mpr hp,ht⟩


/-- The ordinary Stanley–Wilf limit, specified independently as the
supremum of all finite roots. -/
noncomputable def growth : ℝ := sSup (Set.range root)

/-- Characterization of the ordinary rate without choosing a witness. -/
theorem tendsto_ordinary : Tendsto root atTop (𝓝 growth) := by
  obtain ⟨L,_,ht,hb⟩ := ordinary_growth_rate
  have lub : IsLUB (Set.range root) L := by
    refine ⟨?_,fun x hx ↦ le_of_tendsto ht (.of_forall fun n ↦ hx ⟨n,rfl⟩)⟩
    rintro _ ⟨i,rfl⟩
    exact hb i
  rwa [growth,lub.csSup_eq (Set.range_nonempty _)]

theorem root_le_growth (n : ℕ) : root n ≤ growth := by
  obtain ⟨L,_,ht,hb⟩ := ordinary_growth_rate
  rw [tendsto_nhds_unique tendsto_ordinary ht]
  exact hb n

/-- The two-point count ensures strict growth. -/
theorem one_lt_growth : 1 < growth := by
  apply lt_of_lt_of_le _ (root_le_growth 2)
  rw [root,avCount_2]
  exact Real.one_lt_rpow (by norm_num) (by positivity)

/-- The ordinary rate controls each count without a prefactor. -/
theorem avCount_le_pow (n : ℕ) : (avCount n : ℝ) ≤ growth ^ n := by
  by_cases hn : n = 0
  · simp [hn,avCount_0]
  have h := pow_le_pow_left₀ (show 0 ≤ root n from Real.rpow_nonneg (by positivity) _)
    (root_le_growth n) n
  rwa [root,one_div,Real.rpow_inv_natCast_pow (by positivity) hn] at h

/-- Convergence of the involution roots to the square root of the supremum. -/
theorem tendsto_involutions : Tendsto invRoot atTop (𝓝 (Real.sqrt growth)) :=
  involution_limit (zero_lt_one.trans one_lt_growth) tendsto_ordinary

end Av1324Involution
