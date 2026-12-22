module

public import Av1324Involution.Finite
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith

/-! # Subexponential cost of the pairing records -/

public section
namespace Av1324Involution.Cell
open Filter Topology Finset


/-- A weighted sum over all subsets bounds the number of small subsets. -/
theorem sparse_weight (n k : ℕ) {x : ℝ} (hx : 0 < x) (x1 : x ≤ 1) :
    (fee n k : ℝ) * x^k ≤ (1+x)^n := by
  calc
    _ = ∑ _s ∈ sparse n k, x^k := by simp [fee]
    _ ≤ ∑ s ∈ sparse n k, x^s.card := sum_le_sum fun s hs ↦
      pow_le_pow_of_le_one hx.le x1 (mem_filter.mp hs).2
    _ ≤ ∑ s ∈ (range n).powerset, x^s.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = _ := by simpa using (prod_one_add (f := fun _ : ℕ ↦ x) (range n)).symm

private theorem near {R : ℝ} (hr : 1 < R) (p : ℕ) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ (1+x)^p < R := by
  have t : Tendsto (fun x : ℝ ↦ (1+x)^p) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).pow p
  have l : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  exact (eventually_mem_nhdsWithin.and (l.and (t.eventually (gt_mem_nhds hr)))).exists

/-- For fixed multiplicity and fixed per-deletion cost, choose a small
enough deletion fraction before taking n to infinity. -/
theorem sparse_rate {R D : ℝ} (hr : 1 < R) (hd : 0 < D) (p : ℕ) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, (fee n (n/t) : ℝ)^p * D^(n/t) ≤ R^n := by
  obtain ⟨x,hx,x1,lt⟩ := near hr p
  let y := (1+x)^p
  have hy : 0 < y := by unfold y; positivity
  have h : 1 < R/y := (one_lt_div hy).mpr lt
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt (D / x^p) h
  let t := a+1
  have bound : D/x^p ≤ (R/y)^t :=
    ha.le.trans (pow_le_pow_right₀ h.le (Nat.le_succ _))
  refine ⟨t,Nat.succ_pos _,fun n ↦ ?_⟩
  let k := n/t
  have first : ((fee n k : ℝ) * x^k)^p ≤ y^n := by
    unfold y
    rw [← pow_mul, mul_comm p n, pow_mul]
    gcongr
    exact sparse_weight _ _ hx x1
  have second : (D/x^p)^k ≤ (R/y)^n := by
    apply le_trans (pow_le_pow_left₀ (by positivity) bound k)
    rw [← pow_mul]
    exact pow_le_pow_right₀ h.le (Nat.mul_div_le _ _)
  calc
    _ = ((fee n k : ℝ) * x^k)^p * (D/x^p)^k := by
      change (fee n k : ℝ)^p * D^k = _
      rw [mul_pow,div_pow,← pow_mul,← pow_mul,mul_comm k p]
      rw [mul_assoc,mul_div_cancel₀ _ (by positivity : x^(p*k) ≠ 0)]
    _ ≤ y^n * (R/y)^n := mul_le_mul first second (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow,mul_div_cancel₀ _ hy.ne']

theorem poly_rate {R : ℝ} (hr : 1 < R) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^p ≤ R^n := by
  have hR : 0 < R := by linarith
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt p hr).comp
    (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (gt_mem_nhds (inv_pos.mpr hR))] with n hn
  change ((↑(n+1 : ℕ) : ℝ)^p / R^(n+1)) < R⁻¹ at hn
  rw [Nat.cast_add,Nat.cast_one,div_lt_iff₀ (by positivity),pow_succ,mul_comm (R^n),
    inv_mul_cancel_left₀ hR.ne'] at hn
  exact hn.le

/-- The total multiplicative cost has arbitrarily small exponential rate. -/
theorem cost_rate {R : ℝ} (hr : 1 < R) :
    ∃ t T : ℕ, 0 < t ∧ 0 < T ∧ ∀ᶠ n : ℕ in atTop, (cost n t T : ℝ) ≤ R^n := by
  obtain ⟨x,hx,_,lt⟩ := near hr 3
  have h : 1 < 1+x := by linarith
  obtain ⟨t,ht,strip⟩ := sparse_rate h (by norm_num : (0:ℝ) < 16) 2
  obtain ⟨T,hT,erased⟩ := sparse_rate h (by norm_num : (0:ℝ) < 1) (2*(t+1))
  refine ⟨t,T,ht,hT,?_⟩
  filter_upwards [poly_rate h (4+scalars T t)] with n hn
  have e := erased n
  rw [one_pow,mul_one,pow_mul] at e
  unfold cost overhead
  push_cast
  rw [← mul_assoc,← mul_assoc (((n:ℝ)+1)^4) (((n:ℝ)+1)^scalars T t),← pow_add]
  apply le_trans (mul_le_mul (mul_le_mul hn e (by positivity) (by positivity))
    (strip n) (by positivity) (by positivity))
  rw [← mul_pow,← mul_pow,← sq,← pow_succ]
  exact pow_le_pow_left₀ (by positivity) lt.le _

end Av1324Involution.Cell
