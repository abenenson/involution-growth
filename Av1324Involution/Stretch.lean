module

public import Av1324Involution.Growth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Comparing conjectural stretched exponentials

The hypotheses are relative equivalents. Logarithms leave an error tending
to the logarithm of the amplitude, even when the power of n is negative.
-/

@[expose] public section
namespace Av1324Involution.Stretch
open Real Filter Topology
noncomputable section

/-- A relative equivalent with leading term L^(s n). -/
def Form (a : ℕ → ℕ) (s A μ g : ℝ) : Prop :=
  0 < A ∧ 0 < μ ∧ Tendsto (fun n : ℕ ↦
    (a n : ℝ) / (A * growth ^ (s * n) * μ ^ √(n : ℝ) * (n : ℝ) ^ g)) atTop (𝓝 1)

/-- The constant-order term after subtracting all three variable terms. -/
def remLog (a : ℕ → ℕ) (s μ g : ℝ) (n : ℕ) :=
  log (a n) - s * n * log growth - √(n : ℝ) * log μ - g * log n

variable {a : ℕ → ℕ} {s A B μ ν g h : ℝ}

theorem Form.remainder (ha : Form a s A μ g) (pos : ∀ n, 0 < a n) :
    Tendsto (remLog a s μ g) atTop (𝓝 (log A)) := by
  obtain ⟨ha,hm,t⟩ := ha
  have l := (t.log one_ne_zero).add_const (log A)
  rw [log_one,zero_add] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hl := zero_lt_one.trans one_lt_growth
  have hp := pos n
  dsimp only [remLog]
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_rpow hl,log_rpow hm,log_rpow (by positivity)]
  ring

/-- A positive square-root coefficient cannot be absorbed by any logarithmic term. -/
private theorem coefficient {c r : ℝ} {u : ℕ → ℝ} (t : Tendsto u atTop (𝓝 r))
    (le : ∀ᶠ n : ℕ in atTop, c * √(n : ℝ) ≤ g * log n + u n) : c ≤ 0 := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop := by
    simpa [sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hn
  have hl : Tendsto (fun n : ℕ ↦ log n / √(n : ℝ)) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero.comp hn
  have h := (hl.const_mul g).add (t.div_atTop hs)
  rw [mul_zero,zero_add] at h
  refine ge_of_tendsto h ?_
  filter_upwards [le,eventually_gt_atTop 0] with n he hn
  rw [← mul_div_assoc,← add_div]
  exact (le_div_iff₀ (by positivity)).mpr he

private theorem inv_pos_count (n : ℕ) : 0 < avInvCount n :=
  (avCount_pos _).trans_le (half_le n)

/-- Even reflection compares the stretched bases after cancellation of L^n. -/
theorem reflection (ha : Form avCount 1 A μ g) (hb : Form avInvCount (1/2) B ν h) :
    μ ^ (1 / √(2 : ℝ)) ≤ ν := by
  have d : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  have t := (((hb.remainder inv_pos_count).comp d).sub
    (ha.remainder avCount_pos)).add_const (h * log 2)
  have e : log μ - √2 * log ν ≤ 0 := by
    apply coefficient (g := h-g) t
    filter_upwards [eventually_gt_atTop 0] with n hn
    have cmp : avCount n ≤ avInvCount (2*n) := by simpa using half_le (2*n)
    have l := log_le_log (show 0 < (avCount n : ℝ) by exact_mod_cast avCount_pos n)
      (show (avCount n : ℝ) ≤ avInvCount (2*n) by exact_mod_cast cmp)
    dsimp only [Function.comp_apply,remLog]
    rw [Nat.cast_mul,Nat.cast_ofNat,sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    linarith
  rw [← log_le_log_iff (rpow_pos_of_pos ha.2.1 _) hb.2.1,log_rpow ha.2.1,
    one_div,inv_mul_eq_div]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- The exact log loss whose sign distinguishes the two questions. -/
def loss (n : ℕ) := log ((avInvCount n : ℝ)^2 / avCount n)

private theorem loss_eq (n : ℕ) :
    loss n = 2 * log (avInvCount n) - log (avCount n) := by
  have := avCount_pos n
  have := inv_pos_count n
  rw [loss,log_div (by positivity) (by positivity),log_pow,Nat.cast_ofNat]

/-- Full difference of logarithmic expansions, including the power of n. -/
theorem ratio (ha : Form avCount 1 A μ g) (hb : Form avInvCount (1/2) B ν h) :
    Tendsto (fun n : ℕ ↦ loss n - (2 * log ν - log μ) * √(n : ℝ) -
      (2*h-g) * log n) atTop (𝓝 (2 * log B - log A)) := by
  apply (((hb.remainder inv_pos_count).const_mul 2).sub (ha.remainder avCount_pos)).congr
  intro n
  dsimp only [remLog]
  rw [loss_eq]
  ring

/-- The one-sided polynomial bound controls the stretched base from above. -/
theorem upper (ha : Form avCount 1 A μ g) (hb : Form avInvCount (1/2) B ν h)
    (poly : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, loss n ≤ C * log n) : ν ≤ √μ := by
  obtain ⟨C,hc⟩ := poly
  have e : 2 * log ν - log μ ≤ 0 := by
    apply coefficient (g := C - (2*h-g)) (ratio ha hb).neg
    filter_upwards [hc] with n hn
    linarith
  rw [← log_le_log_iff hb.2.1 (sqrt_pos_of_pos ha.2.1),log_sqrt ha.2.1.le]
  linarith

/-- Two-sided polynomial loss is exactly cancellation of the stretched term. -/
theorem polynomial_iff (ha : Form avCount 1 A μ g) (hb : Form avInvCount (1/2) B ν h) :
    (∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |loss n| ≤ C * log n) ↔ ν = √μ := by
  constructor
  · rintro ⟨C,hc⟩
    apply le_antisymm (upper ha hb ⟨C,hc.mono fun n hn ↦ (le_abs_self _).trans hn⟩)
    have e : -(2 * log ν - log μ) ≤ 0 := by
      apply coefficient (g := C + (2*h-g)) (ratio ha hb)
      filter_upwards [hc] with n hn
      linarith [(abs_le.mp hn).1]
    rw [← log_le_log_iff (sqrt_pos_of_pos ha.2.1) hb.2.1,log_sqrt ha.2.1.le]
    linarith
  intro eq
  have e : 2 * log ν - log μ = 0 := by rw [eq,log_sqrt ha.2.1.le]; ring
  have t := ratio ha hb
  simp only [e,zero_mul,sub_zero] at t
  have hl : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1 + |2*h-g|,?_⟩
  filter_upwards [t.abs.eventually (gt_mem_nhds (lt_add_one _)),
    hl.eventually (eventually_ge_atTop (|2*log B-log A|+1))] with n hn hlog
  have hnon : 0 ≤ log (n : ℝ) := (by positivity : 0 ≤ |2*log B-log A|+1).trans hlog
  calc
    _ ≤ |loss n - (2*h-g)*log n| + |(2*h-g)*log n| := by
      simpa only [sub_add_cancel] using abs_add_le (loss n - (2*h-g)*log n) ((2*h-g)*log n)
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg hnon,add_mul,one_mul]
      exact add_le_add (hn.le.trans hlog) le_rfl

end
end Av1324Involution.Stretch
