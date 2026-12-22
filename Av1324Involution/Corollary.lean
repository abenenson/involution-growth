module

public import Av1324Involution.Short
public import Mathlib.Tactic.IntervalCases

/-! # Combining the known monotone cases with the 1324 limit

The two instances of prefix exchange and four published scalar rates are
explicit arguments of `short_patterns`. None of the 1324 results uses them.
-/

@[expose] public section
namespace Av1324Involution.Pattern
open Filter Topology
variable {k : ℕ}

/-- Ordinary (false) or involution (true) root limit. -/
def Rate (p : Fin k → Fin k) (b : Bool) (L : ℝ) :=
  Tendsto (fun n ↦ (count p b n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)

theorem rate_one (b : Bool) : Rate (id : Fin 1 → Fin 1) b 0 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [count_one b hn,Nat.cast_zero,Real.zero_rpow (by positivity : (1 : ℝ) / n ≠ 0)]

theorem rate_two (b : Bool) : Rate (id : Fin 2 → Fin 2) b 1 := by
  simp [Rate,count_two]

theorem rate_1324 : Rate ![0,2,1,3] false growth ∧ Rate ![0,2,1,3] true √growth := by
  simp only [Rate,count_1324,Bool.false_eq_true,↓reduceIte]
  exact ⟨tendsto_ordinary,tendsto_involutions⟩

/-- Corollary 3. The six inputs are Backelin–West–Xin, Jaggard, the Catalan
and central binomial rates and the Regev and Motzkin rates, respectively. -/
theorem short_patterns (h_ext_ord : Preserves false) (h_ext_inv : Preserves true)
    (h_ext_catalan : Rate (id : Fin 3 → Fin 3) false 4)
    (h_ext_binomial : Rate (id : Fin 3 → Fin 3) true 2)
    (h_ext_regev : Rate (id : Fin 4 → Fin 4) false 9)
    (h_ext_motzkin : Rate (id : Fin 4 → Fin 4) true 3)
    (p : Fin k → Fin k) (pos : 0 < k) (small : k ≤ 4) (hp : Eligible p) :
    ∃ L : ℝ, Rate p false L ∧ Rate p true √L := by
  interval_cases k
  · rw [(list_one p).mp hp]
    exact ⟨0,rate_one _,by rw [Real.sqrt_zero]; exact rate_one _⟩
  · rw [(list_two p).mp hp]
    exact ⟨1,rate_two _,by rw [Real.sqrt_one]; exact rate_two _⟩
  · refine ⟨4,?_⟩
    rw [show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    unfold Rate
    rw [reduce_three false h_ext_ord p hp,reduce_three true h_ext_inv p hp]
    exact ⟨h_ext_catalan,h_ext_binomial⟩
  · by_cases h : p = ![0,2,1,3]
    · subst p
      exact ⟨growth,rate_1324⟩
    refine ⟨9,?_⟩
    rw [show √(9 : ℝ) = 3 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    unfold Rate
    rw [reduce_four false h_ext_ord p hp h,reduce_four true h_ext_inv p hp h]
    exact ⟨h_ext_regev,h_ext_motzkin⟩

end Av1324Involution.Pattern
