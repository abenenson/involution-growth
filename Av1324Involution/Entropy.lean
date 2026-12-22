module

public import Av1324Involution.Growth
public import Mathlib.Data.Nat.Choose.Basic

/-! # Logarithmic cost of sparse records -/

@[expose] public section
namespace Av1324Involution.Cell.Budget
open Finset Real Filter Topology

/-- Choose one label from each of j blocks of length z. -/
private theorem blocks (z j : ℕ) (hz : 0 < z) :
    z ^ j ≤ (z*j).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.choose_mul_right (Nat.succ_ne_zero j),Nat.succ_sub_one,pow_succ',Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.choose_le_choose _ (by omega)))

/-- Log of the number of coordinate sets at sparsity 1/z. -/
noncomputable def entropy (n z : ℕ) := log (fee n (n/z))

theorem nonneg (n z : ℕ) : 0 ≤ entropy n z := log_natCast_nonneg _

theorem upper (n z : ℕ) (hz : 0 < z) :
    z * entropy n z ≤ (n : ℝ) * (1 + log z) := by
  have zp : 0 < (z : ℝ) := by exact_mod_cast hz
  have fp : 0 < (fee n (n/z) : ℝ) := by exact_mod_cast fee_pos _ _
  have w := sparse_weight n (n/z) (inv_pos.mpr zp)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hz))
  have a := log_le_log (by positivity) w
  rw [log_mul fp.ne' (by positivity),log_pow,log_inv,log_pow] at a
  have b := log_le_sub_one_of_pos (show 0 < 1 + (z:ℝ)⁻¹ by positivity)
  have c : (z : ℝ) * ((n/z : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n z
  unfold entropy
  linarith only [mul_le_mul_of_nonneg_left a zp.le,
    mul_le_mul_of_nonneg_left b (show 0 ≤ (n:ℝ)*z by positivity),
    mul_le_mul_of_nonneg_right c (log_natCast_nonneg z),
    congrArg (fun x : ℝ ↦ n*x) (mul_inv_cancel₀ zp.ne')]

/-- Both the full powerset of a prefix and the block choices fit in the fee. -/
theorem lower (n z : ℕ) (hz : 0 < z) (zn : z ≤ n) :
    (n : ℝ) ≤ 4*z*entropy n z ∧ (n : ℝ)*log z ≤ 2*z*entropy n z := by
  let j := n/z
  have pos : 1 ≤ j := (Nat.le_div_iff_mul_le hz).mpr (by simpa)
  have z2 : (n:ℝ) ≤ 2*z*(j:ℝ) := by
    have a : n < z*(j+1) := Nat.lt_mul_div_succ n hz
    exact_mod_cast a.le.trans (show z*(j+1) ≤ 2*z*j by
      rw [mul_comm 2,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega))
  have bound (b : ℕ) (bp : 0 < b) (h : b^j ≤ fee n j) :
      (n:ℝ)*log b ≤ 2*z*entropy n z := by
    have hc : (b:ℝ)^j ≤ fee n j := by exact_mod_cast h
    have hp : 0 < (b:ℝ) := by exact_mod_cast bp
    have hl := log_le_log (by positivity) hc
    rw [log_pow] at hl
    exact (mul_le_mul_of_nonneg_right z2 (log_natCast_nonneg b)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl (by positivity))
  constructor
  · have cheap : 2^j ≤ fee n j := by
      have sub : (range j).powerset ⊆ sparse n j := by
        intro s hs
        have e := mem_powerset.mp hs
        exact sparse_mem (fun i hi ↦ (mem_range.mp (e hi)).trans_le (Nat.div_le_self _ _))
          ((card_le_card e).trans_eq (card_range j))
      simpa [fee] using card_le_card sub
    have e := bound 2 (by decide) cheap
    have l := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [log_inv] at l
    norm_num at e
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) n)]
  · apply bound z hz
    apply (blocks z j hz).trans
    apply (Nat.choose_le_choose _ (show z*j ≤ n from Nat.mul_div_le n z)).trans
    have sub : powersetCard j (range n) ⊆ sparse n j := by
      intro s hs
      obtain ⟨a,b⟩ := mem_powersetCard.mp hs
      exact sparse_mem (fun i hi ↦ mem_range.mp (a hi)) b.le
    simpa [fee] using card_le_card sub

/-- The asymptotic scale, measured in natural logarithms. -/
noncomputable def scale (n : ℕ) : ℝ := n * (log (log n))^2 / log n

private theorem eventually_pow (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (log x)^k ≤ x := by
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp tendsto_log_atTop).eventually
    (eventually_ge_atTop 1),eventually_gt_atTop 1] with x h hx
  have p := log_pos hx
  change 1 ≤ exp (log x) / (log x)^k at h
  rwa [exp_log (by linarith),one_le_div (by positivity)] at h

theorem large : ∀ᶠ n : ℕ in atTop,
    1 ≤ (n:ℝ) ∧ 16 ≤ log (log n) ∧ log (log n)^4 ≤ log n ∧ log (n:ℝ)^4 ≤ n := by
  have t : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have s := tendsto_log_atTop.comp t
  exact (t.eventually (eventually_ge_atTop 1)).and
    (((tendsto_log_atTop.comp s).eventually (eventually_ge_atTop 16)).and
      ((s.eventually (eventually_pow 4)).and (t.eventually (eventually_pow 4))))

end Av1324Involution.Cell.Budget
