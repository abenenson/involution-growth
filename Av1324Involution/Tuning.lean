module

public import Av1324Involution.Barrier
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # An explicit tuning for the record cost -/

@[expose] public section
namespace Av1324Involution.Cell.Budget
open Real Filter Topology

private theorem losses (n t : ℕ) (ht : 0 < t) {U : ℝ} (u : 16 ≤ U) (l : log t ≤ U) :
    t * (2*((t:ℝ)+1)*entropy n (t^2) + 2*entropy n t +
      ((n/t : ℕ) : ℝ)*log 16) ≤ 32*n*U := by
  have a := upper n t ht
  have b := upper n (t^2) (by positivity)
  rw [Nat.cast_pow,log_pow] at b
  norm_num at b
  have c : (t:ℝ) * ((n/t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n t
  have h : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have d := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) t)
    (sub_nonneg.mpr h)) (nonneg n (t^2))
  have f := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
  have g := mul_le_mul_of_nonneg_left f
    (show 0 ≤ (t:ℝ) * ((n/t : ℕ) : ℝ) by positivity)
  linarith only [a,b,c,d,g,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]

private theorem poly {n t : ℕ} (ht : 0 < t) (hn : 1 ≤ (n:ℝ))
    (u : 16 ≤ log (log n)) (c : log (n:ℝ)^4 ≤ n)
    (l : log t ≤ log (log n)) (low : 8*t*log (log n) ≤ log n) :
    levels (t^2) t ≤ n ∧
    (↑(4 + scalars (t^2) t : ℕ) : ℝ) * log ((n:ℝ)+1) * log n ≤ 8*n := by
  let B := (12*(t:ℝ)^2)^t
  have tp : 0 < (t:ℝ) := by exact_mod_cast ht
  have np := log_natCast_nonneg n
  have lb : B^2 ≤ n := by
    have k := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)
    unfold B
    apply (log_le_log_iff (by positivity) (by linarith)).mp
    rw [log_pow,log_pow,log_mul (by norm_num) (by positivity),log_pow]
    norm_num
    linarith only [low,mul_le_mul_of_nonneg_left k tp.le,mul_le_mul_of_nonneg_left l tp.le,
      mul_le_mul_of_nonneg_left u tp.le,tp]
  have p := (bounds t (t^2) (by positivity)).2.2
  have cap : (↑(4 + scalars (t^2) t : ℕ) : ℝ) ≤ 4*B := by
    unfold B
    exact_mod_cast p.2
  have lng : log ((n:ℝ)+1) ≤ 2*log n := by
    have pos : 0 < log n := by
      apply log_pos
      exact hn.lt_of_ne (by intro e; rw [← e,log_one,log_zero] at u; norm_num at u)
    have k : 2 ≤ log n := by linarith [log_le_sub_one_of_pos pos]
    have r := log_le_log (by positivity : 0 < (n:ℝ)+1)
      (by linarith : (n:ℝ)+1 ≤ 2*n)
    rw [log_mul (by norm_num) (by linarith)] at r
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have e : B * log (n:ℝ)^2 ≤ n := by nlinarith only [lb,c,sq_nonneg (B-log (n:ℝ)^2)]
  constructor
  · have f : B ≤ n := by nlinarith [sq_nonneg (B-1)]
    have b : levels (t^2) t ≤ (12*t^2)^t := by
      suffices ∀ k : ℕ, levels (t^2) k ≤ (12*t^2)^k from this t
      intro k
      induction k with
      | zero => simp [levels]
      | succ k ih =>
        rw [levels,pow_succ' (12*t^2) k]
        have g : 1 ≤ (12*t^2)^k := Nat.one_le_iff_ne_zero.mpr (by positivity)
        calc
          2*t^2*(levels (t^2) k+2) ≤ 2*t^2 * (6*(12*t^2)^k) :=
            Nat.mul_le_mul_left _ (by omega)
          _ = 12*t^2*(12*t^2)^k := by ring
    apply b.trans
    unfold B at f
    exact_mod_cast f
  · calc
      _ ≤ (4*B) * (2*log n) * log n := by
        gcongr
        exact log_nonneg (by linarith)
      _ ≤ _ := by linarith only [e]

/-- The original, larger formula meets the same order within its size threshold. -/
theorem tuning : ∀ᶠ n : ℕ in atTop, ∃ t : ℕ, 0 < t ∧ levels (t^2) t ≤ n ∧
    log (cost n t (t^2)) ≤ 1024 * scale n := by
  filter_upwards [large] with n h
  obtain ⟨a,u,b,c⟩ := h
  let N := log n
  let U := log N
  change 16 ≤ U at u
  change U^4 ≤ N at b
  have up : 0 < U := by linarith
  have big : 8*U ≤ N := by
    have h1 : U^2 ≤ U^4 := pow_le_pow_right₀ (by linarith) (by decide)
    nlinarith
  have np : 0 < N := by linarith
  let t := ⌊N/(8*U)⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr big)
  have h1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have low : 8*t*U ≤ N := by
    have f : (t:ℝ) ≤ N/(8*U) := Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ (by positivity)).mp f]
  have high : N ≤ 16*t*U := by
    have f : N/(8*U) < (t:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [(div_lt_iff₀ (by positivity)).mp f]
  have l : log t ≤ U := log_le_log (by positivity) (by nlinarith)
  obtain ⟨q,g⟩ := poly ht a u c l low
  refine ⟨t,ht,q,?_⟩
  let S := 2*((t:ℝ)+1)*entropy n (t^2) + 2*entropy n t + ((n/t : ℕ) : ℝ)*log 16
  have sp : 0 ≤ S := by
    have := nonneg n (t^2)
    have := nonneg n t
    have := log_nonneg (by norm_num : (1:ℝ) ≤ 16)
    unfold S
    positivity
  have y : t * S ≤ 32*n*U := losses n t ht u l
  have z : S*N ≤ 512*n*U^2 := by
    linarith only [mul_le_mul_of_nonneg_left high sp,mul_le_mul_of_nonneg_right y up.le]
  rw [old,expand,scale,← mul_div_assoc,le_div_iff₀ np]
  change (↑(4 + scalars (t^2) t : ℕ) * log ((n:ℝ)+1) + _ + _ + _) * N ≤ 1024*(n*U^2)
  unfold S at z
  change _ * N ≤ _ at g
  linarith only [z,g,mul_le_mul_of_nonneg_left
    (show 1 ≤ U^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) n),Nat.cast_nonneg (α := ℝ) n]

end Av1324Involution.Cell.Budget
