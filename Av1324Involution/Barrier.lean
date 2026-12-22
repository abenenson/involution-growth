module

public import Av1324Involution.Entropy
public import Av1324Involution.Tight

/-! # The unavoidable cost of tuning the record formula -/

@[expose] public section
namespace Av1324Involution.Cell.Budget
open Real Filter Topology

/-- Both versions of the sweep have the same sparse factors. -/
def bill (n t T p : ℕ) :=
  (n+1)^p * (fee n (n/T)^2)^(t+1) * (fee n (n/t)^2 * 16^(n/t))

theorem old (n t T : ℕ) : cost n t T = bill n t T (4 + scalars T t) := by
  unfold cost overhead bill
  rw [pow_add (n+1) 4]
  ac_rfl

theorem tight (n t T : ℕ) : Tight.cost n t T = bill n t T (4 + Tight.scalars T t) := by
  unfold Tight.cost Tight.overhead bill
  rw [pow_add (n+1) 4]
  ac_rfl

theorem positive (n t T p : ℕ) : 0 < (bill n t T p : ℝ) := by
  have := fee_pos n (n/t)
  have := fee_pos n (n/T)
  unfold bill
  positivity

theorem expand (n t T p : ℕ) :
    log (bill n t T p) = p*log ((n:ℝ)+1) + 2*(t+1)*entropy n T +
      2*entropy n t + ((n/t : ℕ) : ℝ)*log 16 := by
  have a := fee_pos n (n/t)
  have b := fee_pos n (n/T)
  unfold bill entropy
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,log_pow]
  push_cast
  ring

theorem compare (t T : ℕ) :
    Tight.levels T t ≤ levels T t ∧ Tight.scalars T t ≤ scalars T t := by
  induction t with
  | zero => simp [Tight.levels,Tight.scalars,levels,scalars]
  | succ k ih =>
    have a : Tight.levels T (k+1) ≤ levels T (k+1) := by
      rw [Tight.levels,levels]
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [Tight.scalars,scalars]
    omega

theorem bounds (t T : ℕ) (hp : 0 < T) :
    T^t ≤ Tight.levels T t ∧ Tight.levels T t ≤ 4 + Tight.scalars T t ∧
    levels T t ≤ 4 + scalars T t ∧ 4 + scalars T t ≤ 4*(12*T)^t := by
  induction t with
  | zero => simp [Tight.levels,Tight.scalars,levels,scalars]
  | succ k ih =>
    rw [Tight.scalars,scalars,Tight.levels,levels,pow_succ',pow_succ']
    refine ⟨Nat.mul_le_mul_left _ (by omega),by omega,by omega,?_⟩
    have a := Nat.mul_le_mul_left T ih.2.2.1
    have b := Nat.mul_le_mul_left (12*T) ih.2.2.2
    have c := Nat.mul_le_mul_right (4+scalars T k) hp
    nlinarith only [a,b,c,hp]

theorem monotone (n t T : ℕ) : Tight.cost n t T ≤ cost n t T := by
  rw [tight,old]
  unfold bill
  have h := (compare t T).2
  gcongr

/-- A cheap sparse factor forces a large denominator. -/
private theorem expensive {n z : ℕ} {N U : ℝ} (u : 16 ≤ U)
    (big : U^4 ≤ N) (hz : 0 < z) (zn : z ≤ n)
    (cheap : 64 * entropy n z * N < n * U^2) :
    N ≤ (z:ℝ)^2 := by
  have a := (lower n z hz zn).1
  have un : 0 < U := by linarith
  have nn : 0 < N := lt_of_lt_of_le (by positivity) big
  have h : 16 * N < z * U^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ 16*N by positivity),
      mul_lt_mul_of_pos_left cheap (show 0 < (z:ℝ) by positivity)]
  apply le_of_mul_le_mul_right _ nn
  calc
    N*N ≤ ((z:ℝ)*U^2)^2 := by rw [← sq]; gcongr; linarith
    _ = (z:ℝ)^2 * U^4 := by ring
    _ ≤ _ := by gcongr

/-- Uniform in both tuning parameters, even above the old size threshold. -/
theorem barrier : ∀ᶠ n : ℕ in atTop, ∀ t T : ℕ, 0 < t → 0 < T →
    scale n ≤ 64 * log (Tight.cost n t T) := by
  filter_upwards [large] with n h
  obtain ⟨a,u,b,c⟩ := h
  intro t T ht hp
  let N := log n
  let U := log N
  change 16 ≤ U at u
  change U^4 ≤ N at b
  change N^4 ≤ n at c
  have un : 0 < U := by linarith
  have u1 : 1 ≤ U := by linarith
  have u2 : U^2 ≤ N := (pow_le_pow_right₀ u1 (by decide : 2 ≤ 4)).trans b
  have nn : 1 ≤ N := (one_le_pow₀ u1).trans u2
  have np : 0 < N := by linarith
  have small : N ≤ n := (le_self_pow₀ nn (by decide : 4 ≠ 0)).trans c
  let C := log (Tight.cost n t T)
  have h0 := bounds t T hp
  have q : (T:ℝ)^t ≤ (4+Tight.scalars T t : ℕ) := by
    exact_mod_cast h0.1.trans h0.2.1
  have aux : (T:ℝ)^t ≤ C ∧ entropy n T ≤ C ∧ entropy n t ≤ C := by
    have l : 1 ≤ log ((n:ℝ)+1) := nn.trans (log_le_log (by linarith) (by linarith))
    have k := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ)
      (4 + Tight.scalars T t))
    have x := nonneg n T
    have y := nonneg n t
    have z := mul_nonneg (Nat.cast_nonneg (α := ℝ) (n/t)) (log_nonneg (by norm_num : (1:ℝ) ≤ 16))
    unfold C
    rw [tight,expand]
    constructor
    · linarith only [k,q,x,y,z,mul_nonneg (Nat.cast_nonneg (α := ℝ) t) x]
    constructor <;> linarith only [k,q,x,y,z,mul_nonneg (Nat.cast_nonneg (α := ℝ) t) x,
      show 0 ≤ (T:ℝ)^t by positivity]
  change n * U^2 / N ≤ 64 * C
  rw [div_le_iff₀ np]
  by_contra! cheap
  have cn : C ≤ n := by
    have pos : 0 ≤ C := (nonneg _ _).trans aux.2.1
    apply le_of_mul_le_mul_right _ np
    linarith only [cheap,mul_nonneg pos np.le,mul_le_mul_of_nonneg_left u2
      (Nat.cast_nonneg (α := ℝ) n)]
  have root (z : ℕ) (hz : 0 < z) (e : entropy n z ≤ C) : U ≤ 2*log z := by
    have big : N ≤ (z:ℝ)^2 := by
      by_cases zn : z ≤ n
      · exact expensive u b hz zn (by linarith only [cheap,mul_le_mul_of_nonneg_right e np.le])
      have az : (n:ℝ) ≤ z := by exact_mod_cast (le_of_not_ge zn)
      exact small.trans (az.trans (le_self_pow₀ (a.trans az) (by decide : 2 ≠ 0)))
    simpa [U,log_pow] using log_le_log np big
  have tp : 0 < (T:ℝ) := by exact_mod_cast hp
  have l := log_le_log (by positivity) (aux.1.trans cn)
  rw [log_pow] at l
  have tU : t*U ≤ 2*N := by
    linarith only [l,mul_le_mul_of_nonneg_left (root T hp aux.2.1) (Nat.cast_nonneg (α := ℝ) t)]
  have tn : t ≤ n := by
    have : (t:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have f := (lower n t ht tn).2
  have r : n*U ≤ 4*t*C := by
    linarith only [f,mul_le_mul_of_nonneg_left (root t ht aux.2.2) (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left aux.2.2 (Nat.cast_nonneg (α := ℝ) t)]
  have cp : 0 ≤ C := (nonneg _ _).trans aux.2.1
  linarith only [cheap,mul_le_mul_of_nonneg_right r un.le,
    mul_le_mul_of_nonneg_right tU cp,mul_nonneg cp np.le]

end Av1324Involution.Cell.Budget
