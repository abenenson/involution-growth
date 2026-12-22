module

public import Av1324Involution.Growth

/-! # Reflection with a prescribed number of fixed points -/

@[expose] public section
namespace Av1324Involution
open Filter Topology
attribute [local instance] fintypePerm

/-- The fixed-point count on the original finite order. -/
def fixed {n : ℕ} (p : AvInv n) := Fintype.card {i // p.val i = i}

/-- The fibre of the fixed-point statistic. -/
def fixedCount (n k : ℕ) := Fintype.card {p : AvInv n // fixed p = k}

theorem fixedCount_le (n k : ℕ) : fixedCount n k ≤ avInvCount n :=
  Fintype.card_subtype_le _

namespace Reflection
variable {m n : ℕ}
private theorem skew_left (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (i : Fin m) :
    (skew a b (Fin.castAdd n i)).val = n + (a i).val := by
  simp [skew, Nat.add_comm]

private theorem skew_right (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) (i : Fin n) :
    (skew a b (Fin.natAdd m i)).val = (b i).val := by
  simp [skew]

private theorem splitPos (i : Fin (m+n)) :
    (∃ a : Fin m, i = Fin.castAdd n a) ∨ (∃ b : Fin n, i = Fin.natAdd m b) := by
  by_cases h : i.val < m
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  · exact .inr ⟨⟨i.val-m,by omega⟩, Fin.ext (by simp; omega)⟩


end Reflection
open Reflection

/-- Every ordinary block gives a different involution with exactly k fixed points. -/
theorem fixed_lower (n e : ℕ) :
    avCount n ≤ fixedCount (n + (e + n)) e := by
  have mid : Avoids1324 (1 : Equiv.Perm (Fin e)) := by
    intro i j k l _ jk _ _ kj _
    exact jk.not_ge (le_of_lt kj)
  let f (x : Av n) := skew x.val (skew (1 : Equiv.Perm (Fin e)) x.val.symm)
  have left (x : Av n) (i : Fin n) :
      f x (Fin.castAdd (e+n) i) = Fin.natAdd n (Fin.natAdd e (x.val i)) := by
    apply Fin.ext
    simp only [f, skew_left, Fin.val_natAdd]
    omega
  have right (x : Av n) (i : Fin n) :
      f x (Fin.natAdd n (Fin.natAdd e i)) = Fin.castAdd (e+n) (x.val.symm i) := by
    apply Fin.ext
    simp only [f, skew_right, Fin.val_castAdd]
  have center (x : Av n) (i : Fin e) :
      f x (Fin.natAdd n (Fin.castAdd n i)) = Fin.natAdd n (Fin.castAdd n i) := by
    apply Fin.ext
    simp [f, skew_right, skew_left]
  have inv (x : Av n) : f x * f x = 1 := by
    ext i : 1
    change f x (f x i) = i
    rcases splitPos i with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · rw [left,right,Equiv.symm_apply_apply]
    rcases splitPos j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [center,center]
    · rw [right,left,Equiv.apply_symm_apply]
  let p (x : Av n) : AvInv (n+(e+n)) :=
    ⟨f x,x.property.skew_sum (mid.skew_sum x.property.inverse),inv x⟩
  have count (x) : fixed (p x) = e := by
    let a : Fin e → {i // (p x).val i = i} :=
      fun j ↦ ⟨Fin.natAdd n (Fin.castAdd n j),center x j⟩
    have bij : Function.Bijective a := by
      constructor
      · intro i j eq
        have h := congrArg (fun z ↦ z.val.val) eq
        simpa [a,Fin.ext_iff] using h
      · rintro ⟨i,hi⟩
        change f x i = i at hi
        rcases splitPos i with ⟨i,rfl⟩ | ⟨j,rfl⟩
        · rw [left] at hi
          simp only [Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd] at hi
          omega
        rcases splitPos j with ⟨i,rfl⟩ | ⟨i,rfl⟩
        · exact ⟨i,rfl⟩
        rw [right] at hi
        simp only [Fin.ext_iff,Fin.val_natAdd,Fin.val_castAdd] at hi
        omega
    exact (Fintype.card_congr (Equiv.ofBijective a bij)).symm.trans (Fintype.card_fin _)
  refine Fintype.card_le_of_injective (fun x : Av n ↦
    (⟨p x,count x⟩ : {z : AvInv (n+(e+n)) // fixed z = e})) ?_
  intro x y h
  have eq : f x = f y := congrArg (fun z ↦ z.val.val) h
  apply Subtype.ext
  ext i
  have hv := congrArg (fun p : Equiv.Perm (Fin (n+(e+n))) ↦
    (p (Fin.castAdd (e+n) i)).val) eq
  simpa [left] using hv


/-- Sublinear prescriptions with the parity of the length, even if only eventually. -/
theorem tendsto_fixed (f : ℕ → ℕ)
    (par : ∀ᶠ n in atTop, f n ≤ n ∧ n % 2 = f n % 2)
    (small : Tendsto (fun n ↦ (f n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (fixedCount n (f n) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.sqrt growth)) := by
  let m (n : ℕ) := (n - f n) / 2
  have eq : ∀ᶠ n in atTop, m n + (f n + m n) = n := by
    filter_upwards [par] with n hn
    unfold m
    omega
  have ratio : Tendsto (fun n ↦ (m n : ℝ) / n) atTop (𝓝 (1/2)) := by
    have t := (tendsto_const_nhds (x := (1 : ℝ))).sub small
    rw [sub_zero] at t
    refine (t.div_const 2).congr' ?_
    filter_upwards [eq,eventually_ne_atTop 0] with n h hn
    have e : (m n : ℝ) + (f n + (m n : ℝ)) = n := by exact_mod_cast h
    field_simp
    linarith
  have top : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [ratio.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)),
      eventually_gt_atTop (4*b)] with n h hn
    have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hb : 4 * (b : ℝ) < n := by exact_mod_cast hn
    have : (b : ℝ) ≤ m n := by linarith [(div_lt_div_iff₀ (by norm_num) pos).mp h]
    exact_mod_cast this
  have low : Tendsto (fun n ↦ (avCount (m n) : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.sqrt growth)) := by
    rw [Real.sqrt_eq_rpow]
    refine ((tendsto_ordinary.comp top).rpow ratio
      (.inl (zero_lt_one.trans one_lt_growth).ne')).congr' ?_
    filter_upwards [top.eventually (eventually_gt_atTop 0)] with n h
    have hp : (0 : ℝ) < m n := by exact_mod_cast h
    dsimp [root]
    rw [← Real.rpow_mul (by positivity), ← mul_div_assoc, one_div, inv_mul_cancel₀ hp.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_involutions ?_ ?_
  · filter_upwards [eq] with n h
    have bound := fixed_lower (m n) (f n)
    rw [h] at bound
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast bound) (by positivity)
  exact .of_forall fun n ↦ Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast fixedCount_le n (f n)) (by positivity)

end Av1324Involution
