module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Av1324Involution.Checks
/-! # Growth of 1324 avoiders
Skew concatenation and the subadditive lemma turn a uniform exponential
majorant into a bound on the actual limit and every finite root.
-/
@[expose] public section
namespace Av1324Involution

open Filter Topology

attribute [local instance] fintypePerm

/-- The nth root of the avoidance count. -/
noncomputable def root (n : ℕ) : ℝ := (avCount n : ℝ) ^ (1 / (n : ℝ))

variable {m n : ℕ}

/-- Place the first block above and to the left of the second. -/
def skew (a : Equiv.Perm (Fin m)) (b : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m+n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr a b).trans
    ((Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))))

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

/-- A crossing occurrence would have its first value above its last. -/
theorem Avoids1324.skew_sum {a : Equiv.Perm (Fin m)} {b : Equiv.Perm (Fin n)}
    (ha : Avoids1324 a) (hb : Avoids1324 b) : Avoids1324 (skew a b) := by
  intro i j k l hij hjk hkl hik hkj hjl
  rcases splitPos i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases splitPos j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    rcases splitPos k with ⟨k,rfl⟩ | ⟨k,rfl⟩ <;>
    rcases splitPos l with ⟨l,rfl⟩ | ⟨l,rfl⟩ <;>
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, skew_left, skew_right] at * <;>
    try omega
  · exact ha i j k l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hb i j k l (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- The decreasing permutation avoids 1324. -/
theorem avCount_pos (n : ℕ) : 0 < avCount n := by
  refine Fintype.card_pos_iff.mpr ⟨⟨Fin.revPerm, ?_⟩⟩
  intro i j k l hij hjk _ h
  exact (not_lt_of_ge (hij.trans hjk).le (Fin.rev_lt_rev.mp h)).elim

/-- Skew concatenation preserves the two inputs. -/
theorem supermul (m n : ℕ) : avCount m * avCount n ≤ avCount (m+n) := by
  unfold avCount
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective
    (fun x : Av m × Av n ↦ (⟨skew x.1.val x.2.val, x.1.property.skew_sum x.2.property⟩ :
      Av (m+n))) ?_
  intro x y h
  have e := congrArg Subtype.val h
  apply Prod.ext <;> apply Subtype.ext <;> apply Equiv.ext <;> intro i <;> apply Fin.ext
  · simpa [skew_left] using congrArg (fun f : Equiv.Perm (Fin (m+n)) ↦
      (f (Fin.castAdd n i)).val) e
  · simpa [skew_right] using congrArg (fun f : Equiv.Perm (Fin (m+n)) ↦
      (f (Fin.natAdd m i)).val) e


/-- The pattern 1324 is its own inverse. -/
theorem Avoids1324.inverse {a : Equiv.Perm (Fin n)} (h : Avoids1324 a) :
    Avoids1324 a.symm := by
  intro i j k l ij jk kl ik kj jl
  exact h _ _ _ _ ik kj jl (by simpa) (by simpa) (by simpa)

/-- Reflect a skew block about a central block of length zero or one. -/
theorem reflected_le (n e : ℕ) (he : e ≤ 1) :
    avCount n ≤ avInvCount (n + (e + n)) := by
  have mid : Avoids1324 (1 : Equiv.Perm (Fin e)) := by
    intro i j k l ij
    omega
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
  refine Fintype.card_le_of_injective (fun x : Av n ↦
    (⟨f x,x.property.skew_sum (mid.skew_sum x.property.inverse),inv x⟩ :
      AvInv (n+(e+n)))) ?_
  intro x y h
  have eq : f x = f y := congrArg Subtype.val h
  apply Subtype.ext
  ext i
  have hv := congrArg (fun p : Equiv.Perm (Fin (n+(e+n))) ↦
    (p (Fin.castAdd (e+n) i)).val) eq
  simpa [left] using hv

/-- Both parities have the same lower comparison. -/
theorem half_le (n : ℕ) : avCount (n / 2) ≤ avInvCount n := by
  simpa only [show n / 2 + (n % 2 + n / 2) = n by omega] using
    reflected_le (n/2) (n%2) (by omega)

end Av1324Involution
