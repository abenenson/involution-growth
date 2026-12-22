module

public import Av1324Involution.Growth

/-! # Half-turn symmetry
The reverse-complement construction gives a lower bound in both parities.
It does not require an upper comparison for centrosymmetric avoiders.
-/

@[expose] public section
namespace Av1324Involution
open Filter Topology
attribute [local instance] fintypePerm

variable {m n : ℕ}

/-- Reverse the order on both axes. -/
def rc (p : Equiv.Perm (Fin n)) := Fin.revPerm.trans (p.trans Fin.revPerm)

/-- With zero-based coordinates, complementary ordinates sum to n−1. -/
theorem rc_apply (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (rc p i).val + (p i.rev).val + 1 = n := by
  change (p i.rev).rev.val + (p i.rev).val + 1 = n
  simp only [Fin.rev]
  omega

theorem rc_rc (p : Equiv.Perm (Fin n)) : rc (rc p) = p := by
  ext i
  simp [rc]

theorem Avoids1324.rc_closed {p : Equiv.Perm (Fin n)} (hp : Avoids1324 p) :
    Avoids1324 (rc p) := by
  intro i j k l ij jk kl ik kj jl
  exact hp l.rev k.rev j.rev i.rev (Fin.rev_lt_rev.mpr kl) (Fin.rev_lt_rev.mpr jk)
    (Fin.rev_lt_rev.mpr ij) (Fin.rev_lt_rev.mp jl) (Fin.rev_lt_rev.mp kj)
    (Fin.rev_lt_rev.mp ik)

/-- Half-turn invariant 1324 avoiders. -/
def centroCount (n : ℕ) := Fintype.card {p : Av n // rc p.val = p.val}

namespace HalfTurn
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


end HalfTurn
open HalfTurn

/-- Read the first block to recover the input. The identity centre can have any size. -/
theorem centro_lower (n e : ℕ) : avCount n ≤ centroCount (n + (e + n)) := by
  have mid : Avoids1324 (1 : Equiv.Perm (Fin e)) := by
    intro i j k l _ jk _ _ kj _
    exact jk.not_ge (le_of_lt kj)
  let f (x : Av n) := skew x.val (skew (1 : Equiv.Perm (Fin e)) (rc x.val))
  let L (i : Fin n) := Fin.castAdd (e+n) i
  let R (i : Fin n) := Fin.natAdd n (Fin.natAdd e i)
  let M (i : Fin e) := Fin.natAdd n (Fin.castAdd n i)
  have lr (i : Fin n) : (L i).rev = R i.rev := by
    apply Fin.ext
    simp [L,R,Fin.rev]
    omega
  have rl (i : Fin n) : (R i).rev = L i.rev := by
    rw [← show (L i.rev).rev = R i by simpa using lr i.rev, Fin.rev_rev]
  have mm (i : Fin e) : (M i).rev = M i.rev := by
    apply Fin.ext
    simp [M,Fin.rev]
    omega
  have left (x : Av n) (i : Fin n) : f x (L i) = R (x.val i) := by
    apply Fin.ext
    simp only [L,R,f,skew_left,Fin.val_natAdd]
    omega
  have right (x : Av n) (i : Fin n) : f x (R i) = L (rc x.val i) := by
    apply Fin.ext
    simp only [L,R,f,skew_right,Fin.val_castAdd]
  have center (x : Av n) (i : Fin e) : f x (M i) = M i := by
    apply Fin.ext
    simp [M,f,skew_right,skew_left]
  have fix (x : Av n) : rc (f x) = f x := by
    ext i : 1
    change (f x i.rev).rev = f x i
    rcases splitPos i with ⟨i,rfl⟩ | ⟨j,rfl⟩
    · rw [lr,right,lr,left]
      simp [rc]
    rcases splitPos j with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [mm,center,mm,Fin.rev_rev,center]
    · rw [rl,left,rl,right]
      rfl
  refine Fintype.card_le_of_injective (fun x : Av n ↦
    (⟨⟨f x,x.property.skew_sum (mid.skew_sum x.property.rc_closed)⟩,fix x⟩ :
      {p : Av (n+(e+n)) // rc p.val = p.val})) ?_
  intro x y h
  have eq : f x = f y := congrArg (fun z ↦ z.val.val) h
  apply Subtype.ext
  ext i
  have hv := congrArg (fun p : Equiv.Perm (Fin (n+(e+n))) ↦ (p (L i)).val) eq
  rw [left,left] at hv
  simpa [R] using hv

/-- Use centre lengths zero and one. -/
theorem centro_half (n : ℕ) : avCount (n / 2) ≤ centroCount n := by
  simpa only [show n / 2 + (n % 2 + n / 2) = n by omega] using centro_lower (n/2) (n%2)

/-- Lower comparison along the full sequence of half-turn fixed classes. -/
theorem centro_liminf :
    √growth ≤ liminf (fun n : ℕ ↦ (centroCount n : ℝ) ^ (1 / (n : ℝ))) atTop := by
  have h := reflected_limit (zero_lt_one.trans one_lt_growth) tendsto_ordinary
  rw [← h.liminf_eq]
  apply liminf_le_liminf
  · exact .of_forall fun n ↦ Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast centro_half n) (by positivity)
  · exact h.isBoundedUnder_ge
  · apply IsBoundedUnder.isCoboundedUnder_ge
    refine ⟨growth,eventually_map.mpr (.of_forall fun n ↦ ?_)⟩
    have sub : centroCount n ≤ avCount n := Fintype.card_subtype_le _
    exact le_trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast sub)
      (by positivity)) (root_le_growth n)

end Av1324Involution
