module

public import Av1324Involution.Assembly
public import Av1324Involution.Skew
public import Av1324Involution.Encoding
public import Mathlib.Combinatorics.Pigeonhole

/-! # Passing to a homogeneous family and reading an ordinary permutation -/

@[expose] public section
namespace Av1324Involution.Cell

open Finset
variable {ι α : Type} {n k m : ℕ}


theorem thin [Fintype ι] [Nonempty ι] [Fintype α] (f : ι → α) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ Fintype.card α * m ∧
      ∀ x y, f (j x) = f (j y) := by
  classical
  let s (a) := univ.filter fun i ↦ f i = a
  obtain ⟨x⟩ := ‹Nonempty ι›
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a ↦ (s a).card)
    (show (univ : Finset α).Nonempty from ⟨f x,mem_univ _⟩)
  have hp : 0 < (s a).card := lt_of_lt_of_le
    (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ : 0 < (s (f x)).card)
    (ha _ (mem_univ _))
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe (s a))).symm
  refine ⟨_,hp,e.toEmbedding.trans (Function.Embedding.subtype _),?_,fun i j ↦
    ((mem_filter.mp (e i).property).2.trans (mem_filter.mp (e j).property).2.symm)⟩
  calc
    _ = ∑ z, (s z).card := card_eq_sum_card_fiberwise fun _ _ ↦ mem_univ _
    _ ≤ ∑ _z : α, (s a).card := sum_le_sum ha
    _ = _ := by simp

open Classical in
noncomputable def slots (n : ℕ) (p : ℕ → Prop) := (range n).filter p

theorem mem_rows {P : Cell} (h : Plot n P) (a) : a ∈ slots n P.row ↔ P.row a := by
  classical
  exact ⟨fun m ↦ (mem_filter.mp m).2,fun t ↦
    mem_filter.mpr ⟨mem_range.mpr (h.box t.choose_spec).1,t⟩⟩

theorem mem_cols {P : Cell} (h : Plot n P) (a) : a ∈ slots n P.col ↔ P.col a := by
  classical
  exact ⟨fun m ↦ (mem_filter.mp m).2,fun t ↦
    mem_filter.mpr ⟨mem_range.mpr (h.box t.choose_spec).2,t⟩⟩

/-- Standardization preserves all order comparisons, reversing the vertical rank. -/
theorem compress [Nonempty ι] (F : ι → Cell) (hf : ∀ i, Plot n (F i))
    (rowEq : ∀ i j a, (F i).row a ↔ (F j).row a)
    (colEq : ∀ i j x, (F i).col x ↔ (F j).col x) :
    ∃ m ≤ n, (∀ i, (slots n (F i).row).card = m) ∧
      (∀ i, (slots n (F i).col).card = m) ∧
      ∃ f : ι → Av m, ∀ i j, f i = f j → F i = F j := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ι›
  let s := slots n (F k).row
  let t := slots n (F k).col
  have ex (i) (a : s) : ∃ x : t, F i a.val x.val := by
    obtain ⟨x,hx⟩ := (rowEq k i _).mp ((mem_rows (hf k) _).mp a.property)
    exact ⟨⟨x,(mem_cols (hf k) _).mpr ((colEq i k _).mp ⟨_,hx⟩)⟩,hx⟩
  choose g hg using ex
  have bij (i) : Function.Bijective (g i) := by
    constructor
    · intro a b e
      have h := hg i a
      rw [e] at h
      exact Subtype.ext ((hf i).matchg.closing h (hg i b))
    · intro x
      obtain ⟨a,ha⟩ := (colEq k i _).mp ((mem_cols (hf k) _).mp x.property)
      exact ⟨⟨a,(mem_rows (hf k) _).mpr ((rowEq i k _).mp ⟨_,ha⟩)⟩,
        Subtype.ext ((hf i).matchg.opening (hg i _) ha)⟩
  have ct : t.card = s.card := by
    simpa using (Fintype.card_congr (Equiv.ofBijective _ (bij k))).symm
  let X := s.orderIsoOfFin rfl
  let Y := t.orderIsoOfFin ct
  let p (i) := X.toEquiv.trans ((Equiv.ofBijective _ (bij i)).trans
    (Y.symm.toEquiv.trans Fin.revPerm))
  have avoid (i) : Avoids1324 (p i) := by
    intro a b c d ab bc cd ac cb bd
    have flip {a b} (e : p i a < p i b) : (g i (X b)).val < (g i (X a)).val :=
      Y.symm.lt_iff_lt.mp (Fin.rev_lt_rev.mp e)
    exact (hf i).free (hg i (X a)) (hg i (X b)) (hg i (X c)) (hg i (X d))
      (X.strictMono ab) (X.strictMono bc) (X.strictMono cd) (flip bd) (flip cb) (flip ac)
  refine ⟨s.card,(card_filter_le _ _).trans_eq (card_range _),?_,?_,
    fun i ↦ ⟨p i,avoid i⟩,?_⟩
  · intro i
    exact congrArg Finset.card (Finset.ext fun a ↦ (mem_rows (hf i) a).trans
      ((rowEq i k a).trans (mem_rows (hf k) a).symm))
  · intro i
    exact Eq.trans (congrArg Finset.card (Finset.ext fun a ↦ (mem_cols (hf i) a).trans
      ((colEq i k a).trans (mem_cols (hf k) a).symm))) ct
  · intro i j e
    have eq : p i = p j := congrArg (fun a : Av _ ↦ a.val) e
    have eqg : g i = g j := by
      funext a
      obtain ⟨z,rfl⟩ := X.surjective a
      exact Y.symm.injective (Fin.revPerm.injective (DFunLike.congr_fun eq z))
    have rep (l) (a x) : F l a x ↔ ∃ z : s, z.val = a ∧ (g l z).val = x := by
      constructor
      · intro hx
        exact ⟨⟨a,(mem_rows (hf k) _).mpr ((rowEq l k _).mp ⟨_,hx⟩)⟩,
          rfl,(hf l).matchg.opening (hg l _) hx⟩
      · rintro ⟨z,rfl,rfl⟩
        exact hg l z
    funext a x
    exact propext (by rw [rep i,rep j,eqg])


/-- All subsets with at most k elements. -/
def sparse (n k : ℕ) := (range n).powerset.filter fun s ↦ s.card ≤ k

def fee (n k : ℕ) := (sparse n k).card

theorem fee_pos (n k) : 0 < fee n k := card_pos.mpr ⟨∅,by simp [sparse]⟩

theorem sparse_mem {s : Finset ℕ} (sub : ∀ i ∈ s, i < n) (cap : s.card ≤ k) :
    s ∈ sparse n k :=
  mem_filter.mpr ⟨mem_powerset.mpr fun i hi ↦ mem_range.mpr (sub i hi),cap⟩

attribute [local instance] fintypePerm

/-- Record the complete first strip. Both coordinate sets and the internal
permutation are charged. The rest of the arm remains available for pairing. -/
theorem small [Fintype ι] [Nonempty ι] (F : ι → Cell) (hf : ∀ i, Plot n (F i))
    (cap : ∀ i, (slots n (F i).col).card ≤ k) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ (fee n k ^ 2 * 16 ^ k) * m ∧
      ∀ x y, F (j x) = F (j y) := by
  classical
  have cap' (i) : (slots n (F i).row).card ≤ k := by
    obtain ⟨_,_,r,c,_⟩ := compress (fun _ : Unit ↦ F i) (fun _ ↦ hf i)
      (fun _ _ _ ↦ Iff.rfl) (fun _ _ _ ↦ Iff.rfl)
    exact ((r ()).trans (c ()).symm).le.trans (cap i)
  let key (i) : ↥(sparse n k) × ↥(sparse n k) :=
    (⟨slots n (F i).row,sparse_mem (fun _ h ↦ mem_range.mp (mem_filter.mp h).1) (cap' i)⟩,
     ⟨slots n (F i).col,sparse_mem (fun _ h ↦ mem_range.mp (mem_filter.mp h).1) (cap i)⟩)
  obtain ⟨a,ha,j,hj,eq⟩ := thin key
  let : NeZero a := ⟨ha.ne'⟩
  have rows (i l) : slots n (F (j i)).row = slots n (F (j l)).row :=
    congrArg (fun z ↦ z.1.val) (eq i l)
  have cols (i l) : slots n (F (j i)).col = slots n (F (j l)).col :=
    congrArg (fun z ↦ z.2.val) (eq i l)
  obtain ⟨b,_,_,size,f,inj⟩ := compress (F ∘ j) (fun i ↦ hf (j i))
    (fun i l x ↦ by simp only [Function.comp_apply,← mem_rows (hf _),rows i l])
    (fun i l x ↦ by simp only [Function.comp_apply,← mem_cols (hf _),cols i l])
  obtain ⟨m,hm,w,hw,same⟩ := thin f
  have bk := (size 0).symm.le.trans (cap (j 0))
  refine ⟨m,hm,w.trans j,?_,fun x y ↦ inj _ _ (same x y)⟩
  rw [Fintype.card_prod,Fintype.card_coe] at hj
  rw [Fintype.card_fin] at hw
  rw [sq,mul_assoc]
  exact hj.trans (Nat.mul_le_mul_left _ (hw.trans (Nat.mul_le_mul_right _
    ((avCount_le b).trans (Nat.pow_le_pow_right (by decide) bk)))))

end Av1324Involution.Cell
