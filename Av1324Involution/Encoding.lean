module
public import Av1324Involution.Traversal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.FinRange

/-! # Encoding by two projections of the same colored plot -/
@[expose] public section
namespace Av1324Involution
open List Forest

variable {n : ℕ} {π : Equiv.Perm (Fin n)} {c : Fin n → Bool} {f g : Forest}

def pick (c : Fin n → Bool) := (finRange n).filter c
def reds (c : Fin n → Bool) := (pick (!c ·)).reverse
def mask (c : Fin n → Bool) := (finRange n).map c

/-- The value order is recorded by the inverse images of its indices. -/
structure Plot (π : Equiv.Perm (Fin n)) (c : Fin n → Bool) (f g : Forest) : Prop where
  good : Colored π c
  blue : Tracks f (pick c) ((pick (c ∘ π.symm)).map π.symm)
  red : Tracks g (reds c) ((reds (c ∘ π.symm)).map π.symm)


theorem range_order (n : ℕ) : (finRange n).Pairwise (· < ·) := by
  rw [pairwise_iff_getElem]
  intro i j hi hj lt
  simpa using lt

theorem pick_order (c : Fin n → Bool) : (pick c).Pairwise (· < ·) :=
  (range_order n).filter _

theorem reds_order (c : Fin n → Bool) : (reds c).Pairwise (fun x y ↦ y < x) :=
  pairwise_reverse.mpr (pick_order _)

theorem pick_perm (π : Equiv.Perm (Fin n)) (c : Fin n → Bool) :
    (pick c).Perm ((pick (c ∘ π.symm)).map π.symm) := by
  simpa [pick,filter_map] using ((Equiv.Perm.map_finRange_perm π.symm).filter c).symm

theorem pick_value (π : Equiv.Perm (Fin n)) (c : Fin n → Bool) :
    ((pick (c ∘ π.symm)).map π.symm).Pairwise (fun x y ↦ π x < π y) := by
  simp [pairwise_map,pick_order]

theorem reds_value (π : Equiv.Perm (Fin n)) (c : Fin n → Bool) :
    ((reds (c ∘ π.symm)).map π.symm).Pairwise (fun x y ↦ π y < π x) := by
  simp [pairwise_map,reds_order]

theorem Colored.plot (h : Colored π c) : ∃ f g, Plot π c f g := by
  obtain ⟨f,u,hu,pu⟩ := traversal π.injective (pick c) (pick_order _) (by
    intro i hi j hj k hk ij jk
    exact h.blue i j k ij jk (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2)
  obtain ⟨g,v,hv,pv⟩ := traversal (α := (Fin n)ᵒᵈ) (β := (Fin n)ᵒᵈ) (q := π)
    π.injective (reds c) (reds_order _) (by
    intro i hi j hj k hk ij jk ji ik
    have red (x : Fin n) (hx : x ∈ reds c) : c x = false := by simpa [reds,pick] using hx
    exact h.red k j i jk ij (red _ hk) (red _ hj) (red _ hi) ik ji)
  refine ⟨f,g,h,?_,?_⟩
  · have eq := Perm.eq_of_pairwise (fun _ _ _ _ a b ↦ (lt_asymm a b).elim)
      pu (pick_value π c) (hu.perm.symm.trans (pick_perm π c))
    exact eq ▸ hu
  · have hr : (reds c).Perm ((reds (c ∘ π.symm)).map π.symm) := by
      simpa [reds,map_reverse,Function.comp_def] using
        (reverse_perm _).trans ((pick_perm π (!c ·)).trans (reverse_perm _).symm)
    have eq := Perm.eq_of_pairwise (fun _ _ _ _ a b ↦ (lt_asymm a b).elim)
      (show v.Pairwise (fun x y ↦ π y < π x) from pv) (reds_value π c) (hv.perm.symm.trans hr)
    exact eq ▸ hv


namespace Plot

theorem reflect (h : Plot π c f g) : Plot π.symm (c ∘ π.symm) f.mirror g.mirror := by
  have e : (c ∘ π.symm) ∘ π = c := by ext; simp
  refine ⟨h.good.reflect,?_,?_⟩
  · rw [Equiv.symm_symm,e]
    simpa [Function.comp_def] using h.blue.reflect.map π
  · rw [Equiv.symm_symm,e]
    simpa [Function.comp_def] using h.red.reflect.map π

private theorem split_length (c : Fin n → Bool) (u : List (Fin n)) :
    (u.filter c).length + (u.filter (!c ·)).length = u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih => cases e : c x <;> simp [e] <;> omega

theorem injective {σ : Equiv.Perm (Fin n)} {a : Fin n → Bool}
    (h : Plot π c f g) (k : Plot σ a f g)
    (hp : mask c = mask a) (hv : mask (c ∘ π.symm) = mask (a ∘ σ.symm)) :
    π = σ := by
  have inj : Function.Injective (@mask n) := fun _ _ e ↦
    funext fun i ↦ map_inj_left.mp e i (mem_finRange i)
  have ec := inj hp
  subst a
  have ed := inj hv
  have b := k.blue
  have r := k.red
  rw [← ed] at b r
  have eq : π.symm = σ.symm := by
    ext i : 1
    cases e : c (π.symm i)
    · exact map_inj_left.mp (h.red.unique r) i (by simp [reds,pick,e])
    · exact map_inj_left.mp (h.blue.unique b) i (by simp [pick,e])
  exact congrArg Equiv.symm eq

theorem total (h : Plot π c f g) : (f.path ++ g.path).length = 2 * n := by
  simp only [length_append, h.blue.length, h.red.length, reds, pick, length_reverse]
  rw [← Nat.left_distrib, split_length, length_finRange]

end Plot

attribute [local instance] fintypePerm

/-- Two masks and two binary forest contours cost four bits per point. -/
theorem avCount_le (n : ℕ) : avCount n ≤ 16 ^ n := by
  have ex (p : Av n) : ∃ c f g, Plot p.val c f g := by
    obtain ⟨c,hc⟩ := coloring p.property
    exact ⟨c,hc.plot⟩
  choose c f g h using ex
  let code (p : Av n) : List.Vector Bool (4*n) :=
    ⟨mask (c p) ++ (mask (c p ∘ p.val.symm) ++ ((f p).path ++ (g p).path)), by
      rw [length_append, length_append, (h p).total]
      simp [mask]; omega⟩
  have inj : Function.Injective code := by
    intro p q e
    have eq := congrArg Subtype.val e
    dsimp [code] at eq
    obtain ⟨hp,eq⟩ := append_inj eq (by simp [mask])
    obtain ⟨hv,eq⟩ := append_inj eq (by simp [mask])
    have hc : c p = c q := funext fun i ↦ map_inj_left.mp hp i (mem_finRange i)
    obtain ⟨hf,hg⟩ := append_inj eq (by rw [(h p).blue.length, (h q).blue.length, hc])
    have ef : f p = f q := by simpa using congrArg parse hf
    have eg : g p = g q := by simpa using congrArg parse hg
    have hx := h p
    rw [ef,eg] at hx
    exact Subtype.ext (hx.injective (h q) hp hv)
  have le := Fintype.card_le_of_injective code inj
  rw [card_vector, Fintype.card_bool, pow_mul] at le
  exact le

end Av1324Involution
