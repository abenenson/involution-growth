module

public import Av1324Involution.Realization

/-! # Sharp loss for arbitrary rematching of the through endpoints

With the complete halves and the unshifted central splice fixed, no available
closing can take any of the first d through openings. The shift by d works.
-/

@[expose] public section
namespace Av1324Involution.Cell.Sharp
open Finset

variable {d : ℕ} (s t : Side d) (hd : 0 < d)
include hd

namespace Side

/-- The complete central and outer cells constitute a sweep with one continuation.
The last outer opening is a left witness. There is no remaining strip to encode. -/
theorem sweep :
    ∃ p : AvInv (16*d+11), Square.First p ⟨8*d+3,by omega⟩ ∧
      ∃ W : Arm (16*d+11) (8*d+9) (16*d+11-(8*d+9)) 1 (8*d+3)
          (16*d+11) (16*d+11-(8*d+3)),
      Center p W ∧ W.head = s.A ∧ W.next = s.B ∧ (∀ a x, ¬ W.rest a x) ∧
      s.A (8*d+8) (s.gap+1) ∧ s.B (16*d+10) (8*d+7) ∧
      Cut s.B (16*d+11) (8*d+9) := by
  obtain ⟨p,hp,read⟩ := s.genuine hd
  have loc := s.layout
  have width : 16*d+11-(8*d+9) = 8*d+2 := by omega
  have cap : 16*d+11-(8*d+3) = 8*d+8 := by omega
  have pl : Plot (16*d+11) s.half :=
    ⟨s.matching hd,s.free hd,fun _ _ h ↦ (s.box hd h).2⟩
  let W : Arm (16*d+11) (8*d+9) (16*d+11-(8*d+9)) 1 (8*d+3)
      (16*d+11) (16*d+11-(8*d+3)) :=
    ⟨s.A,s.B.flip,pl,s.validA hd,width.symm ▸ s.cutA hd,
      width.symm ▸ s.inner hd,fun _ _ h ↦
        ⟨(s.armBox hd h).2.1,cap.symm ▸ (s.armBox hd h).1⟩,
      by intro a x e; unfold A at e; omega,
      .inr ⟨_,_,.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))),rfl⟩,le_rfl,by omega,by omega⟩
  refine ⟨p,hp,W,⟨?_,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,.inr (.inr (.inl ⟨rfl,rfl⟩)),
    .inr (.inr (.inl ⟨rfl,rfl⟩)),s.cutB hd⟩
  · exact fun _ _ h ↦ (s.box hd (.inl h)).1
  · exact fun _ _ h ↦ s.transpose hd h
  · intro a x h
    obtain ⟨e,f⟩ := (s.throughA hd).mp ⟨h.1,h.2.1,width ▸ h.2.2⟩
    omega
  · intro a
    exact ⟨fun ⟨_,h⟩ ↦ ⟨(s.box hd h).1,(s.box hd h).2.1⟩,
      fun ⟨a,b⟩ ↦ s.rows hd a b⟩
  · intro x
    change s.B.row x ↔ 16*d+11-(8*d+3) ≤ x ∧ x < 16*d+11
    rw [cap]
    exact ⟨fun ⟨_,h⟩ ↦ ⟨(s.armBox hd h).1,(s.armBox hd h).2.2.2⟩,
      fun ⟨a,b⟩ ↦ s.cols a b⟩
  · intro a ha
    exact (read a).resolve_right fun h ↦ (s.nw hd h).1.not_ge ha
  · intro a ha
    exact (hp.empty a).resolve_left ha.not_ge
  · funext x a
    exact propext ⟨And.left,fun h ↦ ⟨h,(s.armBox hd h).2.2.1⟩⟩
  · exact fun _ _ h ↦ (s.armBox hd h.1).2.2.1.not_ge h.2

@[simp↓] theorem active : (s.inner hd).active = 1 := by
  apply le_antisymm (depth_le _ _)
  apply (s.inner hd).active_iff.mpr
  have := s.layout
  exact ⟨16*d+9-s.gap,8*d+2,by decide,.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))),
    by omega,by change 8*d+2 < 16*d+10-s.j; omega⟩

@[simp↓] theorem beta : (s.outer hd).before (8*d+9) = 8*d := by
  apply le_antisymm (depth_le _ _)
  by_contra! h
  change (s.outer hd).before (8*d+9) < 8*d at h
  apply (lt_irrefl _) ((s.outer hd).before_iff.mpr
    ⟨16*d+10,8*d+7,h,.inr (.inr (.inl ⟨rfl,rfl⟩)),by omega,?_⟩)
  simp only [outer,op] at *
  split <;> omega

@[simp↓] theorem profile : (s.inner hd).profile (s.outer hd) 0 = s.gap := by
  have loc := s.layout
  change (s.outer hd).before s.j = s.gap
  apply le_antisymm
  · by_contra! h
    obtain ⟨a,i,hi,p,ij,lt⟩ := (s.outer hd).before_iff.mp h
    change op d s.gap < a at lt
    unfold B at p
    unfold op at lt
    split at lt <;> omega
  by_contra! h
  let r := (s.outer hd).before s.j
  change r < s.gap at h
  apply (lt_irrefl r) ((s.outer hd).before_iff.mpr
    ⟨9*d+9,s.i,by omega,.inr (.inl ⟨rfl,rfl⟩),by omega,?_⟩)
  change op d r < 9*d+9
  rw [op,ite_eq_left (by omega)]
  omega

theorem boundaries (k : ℕ) :
    (s.inner hd).boundary (s.outer hd) (d+1) k =
    (t.inner hd).boundary (t.outer hd) (d+1) k := by
  have a := (s.inner hd).boundary_iff (s.outer hd) (e := d+1) (k := k) (by decide : 0 < 1)
  have b := (t.inner hd).boundary_iff (t.outer hd) (e := d+1) (k := k) (by decide : 0 < 1)
  rw [s.profile hd] at a
  rw [t.profile hd] at b
  have h : s.gap < k*(d+1) ↔ t.gap < k*(d+1) := by
    have := s.layout
    have := t.layout
    cases k with
    | zero => simp
    | succ k => rw [Nat.succ_mul]; omega
  rw [h,← b] at a
  have x : (s.inner hd).boundary (s.outer hd) (d+1) k ≤ 1 := depth_le _ _
  have y : (t.inner hd).boundary (t.outer hd) (d+1) k ≤ 1 := depth_le _ _
  omega

theorem lost :
    (s.outer hd).lostOp d ∅ = (t.outer hd).lostOp d ∅ ∧
    (s.outer hd).lostCl d ∅ = (t.outer hd).lostCl d ∅ := by
  refine ⟨rfl,image_congr ?_⟩
  intro i h
  have high : 8*d ≤ i+d := (mem_filter.mp h).2.resolve_right (notMem_empty _)
  change s.cl i = t.cl i
  have := s.layout
  have := t.layout
  unfold cl
  split_ifs <;> omega

/-- The opening of the fixed point comes from the first input and its partner
from the second. -/
def mixedCenter : Cell := fun a x ↦
  (s.A a x ∧ x < 8*d+2) ∨ (t.A a x ∧ 8*d+9 ≤ a) ∨ (a = s.j ∧ x = 16*d+10-t.j)

/-- The right half is empty. The translated index on the left ranges
from d through 8d−1, leaving exactly 7d through pairs. -/
def shiftedOuter : Cell := fun a x ↦
  (s.B a x ∧ x < 8*d+9) ∨ ∃ r < 7*d, a = op d (r+d) ∧ x = t.cl r

@[simp↓] theorem mix_center :
    (s.inner hd).mix (t.inner hd) 0 (fun _ ↦ True) = s.mixedCenter t := by
  funext a x
  apply propext
  simp [Chain.mix,mixedCenter,inner]

@[simp↓] theorem mix_outer :
    (s.outer hd).mix (t.outer hd) d (fun _ ↦ True) = s.shiftedOuter t := by
  funext a x
  apply propext
  have empty : ¬ (t.B a x ∧ 16*d+11 ≤ a) := by
    rintro ⟨e,h⟩
    exact h.not_gt (t.armBox hd e).2.2.2
  have shift (r : ℕ) : r + d < 8*d ↔ r < 7*d := by omega
  simp only [Chain.mix,empty,false_or,shift,true_and]
  rfl

/-- Both orientations are legal when all available shifted matches are used. -/
theorem repair :
    Legal ((s.inner hd).mix (t.inner hd) 0 (fun _ ↦ True))
      ((s.outer hd).mix (t.outer hd) d (fun _ ↦ True)) := by
  apply splice_legal
    ((s.inner hd).splice (t.inner hd) _ _ (s.cutA hd) (t.cutA hd))
    ((s.outer hd).splice (t.outer hd) _ _ (s.cutB hd) (t.cutB hd))
    (s.cutA hd) (t.cutB hd) ((s.matching hd).sub fun _ _ e ↦ .inl e)
    ((t.matching hd).flip.sub fun _ _ e ↦ .inr e) (s.legal hd) (t.legal hd)
  refine Chain.compatible _ _ _ _ (t.legal hd) (by rw [s.beta hd,t.beta hd]) ?_
  intro i hi _
  have e : i = 0 := by omega
  subst i
  unfold Chain.Safe
  rw [s.active hd,t.active hd,Nat.add_zero,s.profile hd,t.profile hd]
  have := s.layout
  omega

end Side

/-- The first d openings are unusable even with arbitrary rematching. The
only required outer point is the complete left point i of the first input. -/
theorem forced {R : Cell} (left : R (9*d+9) (8*d+4))
    (ok : Legal (((X d).inner hd).mix ((Y d).inner hd) 0 (fun _ ↦ True)) R)
    {r k : ℕ} (hr : r < d) (hk : k < 8*d) :
    ¬ R (((X d).outer hd).op r) (((Y d).outer hd).cl k) := by
  intro p
  change R (Side.op d r) ((Y d).cl k) at p
  have cl : (Y d).cl k = 16*d+8-k := by simp [Side.cl,Y]
  rw [cl,Side.op,ite_eq_left hr] at p
  apply ok (i := 8*d+4) (j := 8*d+6) (k := 16*d+8-k) (l := 16*d+9)
    (by omega) (by omega) (by omega) ⟨_,_,left,p,by omega⟩
  refine ⟨16*d+10-(8*d+5),8*d+2,.inr (.inr ⟨0,by decide,trivial,rfl,rfl⟩),
    .inr (.inl ⟨.inr (.inr (.inr (.inl ⟨rfl,rfl⟩))),by omega⟩),by omega⟩

end Av1324Involution.Cell.Sharp
