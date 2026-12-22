module

public import Av1324Involution.Diagram

/-! # Realization of the two cells by symmetric avoiding permutations -/

@[expose] public section
namespace Av1324Involution.Cell.Sharp.Side
variable {d : ℕ} (s : Side d) (hd : 0 < d)
include hd

theorem armBox {x a : ℕ} (e : s.B x a) :
    8*d+8 ≤ x ∧ 8*d+3 ≤ a ∧ a < 16*d+11 ∧ x < 16*d+11 := by
  have := s.layout
  unfold B at e
  omega

set_option maxHeartbeats 1800000 in
theorem rows {a : ℕ} (lo : 8*d+3 ≤ a) (hi : a < 16*d+11) : s.half.row a := by
  have := s.layout
  unfold row half add flip A B
  by_cases h : a = s.z
  · exact ⟨0,.inl (.inl ⟨h,rfl⟩)⟩
  by_cases h : a = s.j
  · exact ⟨16*d+10-s.j,.inl (.inr (.inl ⟨h,rfl⟩))⟩
  by_cases h : a = 8*d+8
  · exact ⟨s.gap+1,.inl (.inr (.inr (.inl ⟨h,rfl⟩)))⟩
  by_cases h : a = 16*d+9-s.gap
  · exact ⟨8*d+2,.inl (.inr (.inr (.inr (.inl ⟨h,rfl⟩))))⟩
  by_cases h : a = 16*d+10
  · exact ⟨16*d+10-s.z,.inl (.inr (.inr (.inr (.inr (⟨h,rfl⟩)))))⟩
  by_cases h : a = 8*d+3
  · exact ⟨8*d+8,.inr (.inl ⟨rfl,h⟩)⟩
  by_cases h : a = s.i
  · exact ⟨9*d+9,.inr (.inr (.inl ⟨rfl,h⟩))⟩
  by_cases h : a = 8*d+7
  · exact ⟨16*d+10,.inr (.inr (.inr (.inl ⟨rfl,h⟩)))⟩
  by_cases h : 15*d+9 ≤ a ∧ s.gap = 0
  · exact ⟨24*d+17-a,.inr (.inr (.inr (.inr (.inr (.inl (by omega))))))⟩
  by_cases k : a ≥ 15*d+9
  · exact ⟨24*d+18-a,.inr (.inr (.inr (.inr (.inl (by omega)))))⟩
  exact ⟨24*d+18-a,.inr (.inr (.inr (.inr (.inr (.inr (by omega))))))⟩

omit hd in
theorem cols {x : ℕ} (lo : 8*d+8 ≤ x) (hi : x < 16*d+11) : s.B.row x := by
  have := s.layout
  unfold row B
  by_cases h : x = 8*d+8
  · exact ⟨8*d+3,.inl ⟨h,rfl⟩⟩
  by_cases h : x = 9*d+9
  · exact ⟨s.i,.inr (.inl ⟨h,rfl⟩)⟩
  by_cases h : x = 16*d+10
  · exact ⟨8*d+7,.inr (.inr (.inl ⟨h,rfl⟩))⟩
  by_cases h : 8*d+9+s.gap ≤ x ∧ x < 9*d+9
  · exact ⟨24*d+17-x,.inr (.inr (.inr (.inr (.inl (by omega)))))⟩
  exact ⟨24*d+18-x,.inr (.inr (.inr (by omega)))⟩

/-- Add the second arm by transposition. -/
def full := s.half.add (s.B.flip.mirror (16*d+11))

theorem nw {a x : ℕ} (e : s.B.flip.mirror (16*d+11) a x) :
    a < 8*d+3 ∧ x < 8*d+8 := by
  have := s.armBox hd e.2.2
  omega

theorem fullFree : Free s.full := by
  let Q := s.B.flip.mirror (16*d+11)
  have p : Plot (16*d+11) s.half :=
    ⟨s.matching hd,s.free hd,fun _ _ h ↦ (s.box hd h).2⟩
  have other : Free (Q.add s.A) := by
    apply p.mirror.free.sub
    rintro a x (t|t)
    · exact ⟨t.1,t.2.1,.inr t.2.2⟩
    obtain ⟨_,h,k⟩ := s.box hd (.inl t)
    exact ⟨h,k,.inl (s.transpose hd t)⟩
  have g := glue (P := Q.flip) (Q := s.A.flip) (R := s.B)
    other.flip p.free.flip
    (fun _ _ _ _ t h ↦ (s.nw hd t).1.trans_le (s.box hd (.inl h)).1)
    (fun _ _ _ _ t h ↦ ⟨(s.nw hd t).2.trans_le (s.armBox hd h).1,
      (s.nw hd t).1.trans_le (s.armBox hd h).2.1⟩)
  exact g.flip.sub fun _ _ h ↦ Or.symm h

theorem fullRow (a : Fin (16*d+11)) :
    ∃ b : Fin (16*d+11), s.full a.val (16*d+10-b.val) := by
  by_cases e : 8*d+3 ≤ a.val
  · obtain ⟨x,h⟩ := s.rows hd e a.isLt
    have := (s.box hd h).2.2
    refine ⟨⟨16*d+10-x,by omega⟩,.inl ?_⟩
    change s.half a.val (16*d+10-(16*d+10-x))
    rwa [show 16*d+10-(16*d+10-x) = x by omega]
  obtain ⟨b,h⟩ := s.cols (x := 16*d+10-a.val) (by omega) (by omega)
  have := (s.armBox hd h).2.2.1
  refine ⟨⟨b,this⟩,.inr ⟨a.isLt,by simp; omega,?_⟩⟩
  change s.B (16*d+10-a.val) (16*d+10-(16*d+10-b))
  rwa [show 16*d+10-(16*d+10-b) = b by omega]

theorem unique {a x y : ℕ} (hx : s.full a x) (hy : s.full a y) : x = y := by
  rcases hx with h|h <;> rcases hy with k|k
  · exact (s.matching hd).opening h k
  · exact ((s.nw hd k).1.not_ge (s.box hd h).1).elim
  · exact ((s.nw hd h).1.not_ge (s.box hd k).1).elim
  have := (s.matching hd).closing (.inr h.2.2) (.inr k.2.2)
  have := h.2.1
  have := k.2.1
  omega

/-- The symmetric completion is an actual avoiding involution with first
contact m. Its complete graph uses exactly these cells on and beyond m. -/
theorem genuine :
    ∃ p : AvInv (16*d+11), Square.First p ⟨8*d+3,by omega⟩ ∧
      ∀ a : Fin (16*d+11), s.full a.val (16*d+10-(p.val a).val) := by
  choose f h using s.fullRow hd
  have inv : Function.Involutive f := by
    intro a
    have t : s.full (f a).val (16*d+10-a.val) := by
      have eq : 16*d+10-(16*d+10-(f a).val) = (f a).val := by omega
      rcases h a with (e|e)|e
      · exact .inl (.inl (by simpa only [eq] using s.transpose hd e))
      · refine .inr ⟨(f a).isLt,by omega,?_⟩
        change s.B.flip (16*d+10-(16*d+10-a.val)) (16*d+10-(f a).val)
        rwa [show 16*d+10-(16*d+10-a.val) = a.val by omega]
      · apply Or.inl
        apply Or.inr
        have e' := e.2.2
        change s.B.flip (16*d+10-(16*d+10-(f a).val)) (16*d+10-a.val) at e'
        rwa [eq] at e'
    have := s.unique hd t (h (f a))
    exact Fin.ext (by omega)
  let q : Equiv.Perm (Fin (16*d+11)) := ⟨f,f,inv,inv⟩
  have av : Avoids1324 q := by
    intro i j k l ij jk kl ik kj jl
    change f i < f k at ik
    change f k < f j at kj
    change f j < f l at jl
    exact s.fullFree hd (h i) (h j) (h k) (h l) ij jk kl (by omega) (by omega) (by omega)
  refine ⟨⟨q,av,Equiv.ext inv⟩,⟨?_,?_⟩,h⟩
  · let a : Fin (16*d+11) := ⟨8*d+3,by omega⟩
    have e : s.full a.val (8*d+8) := .inl (.inr (.inl ⟨rfl,rfl⟩))
    have := s.unique hd e (h a)
    exact ⟨a,le_rfl,show (f a).val ≤ 8*d+3 by omega⟩
  · intro a
    change 8*d+3 ≤ a.val ∨ 8*d+3 ≤ (f a).val
    rcases h a with t|t
    · exact .inl (s.box hd t).1
    have := (s.nw hd t).2
    omega

end Av1324Involution.Cell.Sharp.Side
