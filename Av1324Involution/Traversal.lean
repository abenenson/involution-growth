module
public import Av1324Involution.Forest
public import Av1324Involution.Color
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Permutation

/-! # Traversal orders of monochromatic points -/
@[expose] public section
namespace Av1324Involution

open List Forest

/-- Two preorders, reversing the children and the roots between traversals. -/
inductive Tracks {α : Type} : Forest → List α → List α → Prop
  | nil : Tracks nil [] []
  | node {f g : Forest} {u v w z : List α} (a : α) :
    Tracks f u v → Tracks g w z → Tracks (node f g) (a :: (u ++ w)) (z ++ a :: v)

variable {α β : Type} {f g : Forest} {u v w z : List α}


namespace Tracks

theorem join (h : Tracks f u v) (k : Tracks g w z) :
    Tracks (f.join g) (u ++ w) (z ++ v) := by
  induction h with
  | nil => simpa [Forest.join]
  | node x a _ _ ih =>
    simpa [Forest.join] using Tracks.node x a ih

theorem reflect (h : Tracks f u v) : Tracks f.mirror v u := by
  induction h with
  | nil => exact .nil
  | node x _ _ ic ir =>
    simpa [mirror] using ir.join (.node x ic .nil)

theorem map (h : Tracks f u v) (p : α → β) : Tracks f (u.map p) (v.map p) := by
  induction h with
  | nil => exact .nil
  | node x _ _ ic ir =>
    simpa using Tracks.node (p x) ic ir

theorem perm (h : Tracks f u v) : u.Perm v := by
  induction h with
  | nil => exact .nil
  | node x _ _ ic ir =>
    exact ((ic.append ir).cons x).trans (perm_append_comm (l₁ := x :: _) (l₂ := _))

theorem length (h : Tracks f u v) : f.path.length = 2 * u.length := by
  induction h with
  | nil => rfl
  | node x _ _ ic ir => simp [path,ic,ir]; omega

theorem unique (h : Tracks f u v) (k : Tracks f u w) : v = w := by
  induction h generalizing w with
  | nil => cases k; rfl
  | @node f g u v r z x a b ia ib =>
    generalize he : x :: (u ++ r) = l at k
    cases k with
    | node y c d =>
      obtain ⟨rfl,hc⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := List.append_inj hc (by have := a.length; have := c.length; omega)
      rw [ia c,ib d]

end Tracks


section
variable [LinearOrder α] [LinearOrder β] {q : α → β}

/-- On the selected points, a 213 cannot occur. -/
def NoValley (q : α → β) (u : List α) : Prop :=
  ∀ i ∈ u, ∀ j ∈ u, ∀ k ∈ u, i < j → j < k → q j < q i → q i < q k → False

private theorem cut {x : α} {l : List α} (inj : Function.Injective q)
    (h : (x :: l).Pairwise (· < ·)) (hv : NoValley q (x :: l)) :
    ∃ a b, l = a ++ b ∧ (∀ y ∈ a, q x < q y) ∧ (∀ y ∈ b, q y < q x) := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨hx,hy⟩ := pairwise_cons.mp h
    have xy := hx y (by simp)
    rcases lt_or_gt_of_ne (inj.ne xy.ne) with lt | lt
    · obtain ⟨a,b,he,ha,hb⟩ := ih
        (pairwise_cons.mpr ⟨fun z hz ↦ hx z (by simp [hz]), (pairwise_cons.mp hy).2⟩)
        (fun i hi j hj k hk ↦ hv i (by grind) j (by grind) k (by grind))
      exact ⟨y::a,b,by simp [he],by simpa [lt] using ha,hb⟩
    · refine ⟨[],y::ys,rfl,by simp,?_⟩
      intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · exact lt
      · have xz := hx z (by simp [hz])
        exact (lt_or_gt_of_ne (inj.ne xz.ne)).resolve_left
          (hv x (by simp) y (by simp) z (by simp [hz]) xy (pairwise_cons.mp hy |>.1 z hz) lt)

/-- Split a 213-avoider at its first entry to build its forest. -/
theorem traversal (inj : Function.Injective q) (l : List α) (h : l.Pairwise (· < ·))
    (hv : NoValley q l) : ∃ f v, Tracks f l v ∧ v.Pairwise (fun x y ↦ q x < q y) := by
  induction l using WellFounded.induction (measure (@List.length α)).wf with
  | h l ih =>
    cases l with
    | nil => exact ⟨nil,[],.nil,.nil⟩
    | cons x l =>
      obtain ⟨a,b,rfl,ha,hb⟩ := cut inj h hv
      obtain ⟨hh,hk,_⟩ := pairwise_append.mp (pairwise_cons.mp h).2
      obtain ⟨f,u,hu,pu⟩ := ih a (by change a.length < _; simp) hh
        (fun i hi j hj k hk ↦ hv i (by simp [hi]) j (by simp [hj]) k (by simp [hk]))
      obtain ⟨g,v,hv',pv⟩ := ih b (by change b.length < _; simp) hk
        (fun i hi j hj k hk ↦ hv i (by simp [hi]) j (by simp [hj]) k (by simp [hk]))
      have high (z) (hz : z ∈ u) := ha z (hu.perm.mem_iff.mpr hz)
      refine ⟨_,_,.node x hu hv',pairwise_append.mpr
        ⟨pv,pairwise_cons.mpr ⟨high,pu⟩,?_⟩⟩
      intro y hy z hz
      have lt := hb y (hv'.perm.mem_iff.mpr hy)
      rcases mem_cons.mp hz with rfl | hz
      · exact lt
      · exact lt.trans (high z hz)

end

end Av1324Involution
