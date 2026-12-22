module

public import Av1324Involution.Cell

/-! # Legal joins after a change of matching

The two increasing pairs in an occurrence crossing a join interlace.
This is the forest criterion of Gu, written directly on traversal ranks.
-/

@[expose] public section
namespace Av1324Involution.Cell

variable {P Q R S T W : Cell} {u v w : ℕ}

/-- An increasing pair as seen in the opening order. -/
def Up (P : Cell) (a b : ℕ) : Prop := ∃ x y, P a x ∧ P b y ∧ y < x

/-- An increasing pair as seen in the closing order. -/
def Down (P : Cell) (x y : ℕ) : Prop := ∃ a b, P a x ∧ P b y ∧ b < a

/-- The two cells exclude the interlacing subsequence. -/
def Legal (P S : Cell) : Prop :=
  ∀ ⦃i j k l⦄, i < j → j < k → k < l → Down S i k → Up P j l → False

/-- Distinct endpoints in either traversal have distinct partners. -/
structure Matching (P : Cell) : Prop where
  opening : ∀ ⦃a x y⦄, P a x → P a y → x = y
  closing : ∀ ⦃a b x⦄, P a x → P b x → a = b

/-- The splice preserves all surviving opening pairs on the left. -/
theorem Splice.up_left (h : Splice P Q R u v) (hp : Cut P u v) (mp : Matching P)
    {a b} (ab : a < b) (bu : b < u) (e : Up R a b) : Up P a b := by
  obtain ⟨x,y,hx,hy,yx⟩ := e
  by_cases yv : y < v
  · by_cases xv : x < v
    · exact ⟨x,y,h.left hx xv,h.left hy yv,yx⟩
    obtain ⟨z,hz,_,vz⟩ := h.source ⟨hx,by omega,by omega⟩
    exact ⟨z,y,hz,h.left hy yv,by omega⟩
  obtain ⟨r,hr,_,vr⟩ := h.source ⟨hx,by omega,by omega⟩
  obtain ⟨s,hs,_,vs⟩ := h.source ⟨hy,bu,by omega⟩
  refine ⟨r,s,hr,hs,(hp.chain hr hs ab bu vr vs).lt_of_ne ?_⟩
  rintro rfl
  exact ab.ne (mp.closing hr hs)

/-- The splice preserves all surviving closing pairs on the right. -/
theorem Splice.down_right (h : Splice P Q R u v) (hq : Cut Q u v) (mq : Matching Q)
    {x y} (xy : x < y) (vx : v ≤ x) (e : Down R x y) : Down Q x y := by
  obtain ⟨a,b,ha,hb,ba⟩ := e
  by_cases ua : u ≤ a
  · by_cases ub : u ≤ b
    · exact ⟨a,b,h.right ha ua,h.right hb ub,ba⟩
    obtain ⟨d,hd,du,_⟩ := h.target ⟨hb,by omega,by omega⟩
    exact ⟨a,d,h.right ha ua,hd,by omega⟩
  obtain ⟨c,hc,cu,_⟩ := h.target ⟨ha,by omega,vx⟩
  obtain ⟨d,hd,du,_⟩ := h.target ⟨hb,by omega,by omega⟩
  refine ⟨c,d,hc,hd,?_⟩
  rcases lt_trichotomy d c with lt | rfl | gt
  · exact lt
  · exact (xy.ne (mq.opening hc hd)).elim
  · exact (xy.not_ge (hq.chain hc hd gt du vx (by omega))).elim

/-- Three tests for the retained through pairs. The outer test uses the
original left opening and the inner test the original right closing. -/
structure Compatible (P Q R S T W : Cell) (u v w : ℕ) : Prop where
  inner : ∀ ⦃j x l y⦄, Through R u v j x → Q l y → u ≤ l → y < x →
    ∃ l' ≥ u, Up P j l'
  outer : ∀ ⦃b k a i⦄, Through W w u b k → S a i → i < u → b < a →
    ∃ i' < u, Down T i' k
  across : ∀ ⦃j x b k a i l y⦄, Through R u v j x → Through W w u b k →
    S a i → Q l y → i < j → b < a → k < l → y < x → False

/-- Every forbidden quadruple either transfers to an original join or
violates one of the through-pair tests. -/
theorem splice_legal (f : Splice P Q R u v) (g : Splice S T W w u)
    (hp : Cut P u v) (ht : Cut T w u) (mp : Matching P) (mt : Matching T)
    (left : Legal P S) (right : Legal Q T) (test : Compatible P Q R S T W u v w) :
    Legal R W := by
  intro i j k l ij jk kl d e
  by_cases ku : k < u
  · obtain ⟨a,b,ha,hb,ba⟩ := d
    have ds : Down S i k := ⟨a,b,g.left ha (by omega),g.left hb ku,ba⟩
    by_cases lu : l < u
    · exact left ij jk kl ds (f.up_left hp mp (by omega) lu e)
    obtain ⟨x,y,hx,hy,yx⟩ := e
    have vy : v ≤ y := le_of_not_gt fun h ↦ lu (f.cut.early hy h)
    obtain ⟨z,uz,hz⟩ := test.inner ⟨hx,by omega,by omega⟩ (f.right hy (by omega))
      (by omega) yx
    exact left ij jk (ku.trans_le uz) ds hz
  obtain ⟨x,y,hx,hy,yx⟩ := e
  have ly := f.right hy (by omega)
  by_cases uj : u ≤ j
  · have eq : Up Q j l := ⟨x,y,f.right hx uj,ly,yx⟩
    by_cases ui : u ≤ i
    · exact right ij jk kl (g.down_right ht mt (by omega) ui d) eq
    obtain ⟨a,b,ha,hb,ba⟩ := d
    have aw := g.cut.early ha (by omega)
    obtain ⟨z,zu,hz⟩ := test.outer ⟨hb,by omega,by omega⟩ (g.left ha (by omega))
      (by omega) ba
    exact right (zu.trans_le uj) jk kl hz eq
  obtain ⟨a,b,ha,hb,ba⟩ := d
  have aw := g.cut.early ha (by omega)
  have vy : v ≤ y := le_of_not_gt fun h ↦ by have := f.cut.early hy h; omega
  exact test.across ⟨hx,by omega,by omega⟩ ⟨hb,by omega,by omega⟩
    (g.left ha (by omega)) ly ij ba kl yx

end Av1324Involution.Cell
