module

public import Av1324Involution.Join

/-! # Stairs of cells on the two rank axes

The horizontal coordinate increases to the right and the second increases
downward. Exchanging the axes preserves the forbidden configuration.
-/

@[expose] public section
namespace Av1324Involution.Cell

/-- Pattern avoidance in the two increasing traversal orders. -/
def Free (P : Cell) : Prop :=
  ∀ ⦃a b c d x y z t⦄, P a x → P b y → P c z → P d t →
    a < b → b < c → c < d → t < y → y < z → z < x → False

def flip (P : Cell) : Cell := fun x a ↦ P a x

variable {P Q : Cell}

theorem Free.flip (h : Free P) : Free P.flip := by
  intro a b c d x y z t ha hb hc hd ab bc cd ty yz zx
  exact h hd hb hc ha ty yz zx ab bc cd

/-- One step in a column. The other direction follows by exchanging axes. -/
theorem join_free (hp : Valid P) (hq : Valid Q) (h : Legal P Q)
    (sep : ∀ ⦃a x b y⦄, P a x → Q y b → x < y) :
    Free (fun a x ↦ P a x ∨ Q x a) := by
  intro a b c d x y z t ha hb hc hd ab bc cd ty yz zx
  rcases hb with hb|hb
  · rcases hd with hd|hd
    · rcases hc with hc|hc
      · exact hp hb hc hd bc cd yz ty
      rcases ha with ha|ha
      · exact (sep ha hc).not_ge zx.le
      exact h ab bc cd ⟨_,_,ha,hc,zx⟩ ⟨_,_,hb,hd,ty⟩
    · exact (sep hb hd).not_ge ty.le
  rcases ha with ha|ha
  · exact (sep ha hb).not_ge (yz.trans zx).le
  rcases hc with hc|hc
  · exact (sep hc hb).not_ge yz.le
  exact hq hb hc ha yz zx bc ab

/-- Points in non-neighbouring cells are strictly skew separated. -/
def Apart (P Q : Cell) : Prop := ∀ ⦃a x b y⦄, P a x → Q b y → a < b ∧ x < y

/-- Gluing across an overlap. A pattern cannot use both exclusive ends
if they are skew and the first lies above the overlap. -/
theorem glue {R : Cell}
    (left : Free (fun a x ↦ P a x ∨ Q a x))
    (right : Free (fun a x ↦ Q a x ∨ R a x))
    (pq : ∀ ⦃a x b y⦄, P a x → Q b y → x < y)
    (pr : Apart P R) :
    Free (fun a x ↦ P a x ∨ Q a x ∨ R a x) := by
  intro a b c d x y z t ha hb hc hd ab bc cd ty yz zx
  by_cases xd : P d t
  · have aux {i j} (e : P i j ∨ Q i j ∨ R i j) (lt : i < d) : P i j ∨ Q i j := by
      rcases e with p|q|r
      · exact .inl p
      · exact .inr q
      exact ((pr xd r).1.not_ge lt.le).elim
    exact left (aux ha (by omega)) (aux hb (by omega)) (aux hc cd) (.inl xd)
      ab bc cd ty yz zx
  have other := hd.resolve_left xd
  have aux {i j} (e : P i j ∨ Q i j ∨ R i j) (lt : t < j) : Q i j ∨ R i j := by
    refine e.resolve_left fun p ↦ ?_
    exact other.elim (fun q ↦ (pq p q).not_ge lt.le) (fun r ↦ (pr p r).2.not_ge lt.le)
  exact right (aux ha (by omega)) (aux hb ty) (aux hc (by omega)) other ab bc cd ty yz zx

end Av1324Involution.Cell
