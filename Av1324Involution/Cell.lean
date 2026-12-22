module

public import Mathlib.Data.Finset.Max

/-! # Cells represented by their two traversal ranks

Write a vertex as (opening, closing), both in reading order. A column cell
uses increasing position and decreasing value, and a row cell exchanges
them. The no-valley condition expresses 213 avoidance in the first case
and 132 avoidance in the second. A cut retains the original coordinates,
so matched-pair deletions just restrict the relation.
-/

@[expose] public section
namespace Av1324Involution

/-- A partial matching of openings to closings. -/
abbrev Cell := ℕ → ℕ → Prop

namespace Cell
variable {P Q R : Cell} {u v : ℕ}

/-- Excludes a valley in the order dual of the closing list. -/
def Valid (P : Cell) : Prop :=
  ∀ ⦃a b c x y z⦄, P a x → P b y → P c z → a < b → b < c → x < y → z < x → False

/-- A cut can split arcs only between the two traversal prefixes.
Through arcs are nested. -/
structure Cut (P : Cell) (u v : ℕ) : Prop where
  early : ∀ ⦃a x⦄, P a x → x < v → a < u
  chain : ∀ ⦃a b x y⦄, P a x → P b y → a < b → b < u → v ≤ x → v ≤ y → y ≤ x

/-- Propagation from a prescribed number of closings. -/
theorem Valid.propagate (h : Valid P) (uniq : ∀ a x y, P a x → P a y → x = y)
    (v n : ℕ) (hb : ∀ a x, P a x → a < n) :
    ∃ u ≤ n, Cut P u v := by
  classical
  let s := (Finset.range n).filter fun a ↦ ∃ x < v, P a x
  have mem {a x} (ha : P a x) (hx : x < v) : a ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hb _ _ ha), x,hx,ha⟩
  by_cases hs : s.Nonempty
  · let c := s.max' hs
    obtain ⟨z,hz,hc⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
    refine ⟨c+1,hb _ _ hc,fun _ _ ha hx ↦ Nat.lt_succ_of_le
      (s.le_max' _ (mem ha hx)),?_⟩
    intro a b x y ha hy ab bc vx vy
    by_cases e : b = c
    · subst b
      have := uniq _ _ _ hy hc
      omega
    exact le_of_not_gt fun xy ↦ h ha hy hc ab (by omega) xy (by omega)
  · exact ⟨0, Nat.zero_le _,fun _ _ ha hx ↦ (hs ⟨_,mem ha hx⟩).elim,
      fun _ _ _ _ _ _ _ e ↦ (Nat.not_lt_zero _ e).elim⟩

/-- The crossing parts of a spliced cell, indexed by original endpoints. -/
def Through (P : Cell) (u v a x : ℕ) : Prop := P a x ∧ a < u ∧ v ≤ x

/-- A splice preserves the two complete halves, with possible erasures.
Its through pairs carry original endpoints from both halves. -/
structure Splice (P Q R : Cell) (u v : ℕ) : Prop where
  left : ∀ ⦃a x⦄, R a x → x < v → P a x
  right : ∀ ⦃a x⦄, R a x → u ≤ a → Q a x
  cut : Cut R u v
  source : ∀ ⦃a x⦄, Through R u v a x → ∃ y, Through P u v a y
  target : ∀ ⦃a x⦄, Through R u v a x → ∃ b, Through Q u v b x

/-- Matched-pair pruning cannot destroy a splice certificate. -/
theorem Splice.restrict {S : Cell} (h : Splice P Q R u v)
    (e : ∀ a x, S a x → R a x) : Splice P Q S u v where
  left _ _ ha := h.left (e _ _ ha)
  right _ _ ha := h.right (e _ _ ha)
  cut := ⟨fun _ _ ha ↦ h.cut.early (e _ _ ha),
    fun _ _ _ _ ha hb ↦ h.cut.chain (e _ _ ha) (e _ _ hb)⟩
  source _ _ ha := h.source ⟨e _ _ ha.1,ha.2⟩
  target _ _ ha := h.target ⟨e _ _ ha.1,ha.2⟩

theorem Splice.valid (h : Splice P Q R u v) (hp : Valid P) (hq : Valid Q) : Valid R := by
  intro a b c x y z ha hb hc ab bc xy zx
  by_cases ax : x < v
  · have cu := h.cut.early hc (by omega)
    by_cases yv : y < v
    · exact hp (h.left ha ax) (h.left hb yv) (h.left hc (by omega)) ab bc xy zx
    obtain ⟨w,hw,_,vw⟩ := h.source ⟨hb,by omega,by omega⟩
    exact hp (h.left ha ax) hw (h.left hc (by omega)) ab bc (by omega) zx
  by_cases bu : b < u
  · exact xy.not_ge (h.cut.chain ha hb ab bu (by omega) (by omega))
  by_cases au : a < u
  · obtain ⟨d,hd,du,_⟩ := h.target ⟨ha,au,by omega⟩
    exact hq hd (h.right hb (by omega)) (h.right hc (by omega)) (by omega) bc xy zx
  exact hq (h.right ha (by omega)) (h.right hb (by omega)) (h.right hc (by omega))
    ab bc xy zx

end Cell
end Av1324Involution
