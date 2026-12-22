module

public import Av1324Involution.Defs
public import Mathlib.Data.Finset.Max

/-! # The first occupied square

The two off-diagonal arms are transposes. In the central square 213 is
excluded, including when the point at first contact lies on the diagonal.
The split inside that square separates complete arcs from fixed points.
-/

public section
namespace Av1324Involution
namespace Square

variable {n : ℕ} (p : AvInv n)

@[simp] theorem twice (i : Fin n) : p.val (p.val i) = i :=
  DFunLike.congr_fun p.property.2 i

/-- The least upper coordinate of a point. Indices start at zero. -/
def contact (hn : 0 < n) : Fin n :=
  (Finset.univ.image fun i ↦ max i (p.val i)).min'
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0,hn⟩ : Fin n))⟩

variable {p} {m : Fin n}

/-- The closed first square has a point and the open square has none. -/
structure First (p : AvInv n) (m : Fin n) : Prop where
  hit : ∃ i, i ≤ m ∧ p.val i ≤ m
  empty : ∀ i, m ≤ i ∨ m ≤ p.val i

theorem contact_first (p : AvInv n) (hn : 0 < n) : First p (contact p hn) := by
  constructor
  · have h : contact p hn ∈ Finset.univ.image (fun i ↦ max i (p.val i)) :=
      Finset.min'_mem _ _
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact ⟨i,e ▸ le_max_left _ _,e ▸ le_max_right _ _⟩
  · intro i
    exact le_max_iff.mp (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- A central point has both coordinates at or above the cut. -/
@[expose] def Core (p : AvInv n) (m i : Fin n) := m ≤ i ∧ m ≤ p.val i

theorem core_swap {i} (h : Core p m i) : Core p m (p.val i) :=
  ⟨h.2,by simpa using h.1⟩

theorem First.separated (h : First p m) {i j : Fin n} (hi : i < m) (hj : p.val j < m) :
    i < j ∧ p.val j < p.val i :=
  ⟨hi.trans_le ((h.empty j).resolve_right hj.not_ge),
    hj.trans_le ((h.empty i).resolve_left hi.not_ge)⟩

/-- The first and second entries of a central descent are strictly above
the cut in position and value respectively. -/
theorem First.descent (h : First p m) {i j : Fin n} (hi : Core p m i) (hj : Core p m j)
    (ij : i < j) (ji : p.val j < p.val i) : m < i ∧ m < p.val j := by
  obtain ⟨x,hx,hy⟩ := h.hit
  have aux (a b : Fin n) (ha : Core p m a) (hb : Core p m b)
      (ab : a < b) (ba : p.val b < p.val a) : m < a := by
    apply ha.1.lt_of_ne
    intro e
    have hx' : x ≠ a := by
      rintro rfl
      exact ba.not_ge (hy.trans hb.2)
    have hy' : p.val x ≠ a := by
      intro eq
      have t : p.val a = x := by rw [← eq, twice]
      exact ba.not_ge (t.le.trans (hx.trans hb.2))
    have t := (h.empty x).elim (fun z ↦ hx' (hx.antisymm z |>.trans e))
      (fun z ↦ hy' (hy.antisymm z |>.trans e))
    exact t
  exact ⟨aux i j hi hj ij ji, aux _ _ (core_swap hj) (core_swap hi) ji (by simpa)⟩

/-- The central cell avoids 213, even when the corner is occupied. -/
theorem First.no213 (h : First p m) {i j k : Fin n} (hi : Core p m i) (hj : Core p m j)
    (ij : i < j) (jk : j < k) (ji : p.val j < p.val i) (ik : p.val i < p.val k) :
    False := by
  obtain ⟨x,hx,hy⟩ := h.hit
  obtain ⟨a,b⟩ := h.descent hi hj ij ji
  exact p.property.1 x i j k (hx.trans_lt a) ij jk (hy.trans_lt b) ji ik

/-- Every left endpoint and every fixed point precedes every right endpoint
in the central square. Thus a single gap encodes the midpoint of the contour. -/
theorem First.split (h : First p m) {i j : Fin n} (hi : Core p m i) (hj : Core p m j)
    (li : i ≤ p.val i) (rj : p.val j < j) : i < j := by
  by_contra! e
  have lt := e.lt_of_ne (by rintro rfl; exact rj.not_ge li)
  exact h.no213 (core_swap hj) hj rj lt (by simpa) (by simpa using lt.trans_le li)

/-- Only the fixed points can pass through the central cut. -/
theorem First.gap (h : First p m) :
    ∃ c : ℕ, c ≤ n ∧ ∀ i, Core p m i → (i.val < c ↔ i ≤ p.val i) := by
  classical
  let s := Finset.univ.filter fun i ↦ Core p m i ∧ i ≤ p.val i
  by_cases hs : s.Nonempty
  · let a := s.max' hs
    have ha := (Finset.mem_filter.mp (s.max'_mem hs)).2
    refine ⟨a.val+1,a.isLt,fun i hi ↦ ⟨fun e ↦ ?_,fun t ↦ ?_⟩⟩
    · exact le_of_not_gt fun t ↦ (h.split ha.1 hi ha.2 t).not_ge (Nat.le_of_lt_succ e)
    · exact Nat.lt_succ_of_le (s.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,t⟩))
  · exact ⟨0,Nat.zero_le _,fun i hi ↦ ⟨fun e ↦ by omega,fun t ↦
      (hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,t⟩⟩).elim⟩⟩

end Square
end Av1324Involution
