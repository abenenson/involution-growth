module

public import Av1324Involution.Support

/-! # Sweeping a staircase in alternating rank coordinates -/

@[expose] public section
namespace Av1324Involution.Cell

/-- Union of two sets of vertices. -/
def add (P Q : Cell) : Cell := fun a x ↦ P a x ∨ Q a x

variable {P Q R : Cell}

theorem Free.sub (h : Free Q) (le : ∀ a x, P a x → Q a x) : Free P :=
  fun _ _ _ _ _ _ _ _ a b c d ↦ h (le _ _ a) (le _ _ b) (le _ _ c) (le _ _ d)

theorem Matching.sub (h : Matching Q) (le : ∀ a x, P a x → Q a x) : Matching P :=
  ⟨fun _ _ _ a b ↦ h.opening (le _ _ a) (le _ _ b),
    fun _ _ _ a b ↦ h.closing (le _ _ a) (le _ _ b)⟩

/-- A finite plot inside the original coordinate square. -/
structure Plot (n : ℕ) (P : Cell) : Prop where
  matchg : Matching P
  free : Free P
  box : ∀ ⦃a x⦄, P a x → a < n ∧ x < n

variable {n u v h l b c : ℕ}

/-- The current cell and the part below it. The next cut is b, just after
the last opening, or l if the cell is empty. -/
structure Arm (n u v h l b c : ℕ) where
  head : Cell
  tail : Cell
  plot : Plot n (head.add tail)
  valid : Valid head
  cut : Cut head u v
  chain : Chain head u v h
  lo : ∀ ⦃a x⦄, tail a x → l ≤ a ∧ c ≤ x
  high : ∀ ⦃a x⦄, head a x → a < b ∧ x < c
  last : b = l ∨ ∃ a x, head a x ∧ b = a+1
  le : b ≤ n
  low : l ≤ b
  stop : c ≤ n

namespace Arm
variable (A : Arm n u v h l b c)

def next : Cell := fun y a ↦ A.tail a y ∧ a < b
def rest : Cell := fun y a ↦ A.tail a y ∧ b ≤ a


theorem front : Matching A.head :=
  A.plot.matchg.sub fun _ _ e ↦ .inl e

theorem back : Plot n A.tail :=
  ⟨A.plot.matchg.sub fun _ _ e ↦ .inr e,A.plot.free.sub fun _ _ e ↦ .inr e,
    fun _ _ e ↦ A.plot.box (.inr e)⟩

theorem next_valid : Valid A.next := by
  intro y z t i j k hi hj hk yz zt ij ki
  have low := (A.lo hj.1).1
  obtain rfl|⟨a,x,ha,eq⟩ := A.last
  · exact hj.2.not_ge low
  have ja : j < a := by
    have lt := hj.2
    have ne : j ≠ a := by
      rintro rfl
      have e := A.plot.matchg.opening (.inl ha) (.inr hj.1)
      exact (A.high ha).2.not_ge (e ▸ (A.lo hj.1).2)
    omega
  exact A.plot.free (.inr hk.1) (.inr hi.1) (.inr hj.1) (.inl ha)
    ki ij ja ((A.high ha).2.trans_le (A.lo hi.1).2) yz zt

theorem legal : Legal A.head A.next := by
  rintro i j k m ij jk km ⟨a,z,ha,hz,za⟩ ⟨x,y,hx,hy,yx⟩
  exact A.plot.free (.inr ha.1) (.inl hx) (.inr hz.1) (.inl hy) ij jk km yx
    ((A.high hx).2.trans_le (A.lo hz.1).2) za

theorem step :
    ∃ b' ≤ n, ∃ u' ≤ b', ∃ h' ≤ u', ∃ B : Arm n u' u h' c b' b,
      B.head = A.next ∧ B.tail = A.rest := by
  classical
  have hm := A.back.matchg.flip.sub (P := A.next) (fun _ _ e ↦ e.1)
  let s := (Finset.range n).filter A.next.row
  have mem {y i} (e : A.next y i) : y ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (A.back.box e.1).2,_,e⟩
  have stop : ∃ b' ≤ n, c ≤ b' ∧ (∀ y i, A.next y i → y < b') ∧
      (b' = c ∨ ∃ y i, A.next y i ∧ b' = y+1) := by
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
      exact ⟨_,(A.back.box hi.1).2,(A.lo hi.1).2.trans (Nat.le_succ _),
        fun _ _ t ↦ Nat.lt_succ_of_le (s.le_max' _ (mem t)),.inr ⟨_,_,hi,rfl⟩⟩
    exact ⟨c,A.stop,le_rfl,fun _ _ t ↦ (hs ⟨_,mem t⟩).elim,.inl rfl⟩
  obtain ⟨b',bn,cb,hb,last⟩ := stop
  obtain ⟨u',ub,hc⟩ := A.next_valid.propagate (fun _ _ _ p q ↦ hm.opening p q) u b' hb
  obtain ⟨h',hu,⟨ch⟩⟩ := chain_exists hm hc
  have sub : ∀ y a, A.next.add A.rest y a → A.tail.flip y a :=
    fun _ _ e ↦ e.elim And.left And.left
  refine ⟨b',bn,u',ub,h',hu,⟨A.next,A.rest,⟨A.back.matchg.flip.sub sub,
    A.back.free.flip.sub sub,?_⟩,A.next_valid,hc,ch,?_,fun y i e ↦ ⟨hb y i e,e.2⟩,
    last,bn,cb,A.le⟩,rfl,rfl⟩
  · exact fun _ _ e ↦ (A.back.box (sub _ _ e)).symm
  · exact fun _ _ e ↦ ⟨(A.lo e.1).2,e.2⟩

end Arm
end Av1324Involution.Cell
