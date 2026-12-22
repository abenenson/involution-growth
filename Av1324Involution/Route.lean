module

public import Av1324Involution.Arm

/-! # Coordinate ownership on a homogeneous family

A rank in a splice is supplied by one of the two inputs, unless it was
deleted everywhere. A common deleted rank belonged to every input.
-/

@[expose] public section
namespace Av1324Involution.Cell
variable {ι : Type} {F G : ι → Prop} {X Y : ι → ι → Prop} {p : Prop}

/-- Ownership of a coordinate, with common deletions. -/
def Route (p : Prop) [Decidable p] (F : ι → Prop) (X : ι → ι → Prop) :=
  (∀ i j, X i j ↔ F (if p then i else j)) ∨ ((∀ i, F i) ∧ ∀ i j, ¬ X i j)

/-- Ownership outside the shared strip. -/
def Routed (F : ι → Prop) (X : ι → ι → Prop) :=
  ∃ b : Bool, Route (b = true) F X

namespace Route
variable [Decidable p]


theorem src (h : Route p F X) (i j) (e : X i j) : F (if p then i else j) :=
  h.elim (fun a ↦ (a i j).mp e) fun a ↦ (a.2 i j e).elim

theorem any (h : Route p F X) : Routed F X := by
  refine ⟨decide p,?_⟩
  simpa [Route] using h

theorem union (h : Route p F X) (k : Route p G Y) (sep : ∀ i, F i → G i → False) :
    Route p (fun i ↦ F i ∨ G i) (fun i j ↦ X i j ∨ Y i j) := by
  rcases h with a | ⟨a,b⟩
  · rcases k with c | ⟨c,d⟩
    · exact .inl fun i j ↦ or_congr (a i j) (c i j)
    exact .inr ⟨fun i ↦ .inr (c i),fun i j ↦ not_or_intro
      (fun t ↦ sep _ ((a i j).mp t) (c _)) (d i j)⟩
  exact .inr ⟨fun i ↦ .inl (a i),fun i j ↦ not_or_intro (b i j)
    (fun t ↦ sep _ (a _) (k.src i j t))⟩

theorem mask {E : Prop} (full : E → ∀ i, F i)
    (e : ∀ i j, X i j ↔ F (if p then i else j) ∧ ¬ E) : Route p F X := by
  by_cases he : E
  · exact .inr ⟨full he,fun i j t ↦ ((e i j).mp t).2 he⟩
  exact .inl fun i j ↦ by simpa [he] using e i j

end Route

theorem Routed.src (h : Routed F X) {i j} (e : X i j) : ∃ k, F k := by
  obtain ⟨_,a⟩ := h
  exact ⟨_,a.src i j e⟩

theorem Routed.const (h : Routed F X) (e : ∀ i j, F i ↔ F j) (i j k l) :
    X i j ↔ X k l := by
  obtain ⟨_,a|⟨_,b⟩⟩ := h
  · exact (a _ _).trans ((e _ _).trans (a _ _).symm)
  · exact iff_of_false (b _ _) (b _ _)

variable {n u v h l b c d : ℕ} {A : ι → Arm n u v h l b c}

/-- The initial strip of the output. -/
def front (A : ι → Arm n u v h l b c) (d : ℕ) (bad : Finset ℕ) (i j : ι) :=
  (A i).chain.join (A j).chain d bad

/-- Pairing certificate with the open edge to the preceding cell. -/
structure Paired (A : ι → Arm n u v h l b c) (d : ℕ) where
  bad : Finset ℕ
  out : ι → ι → Cell
  op : ∀ i j, (A i).chain.lostOp d bad = (A j).chain.lostOp d bad
  cl : ∀ i j, (A i).chain.lostCl d bad = (A j).chain.lostCl d bad
  plot : ∀ i j, Plot n ((front A d bad i j).add (out i j))
  low : ∀ i j a x, out i j a x → l ≤ a ∧ c ≤ x
  early : ∀ a < b, Route (a < u) (fun i ↦ (A i).tail.row a) (fun i j ↦ (out i j).row a)
  late : ∀ a, b ≤ a → Routed (fun i ↦ (A i).tail.row a) (fun i j ↦ (out i j).row a)
  col : ∀ x, Routed (fun i ↦ (A i).tail.col x) (fun i j ↦ (out i j).col x)
  recover : ∀ i j k m, out i j = out k m → out j i = out m k → (A i).tail = (A k).tail

namespace Paired
variable (Z : Paired A d)

/-- Retained staircase in this orientation. -/
def full (i j : ι) := (front A d Z.bad i j).add (Z.out i j)

theorem headRow (a) : Route (a < u) (fun i ↦ (A i).head.row a)
    (fun i j ↦ (front A d Z.bad i j).row a) := by
  by_cases t : a < u
  · cases isEmpty_or_nonempty ι with
    | inl e => exact .inl fun i ↦ (e.false i).elim
    | inr e =>
      obtain ⟨k⟩ := e
      apply Route.mask (E := a ∈ (A k).chain.lostOp d Z.bad)
      · intro h i
        rw [Z.op k i] at h
        obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
        exact ⟨_,((A i).chain.arc (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).1⟩
      intro i j
      simp only [front, Chain.join_row _ _ _ _ (A i).front (A i).cut (A j).cut,
        ite_eq_left t,Z.op k i]
  exact .inl fun i j ↦ by
    simp only [front, Chain.join_row _ _ _ _ (A i).front (A i).cut (A j).cut, ite_eq_right t]

theorem headCol (x) : Route (x < v) (fun i ↦ (A i).head.col x)
    (fun i j ↦ (front A d Z.bad i j).col x) := by
  by_cases t : x < v
  · exact .inl fun i j ↦ by
      simp only [front, Chain.join_col _ _ _ _ (A j).front (A i).cut (A j).cut, ite_eq_left t]
  cases isEmpty_or_nonempty ι with
  | inl e => exact .inl fun i ↦ (e.false i).elim
  | inr e =>
    obtain ⟨k⟩ := e
    apply Route.mask (E := x ∈ (A k).chain.lostCl d Z.bad)
    · intro h i
      rw [Z.cl k i] at h
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact ⟨_,((A i).chain.arc (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)).1⟩
    intro i j
    simp only [front, Chain.join_col _ _ _ _ (A j).front (A i).cut (A j).cut,
      ite_eq_right t,Z.cl k j]


theorem high {i j a x} (t : front A d Z.bad i j a x) : a < b ∧ x < c := by
  obtain ⟨_,e⟩ := (Z.headRow a).src i j ⟨x,t⟩
  obtain ⟨_,f⟩ := (Z.headCol x).src i j ⟨a,t⟩
  exact ⟨((A _).high e).1,((A _).high f).2⟩

theorem fullRow (a) : Routed (fun i ↦ ((A i).head.add (A i).tail).row a)
    (fun i j ↦ (Z.full i j).row a) := by
  by_cases lt : a < b
  · have r := (Z.headRow a).union (Z.early a lt) (by
      rintro i ⟨x,hx⟩ ⟨y,hy⟩
      have eq := (A i).plot.matchg.opening (.inl hx) (.inr hy)
      have := ((A i).high hx).2
      have := ((A i).lo hy).2
      omega)
    simpa only [full,row,add,exists_or] using r.any
  have ex (i) : ¬ (A i).head.row a := fun ⟨_,h⟩ ↦ lt ((A i).high h).1
  have ey (i j) : ¬ (front A d Z.bad i j).row a := fun ⟨_,h⟩ ↦ lt (Z.high h).1
  simpa only [full,row,add,exists_or,show ∀ i, ¬ ∃ x, (A i).head a x from ex,
    show ∀ i j, ¬ ∃ x, front A d Z.bad i j a x from ey,false_or] using Z.late a (by omega)

theorem parts {i j k m} (eq : Z.full i j = Z.full k m) :
    front A d Z.bad i j = front A d Z.bad k m ∧ Z.out i j = Z.out k m := by
  constructor <;> funext a x <;> apply propext <;>
    have e : front A d Z.bad i j a x ∨ Z.out i j a x ↔
        front A d Z.bad k m a x ∨ Z.out k m a x :=
      iff_of_eq (congrFun (congrFun eq a) x)
  · by_cases lt : x < c
    · simpa only [show ¬ Z.out i j a x from fun t ↦ lt.not_ge (Z.low i j a x t).2,
        show ¬ Z.out k m a x from fun t ↦ lt.not_ge (Z.low k m a x t).2,or_false] using e
    exact iff_of_false (fun t ↦ lt (Z.high t).2) (fun t ↦ lt (Z.high t).2)
  · by_cases lt : x < c
    · exact iff_of_false (fun t ↦ lt.not_ge (Z.low i j a x t).2)
        (fun t ↦ lt.not_ge (Z.low k m a x t).2)
    simpa only [show ¬ front A d Z.bad i j a x from fun t ↦ lt (Z.high t).2,
      show ¬ front A d Z.bad k m a x from fun t ↦ lt (Z.high t).2,false_or] using e

theorem decode {i j k m} (eq : Z.full i j = Z.full k m) (rev : Z.full j i = Z.full m k) :
    (A i).head = (A k).head ∧ (A i).tail = (A k).tail := by
  obtain ⟨f,g⟩ := Z.parts eq
  obtain ⟨r,s⟩ := Z.parts rev
  exact ⟨(A i).chain.recover (A j).chain d Z.bad (A k).chain (A m).chain
    (A i).cut (A j).cut (A k).cut (A m).cut (Z.op i k) (Z.cl i k) f r,
    Z.recover _ _ _ _ g s⟩

end Paired
end Av1324Involution.Cell
