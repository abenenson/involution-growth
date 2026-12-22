module

public import Av1324Involution.Pruning
public import Av1324Involution.Grid

/-! # Tracking endpoints through the splice -/

@[expose] public section
namespace Av1324Involution.Cell

variable {P Q : Cell} {u v h : ℕ}

def row (P : Cell) (a : ℕ) := ∃ x, P a x

def col (P : Cell) (x : ℕ) := ∃ a, P a x

theorem Matching.flip (m : Matching P) : Matching P.flip :=
  ⟨fun _ _ _ a b ↦ m.closing a b,fun _ _ _ a b ↦ m.opening a b⟩

namespace Chain
open Finset

variable (A : Chain P u v h) (C : Chain Q u v h) (d : ℕ) (bad : Finset ℕ)

/-- Left endpoints removed by the initial shift or subsequent pruning. -/
def lostOp : Finset ℕ :=
  ((range h).filter (fun i ↦ i < d ∨ i-d ∈ bad)).image A.op

/-- Right endpoints removed by the initial shift or subsequent pruning. -/
def lostCl : Finset ℕ :=
  ((range h).filter (fun i ↦ h ≤ i+d ∨ i ∈ bad)).image A.cl

theorem lostOp_card : (A.lostOp d bad).card ≤ d + bad.card := by
  unfold lostOp
  refine card_image_le.trans ((card_le_card (t := range d ∪ bad.image (· + d)) ?_).trans ?_)
  · intro i hi
    by_cases lt : i < d
    · exact mem_union_left _ (mem_range.mpr lt)
    exact mem_union_right _ (mem_image.mpr
      ⟨i-d,((mem_filter.mp hi).2.resolve_left lt),by omega⟩)
  exact (card_union_le _ _).trans (Nat.add_le_add (card_range _).le card_image_le)

theorem lostCl_card : (A.lostCl d bad).card ≤ d + bad.card := by
  unfold lostCl
  refine card_image_le.trans ((card_le_card (t := Ico (h-d) h ∪ bad) ?_).trans ?_)
  · intro i hi
    obtain ⟨ri,lt|e⟩ := mem_filter.mp hi
    · exact mem_union_left _ (mem_Ico.mpr ⟨by omega,mem_range.mp ri⟩)
    · exact mem_union_right _ e
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ le_rfl)
  rw [Nat.card_Ico]
  omega

theorem op_eq {i j} (hi : i < h) (hj : j < h) (e : A.op i = A.op j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact ((A.inc l hj).ne e).elim
  · exact l
  exact ((A.inc l hi).ne e.symm).elim

theorem cl_eq {i j} (hi : i < h) (hj : j < h) (e : A.cl i = A.cl j) : i = j := by
  rcases lt_trichotomy i j with l|l|l
  · exact ((A.dec l hj).ne e.symm).elim
  · exact l
  exact ((A.dec l hi).ne e).elim

/-- Pairing after deletions specified in original right indices. -/
def join (A : Chain P u v h) (C : Chain Q u v h) (d : ℕ) (bad : Finset ℕ) :=
  A.mix C d (· ∉ bad)

theorem join_matching (mp : Matching P) (mq : Matching Q)
    (cp : Cut P u v) (cq : Cut Q u v) : Matching (A.join C d bad) := by
  have s := A.splice C d (· ∉ bad) cp cq
  have aux {a x y} (hx : A.join C d bad a x) (hy : A.join C d bad a y)
      (xv : x < v) : y = x := by
    have au := s.cut.early hx xv
    by_cases yv : y < v
    · exact mp.opening (s.left hy yv) (s.left hx xv)
    obtain ⟨z,hz,_,vz⟩ := s.source ⟨hy,au,by omega⟩
    have := mp.opening hz (s.left hx xv)
    omega
  have dual {a b x} (ha : A.join C d bad a x) (hb : A.join C d bad b x)
      (ua : u ≤ a) : b = a := by
    have vx := le_of_not_gt fun t ↦ (s.cut.early ha t).not_ge ua
    by_cases ub : u ≤ b
    · exact mq.closing (s.right hb ub) (s.right ha ua)
    obtain ⟨z,hz,zu,_⟩ := s.target ⟨hb,by omega,vx⟩
    have := mq.closing hz (s.right ha ua)
    omega
  constructor
  · intro a x y hx hy
    by_cases ua : u ≤ a
    · exact mq.opening (s.right hx ua) (s.right hy ua)
    by_cases xv : x < v
    · exact (aux hx hy xv).symm
    by_cases yv : y < v
    · exact aux hy hx yv
    obtain ⟨i,ih,_,ei,rfl⟩ := mixed (A := A) (C := C) (d := d) (keep := (· ∉ bad))
      ⟨hx,by omega,by omega⟩
    obtain ⟨j,jh,_,ej,rfl⟩ := mixed (A := A) (C := C) (d := d) (keep := (· ∉ bad))
      ⟨hy,by omega,by omega⟩
    have := A.op_eq ih jh (ei.symm.trans ej)
    rw [show i = j by omega]
  · intro a b x ha hb
    by_cases xv : x < v
    · exact mp.closing (s.left ha xv) (s.left hb xv)
    by_cases ua : u ≤ a
    · exact (dual ha hb ua).symm
    by_cases ub : u ≤ b
    · exact dual hb ha ub
    obtain ⟨i,ih,_,rfl,ei⟩ := mixed (A := A) (C := C) (d := d) (keep := (· ∉ bad))
      ⟨ha,by omega,by omega⟩
    obtain ⟨j,jh,_,rfl,ej⟩ := mixed (A := A) (C := C) (d := d) (keep := (· ∉ bad))
      ⟨hb,by omega,by omega⟩
    rw [C.cl_eq (by omega : i < h) (by omega : j < h) (ei.symm.trans ej)]


theorem join_row (mp : Matching P) (cp : Cut P u v) (cq : Cut Q u v) (a : ℕ) :
    (A.join C d bad).row a ↔
      if a < u then P.row a ∧ a ∉ A.lostOp d bad else Q.row a := by
  have s := A.splice C d (· ∉ bad) cp cq
  split
  next au =>
    constructor
    · rintro ⟨x,hx⟩
      by_cases xv : x < v
      · refine ⟨⟨x,s.left hx xv⟩,?_⟩
        intro e
        obtain ⟨r,hr,rfl⟩ := mem_image.mp e
        have t := A.arc (mem_range.mp (mem_filter.mp hr).1)
        exact xv.not_ge ((mp.opening t.1 (s.left hx xv)) ▸ t.2.2)
      obtain ⟨i,ih,ok,rfl,_⟩ := mixed (A := A) (C := C) (d := d) (keep := (· ∉ bad))
        ⟨hx,au,by omega⟩
      refine ⟨⟨_,(A.arc ih).1⟩,?_⟩
      intro e
      obtain ⟨r,hr,eq⟩ := mem_image.mp e
      obtain ⟨rh,er⟩ := mem_filter.mp hr
      have := A.op_eq (mem_range.mp rh) ih eq
      subst r
      exact ok (by simpa using er)
    · rintro ⟨⟨x,hx⟩,ok⟩
      by_cases xv : x < v
      · exact ⟨x,.inl ⟨hx,xv⟩⟩
      obtain ⟨i,ih,rfl,_⟩ := A.covers ⟨hx,au,by omega⟩
      have ne : ¬(i < d ∨ i-d ∈ bad) :=
        fun e ↦ ok (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ih,e⟩,rfl⟩)
      refine ⟨C.cl (i-d),.inr (.inr ⟨i-d,by omega,fun t ↦ ne (.inr t),?_,rfl⟩)⟩
      rw [Nat.sub_add_cancel (by omega)]
  next au =>
    exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,s.right hx (by omega)⟩,
      fun ⟨x,hx⟩ ↦ ⟨x,.inr (.inl ⟨hx,by omega⟩)⟩⟩

theorem join_col (mq : Matching Q) (cp : Cut P u v) (cq : Cut Q u v) (x : ℕ) :
    (A.join C d bad).col x ↔
      if x < v then P.col x else Q.col x ∧ x ∉ C.lostCl d bad := by
  have s := A.splice C d (· ∉ bad) cp cq
  split
  next xv =>
    exact ⟨fun ⟨a,ha⟩ ↦ ⟨a,s.left ha xv⟩,fun ⟨a,ha⟩ ↦ ⟨a,.inl ⟨ha,xv⟩⟩⟩
  next xv =>
    constructor
    · rintro ⟨a,ha⟩
      by_cases ua : u ≤ a
      · refine ⟨⟨a,s.right ha ua⟩,?_⟩
        intro e
        obtain ⟨r,hr,rfl⟩ := mem_image.mp e
        have t := C.arc (mem_range.mp (mem_filter.mp hr).1)
        exact ua.not_gt ((mq.closing t.1 (s.right ha ua)) ▸ t.2.1)
      obtain ⟨i,ih,ok,_,rfl⟩ := mixed (A := A) (C := C) (d := d) (keep := (· ∉ bad))
        ⟨ha,by omega,by omega⟩
      have il : i < h := by omega
      refine ⟨⟨_,(C.arc il).1⟩,?_⟩
      intro e
      obtain ⟨r,hr,eq⟩ := mem_image.mp e
      obtain ⟨rh,er⟩ := mem_filter.mp hr
      have := C.cl_eq (mem_range.mp rh) il eq
      subst r
      exact ok (er.resolve_left ih.not_ge)
    · rintro ⟨⟨a,ha⟩,ok⟩
      by_cases ua : u ≤ a
      · exact ⟨a,.inr (.inl ⟨ha,ua⟩)⟩
      obtain ⟨i,ih,_,rfl⟩ := C.covers ⟨ha,by omega,by omega⟩
      have ne : ¬(h ≤ i+d ∨ i ∈ bad) :=
        fun e ↦ ok (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ih,e⟩,rfl⟩)
      exact ⟨_,.inr (.inr ⟨i,by omega,fun t ↦ ne (.inr t),rfl,rfl⟩)⟩


theorem through_op (cp : Cut P u v) (cq : Cut Q u v) (a : ℕ) :
    (∃ x, Through P u v a x) ↔ a ∈ A.lostOp d bad ∨
      ∃ x, Through (A.join C d bad) u v a x := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨i,ih,rfl,_⟩ := A.covers hx
    by_cases e : i < d ∨ i-d ∈ bad
    · exact .inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ih,e⟩,rfl⟩)
    have t : i-d+d = i := by omega
    exact .inr ⟨_,.inr (.inr ⟨i-d,by omega,fun b ↦ e (.inr b),by rw [t],rfl⟩),
      hx.2.1,(C.arc (by omega : i-d < h)).2.2⟩
  · rintro (e|⟨x,hx⟩)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      exact ⟨_,A.arc (mem_range.mp (mem_filter.mp hi).1)⟩
    exact (A.splice C d _ cp cq).source hx

theorem through_cl (cp : Cut P u v) (cq : Cut Q u v) (x : ℕ) :
    (∃ a, Through Q u v a x) ↔ x ∈ C.lostCl d bad ∨
      ∃ a, Through (A.join C d bad) u v a x := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨i,ih,_,rfl⟩ := C.covers ha
    by_cases e : h ≤ i+d ∨ i ∈ bad
    · exact .inl (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr ih,e⟩,rfl⟩)
    have t : i+d < h := by omega
    exact .inr ⟨_,.inr (.inr ⟨i,t,fun b ↦ e (.inr b),rfl,rfl⟩),(A.arc t).2.1,ha.2.2⟩
  · rintro (e|⟨a,ha⟩)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      exact ⟨_,C.arc (mem_range.mp (mem_filter.mp hi).1)⟩
    exact (A.splice C d _ cp cq).target ha

private theorem ordered_eq {f g : ℕ → ℕ}
    (hf : ∀ i j, i < j → j < h → f i < f j)
    (hg : ∀ i j, i < j → j < h → g i < g j)
    (e : ∀ a, (∃ i < h, f i = a) ↔ (∃ i < h, g i = a)) :
    ∀ i < h, f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨j,hj,ej⟩ := (e _).mp ⟨i,hi,rfl⟩
    obtain ⟨k,hk,ek⟩ := (e _).mpr ⟨i,hi,rfl⟩
    rcases lt_or_ge j i with l|l
    · exact ((hf _ _ l hi).ne ((ih j l hj).trans ej)).elim
    rcases lt_or_ge k i with m|m
    · exact ((hg _ _ m hi).ne ((ih k m hk).symm.trans ek)).elim
    rcases l.eq_or_lt with rfl|lt
    · exact ej.symm
    rcases m.eq_or_lt with rfl|mt
    · exact ek
    have := hg _ _ lt hj
    have := hf _ _ mt hk
    omega

theorem through_eq (op : ∀ a, (∃ x, Through P u v a x) ↔ (∃ x, Through Q u v a x))
    (cl : ∀ x, (∃ a, Through P u v a x) ↔ (∃ a, Through Q u v a x)) :
    ∀ i < h, A.op i = C.op i ∧ A.cl i = C.cl i := by
  have fo := ordered_eq (f := A.op) (g := C.op) (h := h)
    (fun _ _ lt ↦ A.inc lt) (fun _ _ lt ↦ C.inc lt) (by
      intro a
      constructor
      · rintro ⟨i,ih,rfl⟩
        obtain ⟨x,hx⟩ := (op _).mp ⟨_,A.arc ih⟩
        obtain ⟨j,jh,eq,_⟩ := C.covers hx
        exact ⟨j,jh,eq⟩
      · rintro ⟨i,ih,rfl⟩
        obtain ⟨x,hx⟩ := (op _).mpr ⟨_,C.arc ih⟩
        obtain ⟨j,jh,eq,_⟩ := A.covers hx
        exact ⟨j,jh,eq⟩)
  have fc := ordered_eq (f := fun i ↦ A.cl (h-1-i)) (g := fun i ↦ C.cl (h-1-i)) (h := h)
    (fun _ _ l t ↦ A.dec (by omega) (by omega))
    (fun _ _ l t ↦ C.dec (by omega) (by omega)) (by
      intro x
      constructor
      · rintro ⟨i,ih,rfl⟩
        obtain ⟨a,ha⟩ := (cl _).mp ⟨_,A.arc (by omega : h-1-i < h)⟩
        obtain ⟨j,jh,_,eq⟩ := C.covers ha
        exact ⟨h-1-j,by omega,by rw [show h-1-(h-1-j) = j by omega]; exact eq⟩
      · rintro ⟨i,ih,rfl⟩
        obtain ⟨a,ha⟩ := (cl _).mpr ⟨_,C.arc (by omega : h-1-i < h)⟩
        obtain ⟨j,jh,_,eq⟩ := A.covers ha
        exact ⟨h-1-j,by omega,by rw [show h-1-(h-1-j) = j by omega]; exact eq⟩)
  intro i ih
  exact ⟨fo i ih,by simpa only [show h-1-(h-1-i) = i by omega] using fc (h-1-i) (by omega)⟩


/-- Recover the first input from a pair of opposite splices. -/
theorem recover {S T : Cell} (B : Chain S u v h) (D : Chain T u v h)
    {bad' more more' : Finset ℕ}
    (cp : Cut P u v) (cq : Cut Q u v) (cs : Cut S u v) (ct : Cut T u v)
    (op : A.lostOp d bad = B.lostOp d bad') (cl : A.lostCl d more = B.lostCl d more')
    (fwd : A.join C d bad = B.join D d bad') (rev : C.join A d more = D.join B d more') :
    P = S := by
  have through := A.through_eq B (by
    intro a
    rw [A.through_op C d bad cp cq,B.through_op D d bad' cs ct,op,fwd]) (by
    intro x
    rw [C.through_cl A d more cq cp,D.through_cl B d more' ct cs,cl,rev])
  have f := A.splice C d (· ∉ bad) cp cq
  have r := C.splice A d (· ∉ more) cq cp
  have f' := B.splice D d (· ∉ bad') cs ct
  have r' := D.splice B d (· ∉ more') ct cs
  funext a x
  apply propext
  by_cases xv : x < v
  · constructor
    · intro t
      exact f'.left (show B.join D d bad' a x by rw [← fwd]; exact .inl ⟨t,xv⟩) xv
    · intro t
      exact f.left (show A.join C d bad a x by rw [fwd]; exact .inl ⟨t,xv⟩) xv
  by_cases ua : u ≤ a
  · constructor
    · intro t
      exact r'.right (show D.join B d more' a x by rw [← rev]; exact .inr (.inl ⟨t,ua⟩)) ua
    · intro t
      exact r.right (show C.join A d more a x by rw [rev]; exact .inr (.inl ⟨t,ua⟩)) ua
  constructor
  · intro t
    obtain ⟨i,ih,rfl,rfl⟩ := A.covers ⟨t,by omega,by omega⟩
    rw [(through i ih).1,(through i ih).2]
    exact (B.arc ih).1
  · intro t
    obtain ⟨i,ih,rfl,rfl⟩ := B.covers ⟨t,by omega,by omega⟩
    rw [← (through i ih).1,← (through i ih).2]
    exact (A.arc ih).1

end Chain
end Av1324Involution.Cell
