module

public import Av1324Involution.Tight

/-! # Two symmetric inputs for which an entire bin minus one must be lost

Coordinates are zero based. A side specifies the positions of the exceptional
letters and the number of through closings after the second central descent.
-/

@[expose] public section
namespace Av1324Involution.Cell.Sharp

/-- The two orders differ only in the three letters after first contact
and in the location of the closing paired to the last left central opening. -/
structure Side (d : ℕ) where
  i : ℕ
  j : ℕ
  z : ℕ
  gap : ℕ
  layout : (i = 8*d+4 ∧ j = 8*d+6 ∧ z = 8*d+5 ∧ gap = d) ∨
    (i = 8*d+6 ∧ j = 8*d+5 ∧ z = 8*d+4 ∧ gap = 0)

variable {d : ℕ}

/-- Left source. -/
def X (d : ℕ) : Side d := ⟨_,_,_,_,.inl ⟨rfl,rfl,rfl,rfl⟩⟩
/-- Right source. -/
def Y (d : ℕ) : Side d := ⟨_,_,_,_,.inr ⟨rfl,rfl,rfl,rfl⟩⟩

namespace Side
variable (s : Side d)

/-- Central pattern 52431 in traversal coordinates. -/
def A : Cell := fun a x ↦
  (a = s.z ∧ x = 0) ∨ (a = s.j ∧ x = 16*d+10-s.j) ∨
  (a = 8*d+8 ∧ x = s.gap+1) ∨ (a = 16*d+9-s.gap ∧ x = 8*d+2) ∨
  (a = 16*d+10 ∧ x = 16*d+10-s.z)

/-- Opening of through point r. -/
def op (d r : ℕ) := if r < d then 8*d+9+r else 8*d+10+r

/-- Closing of through point r. -/
def cl (r : ℕ) := if r < s.gap then 16*d+9-r else 16*d+8-r

/-- The entire outer cell in exchanged coordinates. -/
def B : Cell := fun a x ↦
  (a = 8*d+8 ∧ x = 8*d+3) ∨ (a = 9*d+9 ∧ x = s.i) ∨
  (a = 16*d+10 ∧ x = 8*d+7) ∨ (8*d+9 ≤ a ∧ a < 8*d+9+s.gap ∧ x+a = 24*d+18) ∨
  (8*d+9+s.gap ≤ a ∧ a < 9*d+9 ∧ x+a = 24*d+17) ∨
  (9*d+10 ≤ a ∧ a < 16*d+10 ∧ x+a = 24*d+18)

theorem op_strict (d : ℕ) : StrictMono (op d) := by
  intro i j h
  unfold op
  split_ifs <;> omega

theorem cl_strict {i j : ℕ} (h : i < j) (hj : j < 8*d) : s.cl j < s.cl i := by
  unfold cl
  split_ifs <;> omega

variable (hd : 0 < d)
include hd

set_option maxHeartbeats 2000000 in
theorem validA : Valid s.A := by
  intro a b c x y z ha hb hc ab bc xy zx
  have := s.layout
  unfold A at *
  omega

set_option maxHeartbeats 2000000 in
theorem validB : Valid s.B := by
  intro a b c x y z ha hb hc ab bc xy zx
  have := s.layout
  unfold B at *
  omega

set_option maxHeartbeats 3000000 in
theorem legal : Legal s.A s.B := by
  rintro i j k l ij jk kl ⟨a,b,ha,hb,ba⟩ ⟨x,y,hx,hy,yx⟩
  have := s.layout
  unfold A B at *
  omega

/-- The original upper half, including the centre. -/
def half := s.A.add s.B.flip

theorem box {a x : ℕ} (e : s.half a x) :
    8*d+3 ≤ a ∧ a < 16*d+11 ∧ x < 16*d+11 := by
  have := s.layout
  unfold half add flip A B at e
  omega

set_option maxHeartbeats 3000000 in
theorem matching : Matching s.half := by
  have := s.layout
  constructor <;> intro a b c p q <;>
    unfold half add flip A B at p q <;> omega

theorem free : Free s.half := by
  apply join_free (s.validA hd) (s.validB hd) (s.legal hd)
  intro a x b y p q
  have := s.layout
  unfold A at p
  unfold B at q
  omega

set_option maxHeartbeats 800000 in
theorem transpose {a x : ℕ} (h : s.A a x) :
    s.A (16*d+10-x) (16*d+10-a) := by
  have := s.layout
  unfold A at *
  omega

theorem throughA {a x : ℕ} :
    Through s.A (8*d+9) (8*d+2) a x ↔ a = s.j ∧ x = 16*d+10-s.j := by
  have := s.layout
  unfold Through A
  omega

theorem cutA : Cut s.A (8*d+9) (8*d+2) := by
  have := s.layout
  constructor
  · intro a x p h
    unfold A at p
    omega
  intro a b x y p q ab bu vx vy
  have := (s.throughA hd).mp ⟨p,by omega,vx⟩
  have := (s.throughA hd).mp ⟨q,bu,vy⟩
  omega

def inner (hd : 0 < d) : Chain s.A (8*d+9) (8*d+2) 1 where
  op _ := s.j
  cl _ := 16*d+10-s.j
  arc _ _ := (s.throughA hd).mpr ⟨rfl,rfl⟩
  inc := fun _ _ h hj ↦ ((Nat.not_lt_zero _) (h.trans_le (Nat.le_of_lt_succ hj))).elim
  dec := fun _ _ h hj ↦ ((Nat.not_lt_zero _) (h.trans_le (Nat.le_of_lt_succ hj))).elim
  covers := by
    intro a x p
    obtain ⟨rfl,rfl⟩ := (s.throughA hd).mp p
    exact ⟨0,by decide,rfl,rfl⟩

set_option maxHeartbeats 1200000 in
theorem throughB {a x : ℕ} :
    Through s.B (16*d+11) (8*d+9) a x ↔
      ∃ r < 8*d, a = op d r ∧ x = s.cl r := by
  have := s.layout
  unfold Through B
  constructor
  · intro h
    by_cases e : a < 9*d+9
    · refine ⟨a-(8*d+9),by omega,?_,?_⟩
      · unfold op
        split <;> omega
      · unfold cl
        split <;> omega
    refine ⟨a-(8*d+10),by omega,?_,?_⟩
    · unfold op
      split <;> omega
    · unfold cl
      split <;> omega
  rintro ⟨r,hr,rfl,rfl⟩
  unfold op cl
  split_ifs <;> omega

def outer (hd : 0 < d) : Chain s.B (16*d+11) (8*d+9) (8*d) where
  op := op d
  cl := s.cl
  arc := fun r h ↦ (s.throughB hd).mpr ⟨r,h,rfl,rfl⟩
  inc := fun _ _ h _ ↦ op_strict d h
  dec := fun _ _ h hj ↦ s.cl_strict h hj
  covers := by
    intro a x p
    obtain ⟨r,hr,rfl,rfl⟩ := (s.throughB hd).mp p
    exact ⟨r,hr,rfl,rfl⟩

theorem cutB : Cut s.B (16*d+11) (8*d+9) := by
  constructor
  · intro a x p _
    exact (s.box hd (.inr p)).2.2
  intro a b x y p q ab bu vx vy
  obtain ⟨i,hi,rfl,rfl⟩ := (s.throughB hd).mp ⟨p,by omega,vx⟩
  obtain ⟨j,hj,rfl,rfl⟩ := (s.throughB hd).mp ⟨q,bu,vy⟩
  exact (s.cl_strict ((op_strict d).lt_iff_lt.mp ab) hj).le

end Side
end Av1324Involution.Cell.Sharp
