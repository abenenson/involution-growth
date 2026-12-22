module

public import Av1324Involution.Profile

/-! # Splicing by a shift and deletion of whole pairs

In each cell a right index r is matched to left index r+d.
The predicate keep is on original right indices, so another join can
delete arbitrary pairs without changing any other match.
-/

@[expose] public section
namespace Av1324Involution.Cell

variable {P Q R S T W : Cell} {u v w h g : ℕ}

namespace Chain
variable (A : Chain P u v h) (C : Chain Q u v h)

/-- Keep complete halves intact and reconnect selected through endpoints. -/
def mix (d : ℕ) (keep : ℕ → Prop) : Cell := fun a x ↦
  (P a x ∧ x < v) ∨ (Q a x ∧ u ≤ a) ∨
    ∃ r, r + d < h ∧ keep r ∧ a = A.op (r+d) ∧ x = C.cl r

variable {A C} {d : ℕ} {keep : ℕ → Prop}

theorem mixed {a x} (e : Through (A.mix C d keep) u v a x) :
    ∃ r, r + d < h ∧ keep r ∧ a = A.op (r+d) ∧ x = C.cl r := by
  rcases e with ⟨(⟨_,lt⟩|⟨_,le⟩|e),au,vx⟩
  · exact (lt.not_ge vx).elim
  · exact (au.not_ge le).elim
  · exact e

theorem splice (A : Chain P u v h) (C : Chain Q u v h) (d) (keep)
    (cp : Cut P u v) (cq : Cut Q u v) : Splice P Q (A.mix C d keep) u v := by
  have left {a x} (e : A.mix C d keep a x) (xv : x < v) : P a x := by
    rcases e with ⟨e,_⟩ | ⟨e,ua⟩ | ⟨i,ih,_,_,rfl⟩
    · exact e
    · exact ((cq.early e xv).not_ge ua).elim
    · exact (xv.not_ge (C.arc (by omega : i < h)).2.2).elim
  have right {a x} (e : A.mix C d keep a x) (ua : u ≤ a) : Q a x := by
    rcases e with ⟨e,xv⟩ | ⟨e,_⟩ | ⟨i,ih,_,rfl,_⟩
    · exact ((cp.early e xv).not_ge ua).elim
    · exact e
    · exact ((A.arc ih).2.1.not_ge ua).elim
  refine ⟨fun _ _ ↦ left,fun _ _ ↦ right,
    ⟨fun _ _ e x ↦ cp.early (left e x) x,?_⟩,?_,?_⟩
  · intro a b x y ha hb ab bu vx vy
    obtain ⟨i,ih,_,rfl,rfl⟩ := mixed (show Through (A.mix C d keep) u v a x from
      ⟨ha,ab.trans bu,vx⟩)
    obtain ⟨j,jh,_,rfl,rfl⟩ := mixed (show Through (A.mix C d keep) u v b y from
      ⟨hb,bu,vy⟩)
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (C.dec lt (by omega)).le
    · exact (lt_irrefl _ ab).elim
    · exact (ab.asymm (A.inc (Nat.add_lt_add_right gt d) ih)).elim
  · intro a x e
    obtain ⟨i,ih,_,rfl,_⟩ := mixed e
    exact ⟨_, A.arc ih⟩
  · intro a x e
    obtain ⟨i,ih,_,_,rfl⟩ := mixed e
    exact ⟨_, C.arc (by omega : i < h)⟩

variable (A C) (B : Chain S w u g) (D : Chain T w u g)

/-- Profile at the through opening of the inner cell. -/
noncomputable def profile (i : ℕ) := B.before (A.op i)

/-- Sufficient one-sided inequalities. The second compares just the
left-witness counts of the two inputs. -/
def Safe (d e i : ℕ) : Prop :=
  (i < C.active → i + d < A.active) ∧ A.profile B (i+d) ≤ C.profile D i + e

theorem compatible {e : ℕ} {more : ℕ → Prop}
    (legal : Legal Q T) (same : B.before u = D.before u)
    (safe : ∀ i, i+d < h → keep i → Safe A C B D d e i) :
    Compatible P Q (A.mix C d keep) S T (B.mix D e more) u v w := by
  constructor
  · intro j x l y hj hy ul yx
    obtain ⟨i,ih,ok,rfl,rfl⟩ := mixed hj
    have hi := (safe i ih ok).1 (C.active_iff.mpr ⟨l,y,by omega,hy,ul,yx⟩)
    obtain ⟨b,z,_,hz,ub,zb⟩ := A.active_iff.mp hi
    exact ⟨b,ub,_,_,(A.arc ih).1,hz,zb⟩
  · intro b k a i hk ha iu ba
    obtain ⟨s,sg,_,rfl,rfl⟩ := mixed hk
    have hs := B.before_iff.mpr ⟨a,i,sg,ha,iu,ba⟩
    rw [same] at hs
    obtain ⟨c,j,jg,hc,ju,lt⟩ := D.before_iff.mp (by omega : s < D.before u)
    exact ⟨j,ju,c,_,hc,(D.arc jg).1,lt⟩
  · intro j x b k a i l y hj hk ha hy ij ba kl yx
    obtain ⟨r,rh,ok,rfl,rfl⟩ := mixed hj
    obtain ⟨s,sg,_,rfl,rfl⟩ := mixed hk
    have left : s+e < A.profile B (r+d) := B.before_iff.mpr ⟨a,i,sg,ha,ij,ba⟩
    have bound := (safe r rh ok).2
    have hs : s < C.profile D r := by omega
    obtain ⟨c,z,sh,hc,zr,sc⟩ := D.before_iff.mp hs
    have hr := C.arc (by omega : r < h)
    have hd := D.arc sh
    exact legal zr (hr.2.1.trans_le hd.2.2) kl ⟨_,_,hc,hd.1,sc⟩ ⟨_,_,hr.1,hy,yx⟩

end Chain
end Av1324Involution.Cell
