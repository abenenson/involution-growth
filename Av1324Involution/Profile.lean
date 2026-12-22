module

public import Av1324Involution.Join
public import Mathlib.Data.Finset.Sort

/-! # Original indices of through vertices and the one-sided splice tests -/

@[expose] public section
namespace Av1324Involution.Cell

variable {P Q R S T W : Cell} {u v w h g : ℕ}

/-- Through vertices numbered outside in, starting at zero. -/
structure Chain (P : Cell) (u v h : ℕ) where
  op : ℕ → ℕ
  cl : ℕ → ℕ
  arc : ∀ ⦃i⦄, i < h → Through P u v (op i) (cl i)
  inc : ∀ ⦃i j⦄, i < j → j < h → op i < op j
  dec : ∀ ⦃i j⦄, i < j → j < h → cl j < cl i
  covers : ∀ ⦃a x⦄, Through P u v a x → ∃ i < h, op i = a ∧ cl i = x

theorem chain_exists (m : Matching P) (c : Cut P u v) : ∃ h ≤ u, Nonempty (Chain P u v h) := by
  classical
  let s := (Finset.range u).filter fun a ↦ ∃ x, Through P u v a x
  let e := s.orderIsoOfFin rfl
  let f (i : ℕ) := if hi : i < s.card then (e ⟨i,hi⟩).val else 0
  have ex (i : ℕ) : ∃ x, i < s.card → Through P u v (f i) x := by
    by_cases hi : i < s.card
    · obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (e ⟨i,hi⟩).property).2
      exact ⟨x,fun _ ↦ by simpa [f,hi] using hx⟩
    exact ⟨0,fun t ↦ (hi t).elim⟩
  choose b hb using ex
  have inc {i j} (ij : i < j) (jh : j < s.card) : f i < f j := by
    simpa only [f,dite_eq_left jh,dite_eq_left (ij.trans jh)] using
      (show (e ⟨i,ij.trans jh⟩).val < (e ⟨j,jh⟩).val from e.strictMono ij)
  refine ⟨s.card,(Finset.card_filter_le _ _).trans_eq (Finset.card_range _),
    ⟨⟨f,b,fun i ↦ hb i,fun _ _ ↦ inc,?_,?_⟩⟩⟩
  · intro i j ij jh
    have a := hb i (ij.trans jh)
    have d := hb j jh
    have lt := inc ij jh
    refine (c.chain a.1 d.1 lt d.2.1 a.2.2 d.2.2).lt_of_ne ?_
    intro eq
    exact lt.ne (m.closing a.1 (eq ▸ d.1))
  · intro a x ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ha.2.1,x,ha⟩⟩
    have fi : f i = a := by simp [f,i.isLt,hi]
    exact ⟨i,i.isLt,fi,m.opening (hb i i.isLt).1 (fi.symm ▸ ha.1)⟩

open Classical in
/-- Size of the smallest initial segment containing all witnesses. -/
noncomputable def depth (n : ℕ) (p : ℕ → Prop) : ℕ :=
  ((Finset.range n).filter p).sup Nat.succ

theorem lt_depth {i n} {p : ℕ → Prop} :
    i < depth n p ↔ ∃ j < n, p j ∧ i ≤ j := by
  classical
  simp [depth,Finset.lt_sup_iff,and_assoc,Nat.lt_succ_iff]

theorem depth_le (n) (p) : depth n p ≤ n := by
  by_contra! e
  obtain ⟨_,lt,_,ge⟩ := lt_depth.mp e
  omega

namespace Chain
variable (A : Chain P u v h) (B : Chain S w u g)

/-- Through openings with descendants to the right. -/
noncomputable def active := depth h fun r ↦ ∃ l y, P l y ∧ u ≤ l ∧ y < A.cl r

/-- Through closings with a left descendant before the specified position. -/
noncomputable def before (z : ℕ) :=
  depth g fun s ↦ ∃ a i, S a i ∧ i < z ∧ B.op s < a

theorem active_iff {r} :
    r < A.active ↔ ∃ l y, r < h ∧ P l y ∧ u ≤ l ∧ y < A.cl r := by
  rw [active,lt_depth]
  constructor
  · rintro ⟨t,th,⟨l,y,hy,ul,yt⟩,rt⟩
    refine ⟨l,y,rt.trans_lt th,hy,ul,yt.trans_le ?_⟩
    exact rt.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun e ↦ (A.dec e th).le
  · rintro ⟨l,y,rh,hy,ul,yr⟩
    exact ⟨r,rh,⟨l,y,hy,ul,yr⟩,le_rfl⟩

theorem before_iff {s z} :
    s < B.before z ↔ ∃ a i, s < g ∧ S a i ∧ i < z ∧ B.op s < a := by
  rw [before,lt_depth]
  constructor
  · rintro ⟨t,tg,⟨a,i,hi,iz,ta⟩,st⟩
    refine ⟨a,i,st.trans_lt tg,hi,iz,lt_of_le_of_lt ?_ ta⟩
    exact st.eq_or_lt.elim (fun e ↦ e ▸ le_rfl) fun e ↦ (B.inc e tg).le
  · rintro ⟨a,i,sg,hi,iz,sa⟩
    exact ⟨s,sg,⟨a,i,hi,iz,sa⟩,le_rfl⟩

theorem before_mono : Monotone B.before := by
  intro i j ij
  by_contra! e
  obtain ⟨a,k,hg,hk,ki,lt⟩ := B.before_iff.mp e
  exact (lt_irrefl _) (B.before_iff.mpr ⟨a,k,hg,hk,ki.trans_le ij,lt⟩)

end Chain
end Av1324Involution.Cell
