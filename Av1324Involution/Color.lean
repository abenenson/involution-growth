module
public import Av1324Involution.Defs

/-! # The two admissible projections

We use Gu's coloring and admissibility conditions. The second projection
reflects the same colored points. No equivariance of the greedy rule is needed.
-/
@[expose] public section
namespace Av1324Involution

variable {n : ℕ} (π : Equiv.Perm (Fin n))

/-- A point must be blue if it dominates a previous blue or
would complete a red 132. True denotes blue. -/
def forced (c : Fin n → Bool) (i : Fin n) : Prop :=
  (∃ b, b < i ∧ c b = true ∧ π b < π i) ∨
  (∃ a b, a < b ∧ b < i ∧ c a = false ∧ c b = false ∧ π a < π i ∧ π i < π b)

/-- Conditions preserved by reflection of the colored diagram. -/
structure Colored (c : Fin n → Bool) : Prop where
  avoids : Avoids1324 π
  ne : ∀ i j, i < j → c i = true → c j = false → π j < π i
  blue : ∀ i j k, i < j → j < k → c i = true → c j = true → c k = true →
    π j < π i → π i < π k → False
  red : ∀ i j k, i < j → j < k → c i = false → c j = false → c k = false →
    π i < π k → π k < π j → False

/-- No alternating red-blue-red-blue subsequence with two ascents. -/
def Admissible (c : Fin n → Bool) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    c i = false → c j = true → c k = false → c l = true →
      π i < π k → π j < π l → False


private theorem greedy_aux (k : ℕ) :
    ∃ c : Fin n → Bool, ∀ i : Fin n, i.val < k → (c i = true ↔ forced π c i) := by
  classical
  induction k with
  | zero => exact ⟨fun _ ↦ false, by simp⟩
  | succ k ih =>
    obtain ⟨c,h⟩ := ih
    let d := fun i : Fin n ↦ if i.val = k then decide (forced π c i) else c i
    refine ⟨d, fun i hi ↦ ?_⟩
    have he : forced π d i ↔ forced π c i := by
      have eq (j : Fin n) (hj : j < i) : d j = c j := ite_eq_right (by omega)
      unfold forced
      constructor <;> rintro (⟨b,hb,hc',hp⟩ | ⟨a,b,hab,hb,ha',hb',h1,h2⟩)
      · exact .inl ⟨b,hb,(eq b hb).symm.trans hc',hp⟩
      · exact .inr ⟨a,b,hab,hb,(eq a (hab.trans hb)).symm.trans ha',
          (eq b hb).symm.trans hb',h1,h2⟩
      · exact .inl ⟨b,hb,(eq b hb).trans hc',hp⟩
      · exact .inr ⟨a,b,hab,hb,(eq a (hab.trans hb)).trans ha',(eq b hb).trans hb',h1,h2⟩
    rw [he]
    dsimp only [d]
    split
    · simp
    · exact h i (by omega)

variable {π} {c : Fin n → Bool}

/-- Greedy coloring excludes a blue 213, including the case where the
first small blue is the middle point of the proposed triple. -/
theorem coloring (h : Avoids1324 π) : ∃ c, Colored π c := by
  obtain ⟨c,hc⟩ := greedy_aux π n
  have g (i : Fin n) := hc i i.isLt
  have ne (i j) (ij : i < j) (bi : c i = true) (rj : c j = false) : π j < π i := by
    by_contra! hij
    have lt := hij.lt_of_ne (π.injective.ne ij.ne)
    have := (g j).mpr (.inl ⟨i,ij,bi,lt⟩)
    simp [rj] at this
  refine ⟨c,h,ne,?_,?_⟩
  · intro b u d bu ud bb ub _ lt gt
    let s := Finset.univ.filter fun i ↦ c i = true ∧ π i ≤ π u
    have hu : u ∈ s := by simp [s,ub]
    let e := s.min' ⟨u,hu⟩
    have eu : e ≤ u := s.min'_le _ hu
    obtain ⟨be,pe⟩ := (Finset.mem_filter.mp (s.min'_mem ⟨u,hu⟩)).2
    have after (x) (hx : π x < π u) : b < x := by
      rcases lt_trichotomy x b with xb | rfl | xb
      · exact (h x b u d xb bu ud hx lt gt).elim
      · exact (lt_asymm hx lt).elim
      · exact xb
    rcases (g e).mp be with ⟨a,ae,ab,al⟩ | ⟨f,j,fj,je,_,jr,fl,lj⟩
    · have ha : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ab,al.le.trans pe⟩
      exact ae.not_ge (s.min'_le a ha)
    · have bj := (after f (fl.trans_le pe)).trans fj
      exact h f j e d fj je (eu.trans_lt ud) fl lj ((ne b j bj bb jr).trans gt)
  · intro i j k ij jk ri rj rk ik kj
    have := (g k).mpr (.inr ⟨i,j,ij,jk,ri,rj,ik,kj⟩)
    simp [rk] at this

/-- A forbidden shuffle would be a 1324 by northeast exclusion. -/
theorem Colored.admissible (h : Colored π c) : Admissible π c :=
  fun i j k l ij jk kl _ bj rk _ ik jl ↦ h.avoids i j k l ij jk kl ik (h.ne j k jk bj rk) jl

/-- Reflect the colored diagram through the main diagonal. -/
theorem Colored.reflect (h : Colored π c) : Colored π.symm (c ∘ π.symm) := by
  constructor
  · intro i j k l ij jk kl ik kj jl
    exact h.avoids _ _ _ _ ik kj jl (by simpa) (by simpa) (by simpa)
  · intro i j ij bi rj
    by_contra! e
    have lt := e.lt_of_ne (π.symm.injective.ne ij.ne)
    exact ij.not_ge (by simpa using (h.ne _ _ lt bi rj).le)
  · intro i j k ij jk bi bj bk ji ik
    exact h.blue _ _ _ ji ik bj bi bk (by simpa) (by simpa)
  · intro i j k ij jk ri rj rk ik kj
    exact h.red _ _ _ ik kj ri rk rj (by simpa) (by simpa)

end Av1324Involution
