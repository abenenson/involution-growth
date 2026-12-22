module

public import Av1324Involution.HalfTurn
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # Classical patterns and reflection of both orders

Two increasing maps select the positions and the sorted values of an occurrence.
The Boolean flag in `count` selects all permutations or just involutions.
-/

@[expose] public section
namespace Av1324Involution.Pattern
open Filter Topology

variable {k n : ℕ}

/-- A pattern is given by its zero-based ranks. -/
def Avoids (p : Fin k → Fin k) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ f g : Fin k → Fin n, StrictMono f → StrictMono g → (∀ i, σ (f i) = g (p i)) → False

/-- A true flag imposes the extra symmetry. -/
noncomputable def count (p : Fin k → Fin k) (b : Bool) (n : ℕ) :=
  Nat.card {σ : Equiv.Perm (Fin n) // Avoids p σ ∧ (b = true → σ * σ = 1)}

/-- Simultaneous reversal of the domain and range. -/
def turn (p : Fin k → Fin k) (i : Fin k) := (p i.rev).rev

theorem turn_count (p : Fin k → Fin k) (b : Bool) : count (turn p) b = count p b := by
  funext n
  have lift (q : Fin k → Fin k) (σ : Equiv.Perm (Fin n))
      (h : Avoids q σ ∧ (b = true → σ * σ = 1)) :
      Avoids (turn q) (rc σ) ∧ (b = true → rc σ * rc σ = 1) := by
    constructor
    · intro f g hf hg he
      apply h.1 (fun i ↦ (f i.rev).rev) (fun i ↦ (g i.rev).rev)
        (fun _ _ ij ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr ij)))
        (fun _ _ ij ↦ Fin.rev_lt_rev.mpr (hg (Fin.rev_lt_rev.mpr ij)))
      intro i
      simpa [turn,rc] using congrArg Fin.rev (he i.rev)
    · intro hb
      ext i : 1
      have e : σ (σ i.rev) = i.rev := DFunLike.congr_fun (h.2 hb) i.rev
      change rc σ (rc σ i) = i
      simp [rc,e]
  have inv : turn (turn p) = p := by funext i; simp [turn]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨rc x.val,by simpa only [inv] using lift (turn p) x.val x.property⟩
      invFun := fun x ↦ ⟨rc x.val,lift p x.val x.property⟩
      left_inv := fun x ↦ Subtype.ext (rc_rc x.val)
      right_inv := fun x ↦ Subtype.ext (rc_rc x.val) }

/-- Increasing maps from four positions. -/
private theorem mono4 {a b c d : Fin n} (h : a < b) (i : b < c) (j : c < d) :
    StrictMono ![a,b,c,d] := by
  rw [Fin.strictMono_iff_lt_succ]
  intro r
  fin_cases r
  · exact h
  · exact i
  · exact j

/-- The general occurrence convention specializes to the four witnesses of the library. -/
theorem bridge (σ : Equiv.Perm (Fin n)) :
    Avoids ![0,2,1,3] σ ↔ Avoids1324 σ := by
  constructor
  · intro h i j k l ij jk kl ik kj jl
    apply h _ _ (mono4 ij jk kl) (mono4 ik kj jl)
    intro r
    fin_cases r <;> rfl
  intro h f g hf hg he
  apply h (f 0) (f 1) (f 2) (f 3) (hf (by decide)) (hf (by decide)) (hf (by decide))
  · rw [he,he]; exact hg (show (0 : Fin 4) < 1 by decide)
  · rw [he,he]; exact hg (show (1 : Fin 4) < 2 by decide)
  · rw [he,he]; exact hg (show (2 : Fin 4) < 3 by decide)

attribute [local instance] fintypePerm

theorem count_1324 (b : Bool) :
    count ![0,2,1,3] b = if b then avInvCount else avCount := by
  funext n
  cases b <;> simp [count,bridge,avCount,avInvCount,Av,AvInv,Nat.card_eq_fintype_card]

theorem count_one (b : Bool) (hn : 0 < n) : count (id : Fin 1 → Fin 1) b n = 0 := by
  have empty (σ : Equiv.Perm (Fin n)) : ¬Avoids (id : Fin 1 → Fin 1) σ := by
    intro h
    let i : Fin n := ⟨0,hn⟩
    exact h (fun _ ↦ i) (fun _ ↦ σ i) (fun a b e ↦ by omega)
      (fun a b e ↦ by omega) (fun _ ↦ rfl)
  simp [count,empty]

theorem count_two (b : Bool) (n : ℕ) : count (id : Fin 2 → Fin 2) b n = 1 := by
  have eq (σ : Equiv.Perm (Fin n)) : Avoids (id : Fin 2 → Fin 2) σ ↔ σ = Fin.revPerm := by
    constructor
    · intro h
      have anti : StrictAnti σ := by
        intro i j ij
        by_contra! le
        have lt := le.lt_of_ne (σ.injective.ne ij.ne)
        have mono {a b : Fin n} (ab : a < b) : StrictMono ![a,b] := by
          rw [Fin.strictMono_iff_lt_succ]
          intro r
          fin_cases r
          exact ab
        apply h _ _ (mono ij) (mono lt)
        intro r
        fin_cases r <;> rfl
      have mono : StrictMono (fun i ↦ (σ i).rev) :=
        fun _ _ ij ↦ Fin.rev_lt_rev.mpr (anti ij)
      ext i : 1
      have e : (σ i).rev = i := congrFun mono.eq_id i
      exact (Fin.rev_rev _).symm.trans (congrArg Fin.rev e)
    rintro rfl f g hf hg he
    have lt : Fin.rev (f 1) < Fin.rev (f 0) := Fin.rev_lt_rev.mpr (hf (by decide))
    have h0 : (f 0).rev = g 0 := he 0
    have h1 : (f 1).rev = g 1 := he 1
    exact (hg (show (0 : Fin 2) < 1 by decide)).not_ge (by rw [← h0,← h1]; exact lt.le)
  have inv : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i : 1
    exact Fin.rev_rev i
  simp only [count,eq]
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ ?_⟩,⟨⟨_,rfl,fun _ ↦ inv⟩⟩⟩
  exact Subtype.ext (a.property.1.trans b.property.1.symm)

end Av1324Involution.Pattern
