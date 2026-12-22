module

public import Av1324Involution.Square
public import Av1324Involution.Pair

/-! # The central cell and its two arms -/

@[expose] public section
namespace Av1324Involution.Cell

variable {n m u h b : ℕ}

/-- The upper half of a symmetric input, in the traversal coordinates. -/
structure Center (p : AvInv n) (A : Arm n u (n-u) h m b (n-m)) : Prop where
  left : ∀ ⦃a x⦄, A.head a x → m ≤ a
  sym : ∀ ⦃a x⦄, A.head a x → A.head (n-1-x) (n-1-a)
  fixed : ∀ ⦃a x⦄, Through A.head u (n-u) a x → x+a+1 = n
  rows : ∀ a, (A.head.add A.tail).row a ↔ m ≤ a ∧ a < n
  cols : ∀ x, A.tail.col x ↔ n-m ≤ x ∧ x < n
  read : ∀ i : Fin n, m ≤ i.val → A.head.add A.tail i.val (n-1-(p.val i).val)
  small : ∀ i : Fin n, i.val < m → m ≤ (p.val i).val

/-- Graph in increasing position and decreasing value coordinates. -/
def graph (p : AvInv n) : Cell :=
  fun a x ↦ ∃ i : Fin n, i.val = a ∧ n-1-(p.val i).val = x


theorem graph_plot (p : AvInv n) : Plot n (graph p) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,e,rfl⟩
    rw [Fin.ext e]
  · rintro _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,e⟩
    rw [show i = j from p.val.injective (by omega)]
  · rintro _ _ _ _ _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ ⟨k,rfl,rfl⟩ ⟨l,rfl,rfl⟩
      ij jk kl lj jk' ki
    exact p.property.1 i j k l ij jk kl (by omega) (by omega) (by omega)
  · rintro _ _ ⟨i,rfl,rfl⟩
    omega

theorem center_exists (hn : 0 < n) (p : AvInv n) :
    ∃ m ≤ n, ∃ u ≤ n, ∃ h ≤ n, ∃ b ≤ n,
      ∃ A : Arm n u (n-u) h m b (n-m), Center p A := by
  classical
  let m := Square.contact p hn
  have fst := Square.contact_first p hn
  change Square.First p m at fst
  obtain ⟨u,un,gap⟩ := fst.gap
  let P : Cell := fun a x ↦ ∃ i, Square.Core p m i ∧ i.val = a ∧ n-1-(p.val i).val = x
  let T : Cell := fun a x ↦ graph p a x ∧ m.val ≤ a ∧ n-m.val ≤ x
  have sub : ∀ a x, P.add T a x → graph p a x := by
    rintro _ _ (⟨i,_,rfl,rfl⟩|t)
    · exact ⟨i,rfl,rfl⟩
    exact t.1
  have read (i : Fin n) (e : m.val ≤ i.val) :
      P.add T i.val (n-1-(p.val i).val) := by
    by_cases t : m ≤ p.val i
    · exact .inl ⟨i,⟨e,t⟩,rfl,rfl⟩
    · exact .inr ⟨⟨i,rfl,rfl⟩,e,by omega⟩
  have other {i} (hi : Square.Core p m i) :
      (p.val i).val < u ↔ p.val i ≤ i := by
    simpa using gap _ (Square.core_swap hi)
  have fixed : ∀ ⦃a x⦄, Through P u (n-u) a x → x+a+1 = n := by
    rintro _ _ ⟨⟨i,hi,rfl,rfl⟩,iu,xu⟩
    have := (gap i hi).mp iu
    have := (other hi).mp (by omega)
    omega
  have cut : Cut P u (n-u) := by
    constructor
    · rintro _ _ ⟨i,hi,rfl,rfl⟩ xu
      exact (gap i hi).mpr (le_of_not_ge fun e ↦ by have := (other hi).mpr e; omega)
    · intro a b x y ha hb ab bu vx vy
      have := fixed ⟨ha,by omega,vx⟩
      have := fixed ⟨hb,bu,vy⟩
      omega
  obtain ⟨h,hu,⟨ch⟩⟩ := chain_exists
    ((graph_plot p).matchg.sub fun a x t ↦ sub a x (.inl t)) cut
  let s := (Finset.range n).filter P.row
  have mem {a x} (e : P a x) : a ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((graph_plot p).box (sub _ _ (.inl e))).1,x,e⟩
  have first : ∀ ⦃a x⦄, P a x → m.val ≤ a := by
    rintro _ _ ⟨i,hi,rfl,_⟩
    exact hi.1
  have last : ∃ b ≤ n, m.val ≤ b ∧ (∀ a x, P a x → a < b) ∧
      (b = m.val ∨ ∃ a x, P a x ∧ b = a+1) := by
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
      exact ⟨_,((graph_plot p).box (sub _ _ (.inl hx))).1,(first hx).trans (Nat.le_succ _),
        fun _ _ t ↦ Nat.lt_succ_of_le (s.le_max' _ (mem t)),.inr ⟨_,_,hx,rfl⟩⟩
    exact ⟨_,m.isLt.le,le_rfl,fun _ _ t ↦ (hs ⟨_,mem t⟩).elim,.inl rfl⟩
  obtain ⟨b,bn,mb,hb,hl⟩ := last
  have gp := graph_plot p
  have pl : Plot n (P.add T) :=
    ⟨gp.matchg.sub sub,gp.free.sub sub,fun _ _ e ↦ gp.box (sub _ _ e)⟩
  have val : Valid P := by
    rintro _ _ _ _ _ _ ⟨i,hi,rfl,rfl⟩ ⟨j,hj,rfl,rfl⟩ ⟨k,_,rfl,rfl⟩ ij jk xy zx
    exact fst.no213 hi hj ij jk (by omega) (by omega)
  have high : ∀ ⦃a x⦄, P a x → a < b ∧ x < n-m.val := by
    intro a x t
    refine ⟨hb a x t,?_⟩
    obtain ⟨i,⟨_,hy⟩,_,rfl⟩ := t
    omega
  let A : Arm n u (n-u) h m.val b (n-m.val) :=
    ⟨P,T,pl,val,cut,ch,fun _ _ e ↦ e.2,high,hl,bn,mb,Nat.sub_le _ _⟩
  refine ⟨_,m.isLt.le,_,un,_,hu.trans un,_,bn,A,first,?_,fixed,?_,?_,read,?_⟩
  · rintro _ _ ⟨i,hi,rfl,rfl⟩
    exact ⟨_,Square.core_swap hi,by omega,by rw [Square.twice]⟩
  · intro a
    constructor
    · rintro ⟨x,t⟩
      exact ⟨t.elim (fun e ↦ first e) (fun e ↦ e.2.1),(pl.box t).1⟩
    exact fun ⟨e,lt⟩ ↦ ⟨_,read ⟨a,lt⟩ e⟩
  · intro x
    constructor
    · rintro ⟨a,t⟩
      exact ⟨t.2.2,(gp.box t.1).2⟩
    rintro ⟨lo,xn⟩
    let i : Fin n := ⟨n-1-x,by omega⟩
    have lt : i < m := by change n-1-x < m.val; omega
    exact ⟨_,⟨p.val i,rfl,by rw [Square.twice]; change n-1-(n-1-x) = x; omega⟩,
      (fst.empty i).resolve_left lt.not_ge,lo⟩
  · exact fun i t ↦ (fst.empty i).resolve_left (not_le_of_gt t)

end Av1324Involution.Cell
