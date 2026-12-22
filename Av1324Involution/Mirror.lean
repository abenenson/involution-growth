module

public import Av1324Involution.Center

/-! # Reading both orientations of one central cell -/

@[expose] public section
namespace Av1324Involution.Cell

variable {n u m h b : ℕ} {P Q : Cell}

def mirror (n : ℕ) (P : Cell) : Cell := fun a x ↦ a < n ∧ x < n ∧ P (n-1-x) (n-1-a)


theorem Plot.mirror (h : Plot n P) : Plot n (P.mirror n) := by
  refine ⟨⟨?_,?_⟩,?_,fun _ _ t ↦ ⟨t.1,t.2.1⟩⟩
  · rintro _ _ _ ⟨_,a,p⟩ ⟨_,b,q⟩
    have := h.matchg.closing p q
    omega
  · rintro _ _ _ ⟨a,_,p⟩ ⟨b,_,q⟩
    have := h.matchg.opening p q
    omega
  · rintro _ _ _ _ _ _ _ _ ⟨a,x,p⟩ ⟨b,y,q⟩ ⟨c,z,r⟩ ⟨d,t,s⟩ ab bc cd ty yz zx
    exact h.free p r q s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem mirror_twice (h : Plot n P) : (P.mirror n).mirror n = P := by
  funext a x
  apply propext
  constructor
  · rintro ⟨an,xn,_,_,p⟩
    rwa [show n-1-(n-1-a) = a by omega,show n-1-(n-1-x) = x by omega] at p
  · intro p
    obtain ⟨an,xn⟩ := h.box p
    refine ⟨an,xn,by omega,by omega,?_⟩
    rwa [show n-1-(n-1-a) = a by omega,show n-1-(n-1-x) = x by omega]

theorem Center.unique {p q : AvInv n} {A : Arm n u (n-u) h m b (n-m)}
    (s : Center p A) (t : Center q A) : p = q := by
  have same (i : Fin n) (mi : m ≤ i.val) : p.val i = q.val i := by
    have := A.plot.matchg.opening (s.read i mi) (t.read i mi)
    omega
  apply Subtype.ext
  ext i : 1
  by_cases mi : m ≤ i.val
  · exact same i mi
  apply q.val.injective
  rw [← same _ (s.small i (by omega)), Square.twice,Square.twice]

namespace Paired

variable {ι : Type} {A : ι → Arm n u (n-u) h m b (n-m)} {p : ι → AvInv n}
    (Z : Paired A 0) (C : ∀ i, Center (p i) (A i))

include C in
theorem left {i j a x} (t : front A 0 Z.bad i j a x) : m ≤ a := by
  obtain ⟨_,e⟩ := (Z.headRow a).src i j ⟨x,t⟩
  exact (C _).left e

include C in
theorem transpose {i j a x} (t : front A 0 Z.bad i j a x) :
    front A 0 Z.bad j i (n-1-x) (n-1-a) := by
  rcases t with ⟨p,xv⟩|⟨p,ua⟩|⟨r,rh,ok,rfl,rfl⟩
  · exact .inr (.inl ⟨(C i).sym p,by omega⟩)
  · have := ((A j).plot.box (.inl p)).1
    exact .inl ⟨(C j).sym p,by omega⟩
  · rw [Nat.add_zero] at rh
    have fi := (C i).fixed ((A i).chain.arc rh)
    have fj := (C j).fixed ((A j).chain.arc rh)
    exact .inr (.inr ⟨r,rh,ok,by simp only [Nat.add_zero]; omega,
      by simp only [Nat.add_zero]; omega⟩)

/-- Add the transposed second arm to the first. The central points are used once. -/
def whole (i j : ι) := (Z.full i j).add ((Z.out j i).mirror n)

include C in
theorem whole_swap (i j a x) :
    Z.whole i j a x ↔ mirror n (Z.whole j i) a x := by
  have aux (i j a x) (e : Z.whole i j a x) : mirror n (Z.whole j i) a x := by
    rcases e with (t|t)|t
    · have an := (Z.plot i j).box (.inl t)
      exact ⟨an.1,an.2,.inl (.inl (Z.transpose C t))⟩
    · obtain ⟨an,xn⟩ := (Z.plot i j).box (.inr t)
      refine ⟨an,xn,.inr ⟨by omega,by omega,?_⟩⟩
      rwa [show n-1-(n-1-a) = a by omega,show n-1-(n-1-x) = x by omega]
    · exact ⟨t.1,t.2.1,.inl (.inr t.2.2)⟩
  refine ⟨aux i j a x,?_⟩
  rintro ⟨an,xn,t⟩
  have q := (aux _ _ _ _ t).2.2
  rwa [show n-1-(n-1-a) = a by omega,show n-1-(n-1-x) = x by omega] at q

theorem nw {i j a x} (t : (Z.out j i).mirror n a x) : a < m ∧ x < n-m := by
  obtain ⟨an,xn,p⟩ := t
  have := Z.low _ _ _ _ p
  omega

include C in
theorem whole_plot (i j) : Plot n (Z.whole i j) := by
  have lo {a x} (t : Z.full i j a x) : m ≤ a :=
    t.elim (fun t ↦ Z.left C t) fun t ↦ (Z.low _ _ _ _ t).1
  have pl := Z.plot i j
  have q : Plot n (Z.out j i) := ⟨(Z.plot j i).matchg.sub fun _ _ t ↦ .inr t,
    (Z.plot j i).free.sub fun _ _ t ↦ .inr t,fun _ _ t ↦ (Z.plot j i).box (.inr t)⟩
  have disj {a x y} (t : Z.full i j a x) (s : (Z.out j i).mirror n a y) : False :=
    (Z.nw s).1.not_ge (lo t)
  have other : Free ((Z.out j i).mirror n |>.add (front A 0 Z.bad i j)) := by
    apply (Z.plot j i).mirror.free.sub
    rintro a x (t|t)
    · exact ⟨t.1,t.2.1,.inr t.2.2⟩
    obtain ⟨an,xn⟩ := pl.box (.inl t)
    exact ⟨an,xn,.inl (Z.transpose C t)⟩
  have g := glue (P := ((Z.out j i).mirror n).flip) (Q := (front A 0 Z.bad i j).flip)
    (R := (Z.out i j).flip) other.flip pl.free.flip
    (fun _ _ _ _ t s ↦ (Z.nw t).1.trans_le (Z.left C s))
    (fun _ _ _ _ t s ↦ ⟨(Z.nw t).2.trans_le (Z.low _ _ _ _ s).2,
      (Z.nw t).1.trans_le (Z.low _ _ _ _ s).1⟩)
  refine ⟨⟨?_,?_⟩,g.flip.sub ?_,?_⟩
  · rintro _ _ _ (t|t) (s|s)
    · exact pl.matchg.opening t s
    · exact (disj t s).elim
    · exact (disj s t).elim
    exact q.mirror.matchg.opening t s
  · have bycol {a z x} (t : Z.full i j a x) (s : (Z.out j i).mirror n z x) : a = z := by
      rcases t with t|t
      · have := (Z.plot j i).matchg.opening (.inl (Z.transpose C t)) (.inr s.2.2)
        have := pl.box (.inl t)
        have := s.1
        omega
      exact ((Z.nw s).2.not_ge (Z.low _ _ _ _ t).2).elim
    rintro _ _ _ (t|t) (s|s)
    · exact pl.matchg.closing t s
    · exact bycol t s
    · exact (bycol s t).symm
    exact q.mirror.matchg.closing t s
  · exact fun _ _ t ↦ Or.symm t
  · exact fun _ _ t ↦ t.elim (fun e ↦ pl.box e) (fun e ↦ q.mirror.box e)


include C in
theorem full_part (i j a x) :
    Z.full i j a x ↔ Z.whole i j a x ∧ m ≤ a := by
  constructor
  · intro e
    exact ⟨.inl e,e.elim (fun t ↦ Z.left C t) fun t ↦ (Z.low _ _ _ _ t).1⟩
  · rintro ⟨t,ma⟩
    exact t.resolve_right fun q ↦ (Z.nw q).1.not_ge ma

include C in
theorem rows_eq (i j k r a) :
    (Z.whole i j).row a ↔ (Z.whole k r).row a := by
  by_cases ma : m ≤ a
  · have aux (i j) : (Z.whole i j).row a ↔ (Z.full i j).row a :=
      exists_congr fun x ↦ by rw [Z.full_part C, and_iff_left ma]
    rw [aux,aux]
    exact (Z.fullRow a).const (fun y z ↦ ((C y).rows a).trans ((C z).rows a).symm) i j k r
  have aux (i j) : (Z.whole i j).row a ↔ a < n ∧ (Z.out j i).col (n-1-a) := by
    constructor
    · rintro ⟨x,t|s⟩
      · exact (ma ((Z.full_part C i j a x).mp t).2).elim
      exact ⟨s.1,_,s.2.2⟩
    rintro ⟨an,x,t⟩
    have xn := ((Z.plot j i).box (.inr t)).1
    exact ⟨n-1-x,.inr ⟨an,by omega,by rwa [show n-1-(n-1-x) = x by omega]⟩⟩
  rw [aux,aux]
  exact and_congr_right fun _ ↦ (Z.col _).const
    (fun y z ↦ ((C y).cols _).trans ((C z).cols _).symm) j i r k

include C in
theorem cols_eq (i j k r x) :
    (Z.whole i j).col x ↔ (Z.whole k r).col x := by
  have aux (i j) : (Z.whole i j).col x ↔ x < n ∧ (Z.whole j i).row (n-1-x) := by
    constructor
    · rintro ⟨a,t⟩
      obtain ⟨_,xn,s⟩ := (Z.whole_swap C i j a x).mp t
      exact ⟨xn,_,s⟩
    rintro ⟨xn,a,t⟩
    have an := ((Z.whole_plot C j i).box t).2
    exact ⟨n-1-a,(Z.whole_swap C _ _ _ _).mpr
      ⟨by omega,xn,by rwa [show n-1-(n-1-a) = a by omega]⟩⟩
  rw [aux,aux]
  exact and_congr_right fun _ ↦ Z.rows_eq C _ _ _ _ _

include C in
theorem recover_whole {i j k r} (eq : Z.whole i j = Z.whole k r) : p i = p k := by
  have read {i j k r} (eq : Z.whole i j = Z.whole k r) : Z.full i j = Z.full k r := by
    funext a x
    exact propext (by rw [Z.full_part C,Z.full_part C,eq])
  have rev : Z.whole j i = Z.whole r k := by
    funext a x
    exact propext (by rw [Z.whole_swap C,Z.whole_swap C,eq])
  obtain ⟨front',out'⟩ := Z.decode (read eq) (read rev)
  have same (a : Fin n) (ma : m ≤ a.val) : (p i).val a = (p k).val a := by
    have t := (C i).read a ma
    rw [front',out'] at t
    have := (A k).plot.matchg.opening t ((C k).read a ma)
    omega
  apply Subtype.ext
  ext a : 1
  by_cases ma : m ≤ a.val
  · exact same a ma
  apply (p k).val.injective
  rw [← same _ ((C i).small a (by omega)),Square.twice,Square.twice]

attribute [local instance] fintypePerm

include Z C in
theorem pair_le [Fintype ι] [Nonempty ι] (inj : Function.Injective p) :
    Fintype.card ι ^ 2 ≤ avCount n := by
  obtain ⟨s,sn,_,_,f,hf⟩ := compress (fun z : ι × ι ↦ Z.whole z.1 z.2)
    (fun z ↦ Z.whole_plot C _ _) (fun i j ↦ Z.rows_eq C _ _ _ _)
    (fun i j ↦ Z.cols_eq C _ _ _ _)
  have no : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨k,r⟩ e
    have eq : Z.whole i j = Z.whole k r := hf _ _ e
    refine Prod.ext (inj (Z.recover_whole C eq)) (inj (Z.recover_whole C (j := i) (r := k) ?_))
    funext a x
    exact propext (by rw [Z.whole_swap C,Z.whole_swap C,eq])
  have bound := Fintype.card_le_of_injective _ no
  rw [Fintype.card_prod] at bound
  rw [sq]
  apply bound.trans
  have aux := supermul s (n-s)
  rw [Nat.add_sub_of_le sn] at aux
  exact (Nat.le_mul_of_pos_right _ (avCount_pos _)).trans aux


end Paired

end Av1324Involution.Cell
