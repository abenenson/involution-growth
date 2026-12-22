module

public import Av1324Involution.Route

/-! # Assemble the staircase from the outside in -/

@[expose] public section
namespace Av1324Involution.Cell

variable {ι : Type} {n u v h l b c d e u' g b' : ℕ}
  {A : ι → Arm n u v h l b c} {B : ι → Arm n u' u g c b' b}

namespace Paired


variable {bad : Finset ℕ}

theorem bounds {i j : ι} {a x} (p : front A d bad i j a x) : a < b ∧ x < c := by
  have h1 := ((A i).chain.join_row (A j).chain d bad (A i).front
    (A i).cut (A j).cut a).mp ⟨x,p⟩
  have h2 := ((A i).chain.join_col (A j).chain d bad (A j).front
    (A i).cut (A j).cut x).mp ⟨a,p⟩
  constructor
  · split at h1
    · obtain ⟨_,t⟩ := h1.1
      exact ((A i).high t).1
    obtain ⟨_,t⟩ := h1
    exact ((A j).high t).1
  · split at h2
    · obtain ⟨_,t⟩ := h2
      exact ((A i).high t).2
    obtain ⟨_,t⟩ := h2.1
    exact ((A j).high t).2

theorem combine {W : ι → ι → Cell}
    (low : ∀ i j a x, W i j a x → l ≤ a ∧ c ≤ x)
    (early : ∀ a < b, Route (a < u) (fun i ↦ (A i).tail.row a) (fun i j ↦ (W i j).row a))
    (pw : ∀ i j, Plot n (W i j))
    (ok : ∀ i j, Free ((front A d bad i j).add (W i j))) (i j : ι) :
    Plot n ((front A d bad i j).add (W i j)) := by
  have m : Matching (front A d bad i j) :=
    (A i).chain.join_matching (A j).chain _ _ (A i).front (A j).front (A i).cut (A j).cut
  have k := (pw i j).matchg
  have disj {a x y} (p : front A d bad i j a x) (q : W i j a y) : False := by
    have t := (early a (bounds p).1).src i j ⟨y,q⟩
    have r := ((A i).chain.join_row (A j).chain d bad (A i).front
      (A i).cut (A j).cut a).mp ⟨x,p⟩
    have aux {z} (f : (A z).head.row a) (g : (A z).tail.row a) : False := by
      obtain ⟨_,hf⟩ := f
      obtain ⟨_,hg⟩ := g
      exact ((A z).high hf).2.ne (by
        have := (A z).plot.matchg.opening (.inl hf) (.inr hg)
        have := ((A z).lo hg).2
        have := ((A z).high hf).2
        omega)
    split at r
    next h => rw [ite_eq_left h] at t; exact aux r.1 t
    next h => rw [ite_eq_right h] at t; exact aux r t
  have disj' {a z x} (p : front A d bad i j a x) (q : W i j z x) : False :=
    (bounds p).2.not_ge (low _ _ _ _ q).2
  refine ⟨⟨?_,?_⟩,ok i j,?_⟩
  · rintro _ _ _ (p|p) (q|q)
    · exact m.opening p q
    · exact (disj p q).elim
    · exact (disj q p).elim
    · exact k.opening p q
  · rintro _ _ _ (p|p) (q|q)
    · exact m.closing p q
    · exact (disj' p q).elim
    · exact (disj' q p).elim
    · exact k.closing p q
  · rintro _ _ (p|p)
    · exact ⟨(bounds p).1.trans_le (A i).le,(bounds p).2.trans_le (A i).stop⟩
    · exact (pw i j).box p

variable (f : ∀ i, (B i).head = (A i).next) (r : ∀ i, (B i).tail = (A i).rest)

theorem extend (Z : Paired B e) (f : ∀ i, (B i).head = (A i).next)
    (r : ∀ i, (B i).tail = (A i).rest)
    (op : ∀ i j, (A i).chain.lostOp d bad = (A j).chain.lostOp d bad)
    (cl : ∀ i j, (A i).chain.lostCl d bad = (A j).chain.lostCl d bad)
    (ok : ∀ i j, Legal (front A d bad i j) (front B e Z.bad i j)) :
    ∃ Y : Paired A d, Y.bad = bad := by
  let W := fun i j ↦ (Z.full i j).flip
  have low (i j a x) (t : W i j a x) : l ≤ a ∧ c ≤ x := by
    rcases t with t | t
    · obtain ⟨_,s⟩ := (Z.headRow x).src i j ⟨a,t⟩
      obtain ⟨_,p⟩ := (Z.headCol a).src i j ⟨x,t⟩
      rw [f] at s p
      exact ⟨((A _).lo p.1).1,((A _).lo s.1).2⟩
    exact ⟨(A i).low.trans (Z.low i j x a t).2,(Z.low i j x a t).1⟩
  have early (a) (lt : a < b) :
      Route (a < u) (fun i ↦ (A i).tail.row a) (fun i j ↦ (W i j).row a) := by
    have no (i j x) : ¬ Z.out i j x a := fun t ↦ lt.not_ge (Z.low _ _ _ _ t).2
    simpa only [W,full,flip,row,Cell.col,add,no,or_false,f,Arm.next,lt,and_true] using Z.headCol a
  refine ⟨⟨bad,W,op,cl,combine low early ?_ ?_,low,early,?_,?_,?_⟩,rfl⟩
  · exact fun i j ↦ ⟨(Z.plot i j).matchg.flip,(Z.plot i j).free.flip,
      fun _ _ t ↦ ((Z.plot i j).box t).symm⟩
  · intro i j
    have vp := ((A i).chain.splice (A j).chain d (· ∉ bad) (A i).cut (A j).cut).valid
      (A i).valid (A j).valid
    have vq := ((B i).chain.splice (B j).chain e (· ∉ Z.bad) (B i).cut (B j).cut).valid
      (B i).valid (B j).valid
    have sep : ∀ ⦃a x y z⦄, front A d bad i j a x → front B e Z.bad i j y z → x < y :=
      fun _ _ _ _ t s ↦ (bounds t).2.trans_le (low _ _ _ _ (.inl s)).2
    exact glue (P := front A d bad i j) (Q := (front B e Z.bad i j).flip)
      (R := (Z.out i j).flip) (join_free vp vq (ok i j) (fun _ _ _ _ p q ↦ sep p q))
      (Z.plot i j).free.flip
      (fun _ _ _ _ p q ↦ sep p q) (fun _ _ _ _ p q ↦
        ⟨(bounds p).1.trans_le (Z.low _ _ _ _ q).2,(bounds p).2.trans_le (Z.low _ _ _ _ q).1⟩)
  · intro a ba
    have no (i j x) : ¬ front B e Z.bad i j x a := fun t ↦ ba.not_gt (bounds t).2
    simpa only [W,full,flip,row,Cell.col,add,no,false_or,r,Arm.rest,ba,and_true] using Z.col a
  · intro x
    have eq (i) : (B i).head.add (B i).tail = (A i).tail.flip := by
      rw [f,r]
      funext y a
      simp only [add,Arm.next,Arm.rest,flip,← and_or_left,lt_or_ge, and_true]
    simpa only [W,Cell.col,row,eq,flip] using Z.fullRow x
  · intro i j k m t s
    have eg {p q a z} (y : W p q = W a z) : Z.full p q = Z.full a z := congrArg flip y
    obtain ⟨t1,t2⟩ := Z.decode (eg t) (eg s)
    rw [f,f] at t1
    rw [r,r] at t2
    funext a x
    by_cases lt : a < b
    · simpa [Arm.next,lt] using congrFun (congrFun t1 x) a
    simpa [Arm.rest,le_of_not_gt lt] using congrFun (congrFun t2 x) a


/-- Stop by recording one whole strip. Only its complement is used as tail. -/
theorem finish [Nonempty ι]
    (op : ∀ i j, (A i).chain.lostOp d bad = (A j).chain.lostOp d bad)
    (cl : ∀ i j, (A i).chain.lostCl d bad = (A j).chain.lostCl d bad)
    (same : ∀ i j, (A i).next = (A j).next) : ∃ Y : Paired A d, Y.bad = bad := by
  let W (i _ : ι) := (A i).rest.flip
  obtain ⟨k⟩ := ‹Nonempty ι›
  have low (i j a x) (t : W i j a x) := (A i).lo t.1
  have early (a) (lt : a < b) :
      Route (a < u) (fun i ↦ (A i).tail.row a) (fun i j ↦ (W i j).row a) := by
    have eq (i) : (A i).tail.row a ↔ (A k).next.col a := by
      rw [same k i]
      simp [Cell.col,Arm.next,lt,row]
    by_cases t : (A k).next.col a
    · exact .inr ⟨fun i ↦ (eq i).mpr t,fun _ _ ⟨_,h⟩ ↦ lt.not_ge h.2⟩
    exact .inl fun i j ↦ iff_of_false (fun ⟨_,h⟩ ↦ lt.not_ge h.2) fun e ↦ t ((eq _).mp e)
  have pw (i j) : Plot n (W i j) :=
    ⟨(A i).back.matchg.sub fun _ _ t ↦ t.1,(A i).back.free.sub fun _ _ t ↦ t.1,
      fun _ _ t ↦ (A i).back.box t.1⟩
  refine ⟨⟨bad,W,op,cl,combine low early pw ?_,low,early,?_,?_,?_⟩,rfl⟩
  · intro i j
    have v : Valid (front A d bad i j) :=
      ((A i).chain.splice (A j).chain d (· ∉ bad) (A i).cut (A j).cut).valid
        (A i).valid (A j).valid
    have h : Free (front A d bad i j) :=
      fun _ _ _ _ _ _ _ _ _ p q r _ bc cd ty yz _ ↦ v p q r bc cd yz ty
    have sep : Apart (front A d bad i j) (W i j) := fun _ _ _ _ p q ↦
      ⟨(bounds p).1.trans_le q.2,(bounds p).2.trans_le (low i j _ _ q).2⟩
    have e := glue (Q := fun _ _ ↦ False)
      (h.sub (fun _ _ t ↦ t.resolve_right id)) ((pw i j).free.sub
        (fun _ _ t ↦ t.resolve_left id)) (fun _ _ _ _ _ t ↦ t.elim) sep
    unfold add
    simpa using e
  · intro a ba
    exact ⟨true,.inl fun i j ↦ by simp [row,W,flip,Arm.rest,ba]⟩
  · intro x
    refine ⟨true,?_⟩
    by_cases t : (A k).next.row x
    · have ex (i) : ∃ a, (A i).tail a x ∧ a < b := by
        rw [same k i] at t
        exact t
      refine .inr ⟨fun i ↦ (ex i).imp fun _ p ↦ p.1,?_⟩
      rintro i j ⟨a,ha⟩
      obtain ⟨z,hz,zb⟩ := ex i
      exact ha.2.not_gt (((A i).back.matchg.closing hz ha.1) ▸ zb)
    refine .inl fun i j ↦ ?_
    change (∃ a, (A i).tail a x ∧ b ≤ a) ↔ (A i).tail.col x
    rw [same k i] at t
    exact ⟨fun ⟨a,ha,_⟩ ↦ ⟨a,ha⟩,fun ⟨a,ha⟩ ↦ ⟨a,ha,le_of_not_gt fun lt ↦
      t ⟨a,ha,lt⟩⟩⟩
  · intro i j z m e _
    funext a x
    by_cases lt : a < b
    · simpa [Arm.next,lt] using congrFun (congrFun (same i z) x) a
    simpa [W,flip,Arm.rest,le_of_not_gt lt] using congrFun (congrFun e a) x

end Paired
end Av1324Involution.Cell
