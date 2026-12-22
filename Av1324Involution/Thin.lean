module

public import Av1324Involution.Count

/-! # Homogeneous subfamilies at one join -/

@[expose] public section
namespace Av1324Involution.Cell

open Finset

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {n u v h l b c d e u' g b' : ℕ}


theorem thin_step (A : ι → Arm n u v h l b c) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ (n+1)^3 * m ∧
    ∃ z, ∃ y, ∃ x ≤ n, ∃ B : Fin m → Arm n y u x c z b,
      (∀ i, (B i).head = (A (j i)).next) ∧ (∀ i, (B i).tail = (A (j i)).rest) := by
  choose z zn y yz x xy B head tail using fun i ↦ (A i).step
  let key (i) : Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    (⟨z i,Nat.lt_succ_of_le (zn i)⟩,⟨y i,Nat.lt_succ_of_le ((yz i).trans (zn i))⟩,
      ⟨x i,Nat.lt_succ_of_le ((xy i).trans ((yz i).trans (zn i)))⟩)
  obtain ⟨m,hm,j,hj,eq⟩ := thin key
  let : NeZero m := ⟨hm.ne'⟩
  let k := j 0
  have ex (i) : ∃ D : Arm n (y k) u (x k) c (z k) b,
      D.head = (A (j i)).next ∧ D.tail = (A (j i)).rest := by
    have ez : z k = z (j i) := congrArg (fun p ↦ p.1.val) (eq 0 i)
    have ey : y k = y (j i) := congrArg (fun p ↦ p.2.1.val) (eq 0 i)
    have ex : x k = x (j i) := congrArg (fun p ↦ p.2.2.val) (eq 0 i)
    rw [ez,ey,ex]
    exact ⟨B _,head _,tail _⟩
  choose D dh dt using ex
  refine ⟨m,hm,j,?_,z k,y k,x k,(xy k).trans ((yz k).trans (zn k)),D,dh,dt⟩
  simpa [pow_succ,mul_assoc] using hj

theorem thin_lost (A : ι → Arm n u v h l b c) (bad : Finset ℕ) {s : ℕ}
    (hd : d + bad.card ≤ s) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ fee n s ^ 2 * m ∧
      (∀ i k, (A (j i)).chain.lostOp d bad = (A (j k)).chain.lostOp d bad) ∧
      (∀ i k, (A (j i)).chain.lostCl d bad = (A (j k)).chain.lostCl d bad) := by
  have op (i) : (A i).chain.lostOp d bad ∈ sparse n s := by
    apply sparse_mem _ (((A i).chain.lostOp_card _ _).trans hd)
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact ((A i).plot.box (.inl ((A i).chain.arc (mem_range.mp (mem_filter.mp hr).1)).1)).1
  have cl (i) : (A i).chain.lostCl d bad ∈ sparse n s := by
    apply sparse_mem _ (((A i).chain.lostCl_card _ _).trans hd)
    intro a ha
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ha
    exact ((A i).plot.box (.inl ((A i).chain.arc (mem_range.mp (mem_filter.mp hr).1)).1)).2
  let key (i) : ↥(sparse n s) × ↥(sparse n s) := (⟨_,op i⟩,⟨_,cl i⟩)
  obtain ⟨m,hm,j,hj,eq⟩ := thin key
  exact ⟨m,hm,j,by simpa [fee,sq] using hj,
    fun i k ↦ congrArg (fun z ↦ z.1.val) (eq i k),
    fun i k ↦ congrArg (fun z ↦ z.2.val) (eq i k)⟩


/-- The rounded profiles determine one common pruning, valid for every
ordered pair and every later choice of erased outer pairs. -/
theorem thin_profile (A : ι → Arm n u v h l b c) (B : ι → Arm n u' u g c b' b)
    (f : ∀ i, (B i).head = (A i).next)
    (hn : h ≤ n) (gn : g ≤ n) (d q : ℕ) (he : 0 < e) (large : n < q * e) :
    ∃ m > 0, ∃ j : Fin m ↪ ι, Fintype.card ι ≤ (n+1)^(q+2) * m ∧
    ∃ bad : Finset ℕ, bad.card ≤ d + q*d ∧
      ∀ more i k, Legal (front (A ∘ j) d bad i k) (front (B ∘ j) e more i k) := by
  let key (i) : Fin (n+1) × Fin (n+1) × (Fin q → Fin (n+1)) :=
    (⟨(A i).chain.active,Nat.lt_succ_of_le ((depth_le _ _).trans hn)⟩,
      ⟨(B i).chain.before u,Nat.lt_succ_of_le ((depth_le _ _).trans gn)⟩,
      fun t ↦ ⟨(A i).chain.boundary (B i).chain e t,
        Nat.lt_succ_of_le ((depth_le _ _).trans hn)⟩)
  obtain ⟨m,hm,j,hj,eq⟩ := thin key
  let : NeZero m := ⟨hm.ne'⟩
  let bad := (A (j 0)).chain.discard (B (j 0)).chain d e q
  have bounds (i k) (t : ℕ) (lt : t < q) :
      (A (j i)).chain.boundary (B (j i)).chain e t =
      (A (j k)).chain.boundary (B (j k)).chain e t :=
    congrArg (fun z ↦ (z.2.2 ⟨t,lt⟩).val) (eq i k)
  have same (i) : bad = (A (j i)).chain.discard (B (j i)).chain d e q := by
    have p : (A (j 0)).chain.active = (A (j i)).chain.active :=
      congrArg (fun z ↦ z.1.val) (eq 0 i)
    unfold bad Chain.discard
    rw [p]
    congr 1
    exact biUnion_congr rfl fun t ht ↦ by rw [bounds 0 i t (mem_range.mp ht)]
  refine ⟨m,hm,j,?_,bad,Chain.discard_card _ _ _ _ _,?_⟩
  · simpa [Fintype.card_fun,pow_succ,mul_comm,mul_left_comm,mul_assoc] using hj
  intro more i k
  have legal (a) : Legal (A a).head (B a).head := by rw [f]; exact (A a).legal
  exact splice_legal
    ((A (j i)).chain.splice (A (j k)).chain d (· ∉ bad) (A _).cut (A _).cut)
    ((B (j i)).chain.splice (B (j k)).chain e (· ∉ more) (B _).cut (B _).cut)
    (A _).cut (B _).cut (A _).front (B _).front (legal _) (legal _)
    (Chain.compatible _ _ _ _ (legal _) (congrArg (fun z ↦ z.2.1.val) (eq i k))
      fun r rh ok ↦ Chain.safe_of_boundaries _ _ _ _ he (gn.trans_lt large)
        (congrArg (fun z ↦ z.1.val) (eq i k)) (bounds i k) rh (same i ▸ ok))

end Av1324Involution.Cell
