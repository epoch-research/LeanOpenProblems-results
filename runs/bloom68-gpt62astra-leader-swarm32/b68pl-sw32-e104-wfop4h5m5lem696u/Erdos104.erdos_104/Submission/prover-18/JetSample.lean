import Submission.JetPropagation

/-!
# Detecting a simple common implicit jet equation

A single coefficient bank is sufficient even when the sampled polynomial is not
squarefree. Compare true records across their *individual* multiplicities; all
crossings charge a single nonzero jet derivative on the lower endpoint. This
avoids coefficient-height estimates for factors or gcd's.
-/

open Finset Polynomial
open scoped Polynomial.Bivariate WithZero

namespace Erdos104.JetInterpolation

variable {F k V J I : Type*} [Field F] [Field k] [Algebra k F]

/-- First outer partial that is nonzero at the given pair; returns the sentinel
`b+1` when all `b+1` evaluations vanish. -/
noncomputable def jetOrder (Q : F[X][Y]) (b : ℕ) (x y : F) : ℕ := by
  classical
  exact Nat.find (show ∃ j, ((derivative^[j]) Q).evalEval x y ≠ 0 ∨ j=b+1 from ⟨b+1,Or.inr rfl⟩)

private theorem order_spec (Q : F[X][Y]) (b : ℕ) (x y : F) :
    jetOrder Q b x y ≤ b+1 ∧
    (((derivative^[jetOrder Q b x y]) Q).evalEval x y ≠ 0 ∨ jetOrder Q b x y = b+1) ∧
    ∀ j < jetOrder Q b x y, ((derivative^[j]) Q).evalEval x y = 0 := by
  classical
  unfold jetOrder
  let hF : ∃ j, ((derivative^[j]) Q).evalEval x y ≠ 0 ∨ j=b+1 := ⟨b+1,Or.inr rfl⟩
  exact ⟨Nat.find_min' hF (Or.inr rfl), Nat.find_spec hF, fun j h => not_not.mp (fun hh => Nat.find_min hF h (Or.inl hh))⟩

private theorem iter_lead (Q : F[X][Y]) (x y : F) :
    ((derivative^[Q.natDegree]) Q).evalEval x y = (Q.natDegree.factorial : F) * Q.leadingCoeff.eval x := by
  have hd := natDegree_iterate_derivative Q Q.natDegree
  have h₀ := eq_C_of_natDegree_eq_zero (show ((derivative^[Q.natDegree]) Q).natDegree=0 by omega)
  conv_lhs => rw [h₀, evalEval_C, coeff_iterate_derivative]
  simp only [Nat.zero_add, Nat.descFactorial_self, nsmul_eq_mul, coeff_natDegree, eval_mul, eval_natCast]

open scoped Classical in
private theorem num_bad [Fintype I] [CharZero F] {Q : F[X][Y]} (hQ : Q ≠ 0)
    {x y : I → F} {a b : ℕ} (hd : Q.natDegree ≤ b) (hda : ∀ j, (Q.coeff j).natDegree ≤ a)
    (hinj : Function.Injective x) :
    (univ.filter fun i => jetOrder Q b (x i) (y i) = b+1).card ≤ a := by
  classical
  let M := univ.filter fun i => jetOrder Q b (x i) (y i) = b+1
  have h : M.image x ⊆ Q.leadingCoeff.roots.toFinset := by
    intro z hz; rcases mem_image.mp hz with ⟨i,hi,rfl⟩
    have hi' := (mem_filter.mp hi).2
    have eq0 := (order_spec Q b (x i) (y i)).2.2 Q.natDegree <| by rw [hi']; omega
    rw [iter_lead] at eq0
    exact Multiset.mem_toFinset.mpr ((mem_roots <| leadingCoeff_ne_zero.mpr hQ).2 <|
      (mul_eq_zero.mp eq0).resolve_left <| by exact_mod_cast Nat.factorial_ne_zero _)
  exact (card_image_of_injective M hinj) ▸ (card_le_card h).trans <|
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans <| hda _)

theorem Box.iter {a b} {U : Submodule k F} {Q : F[X][Y]} (h : Box a b U Q) (n : ℕ) :
    Box a b U (derivative^[n] Q) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [Function.iterate_succ_apply'] using ih.deriv

open scoped Classical in
/-- True oriented high contacts for a given box, with capacities for each
`(endpoint,place,level)` and endpoint pair. No independence is required. -/
structure HighContacts {S : PoleResidues k F V} (A : PlaceSystem S) (x y : I → F) (b K P : ℕ) where
  marks : Finset J
  l : J → I
  r : J → I
  place : J → V
  level : J → ℕ
  ramp : J → ℕ
  nearx : ∀ j ∈ marks, Near (A.val (place j)) 0 ((level j:ℤ)+1+b*ramp j) (x (l j)) (x (r j))
  neary : ∀ j ∈ marks, Near (A.val (place j)) (ramp j:ℤ) ((level j:ℤ)+1+b*ramp j) (y (l j)) (y (r j))
  cap : ∀ i v u, (marks.filter fun j => (l j=i ∨ r j=i) ∧ (place j,level j)=(v,u)).card ≤ K
  pair : ∀ i t, (marks.filter fun j => l j=i ∧ r j=t).card ≤ P

namespace HighContacts
variable {S : PoleResidues k F V} {A : PlaceSystem S} {x y : I → F} {K P a b H G : ℕ}

open scoped Classical in
noncomputable def rev (C : HighContacts (J := J) A x y b K P) : HighContacts (J := J) A x y b K P where
  marks := C.marks
  l := C.r
  r := C.l
  level := C.level
  ramp := C.ramp
  place := C.place
  nearx := fun j hj => (C.nearx j hj).symm
  neary := fun j hj => (C.neary j hj).symm
  cap := fun i v u => by simpa only [or_comm] using C.cap i v u
  pair := fun t i => by simpa only [and_comm] using C.pair i t

open scoped Classical in
private theorem row [Infinite V] (C : HighContacts (J := J) A x y b K P)
    {Q : F[X][Y]} {E : V →₀ ℕ} (hQ : Box a b (S.bounded E) Q) (i : I) (T : Finset J)
    (hT : T ⊆ C.marks) (hl : ∀ j ∈ T, C.l j=i) (hne : Q.evalEval (x i) (y i) ≠ 0)
    (hr : ∀ j ∈ T, Q.evalEval (x (C.r j)) (y (C.r j)) = 0)
    (hx : mass V (S.pole (x i)) ≤ H) (hy : mass V (S.pole (y i)) ≤ G) :
    T.card ≤ K*(2*mass V E+a*H+b*G) := by
  classical
  have hcap (v : V) (u : ℕ) : (T.filter fun j => (C.place j,C.level j)=(v,u)).card ≤ K :=
    (card_le_card (fun j hj => mem_filter.mpr ⟨hT (mem_filter.mp hj).1, Or.inl (hl j (mem_filter.mp hj).1), (mem_filter.mp hj).2⟩)).trans (C.cap i v u)
  exact (propagate A hQ hne T C.place C.level C.ramp _ _ hr
    (fun j hj => hl j hj ▸ C.nearx j (hT hj)) (fun j hj => hl j hj ▸ C.neary j (hT hj)) K hcap).trans
    (Nat.mul_le_mul_left K (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left a hx) _) (Nat.mul_le_mul_left b hy)))

open scoped Classical in
private theorem diff_order_bound [Fintype I] [Infinite V] (C : HighContacts (J := J) A x y b K P)
    {Q : F[X][Y]} {E : V →₀ ℕ} (hQ : Box a b (S.bounded E) Q)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G) :
    (C.marks.filter fun j => jetOrder Q b (x (C.l j)) (y (C.l j)) < jetOrder Q b (x (C.r j)) (y (C.r j))).card ≤
      (K*(2*mass V E+a*H+b*G))*Fintype.card I := by
  classical
  let o i := jetOrder Q b (x i) (y i)
  let M := C.marks.filter fun j => o (C.l j) < o (C.r j)
  apply Finset.card_le_mul_card_image_of_maps_to (s := M) (t := univ) (f := C.l) (fun _ _ => mem_univ _)
  intro i _
  by_cases ho : o i = b+1
  · have he : M.filter (fun j => C.l j=i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro j hj; obtain ⟨hj,hli⟩ := mem_filter.mp hj
      have hh := (mem_filter.mp hj).2; change o (C.l j) < o (C.r j) at hh
      rw [hli,ho] at hh; exact hh.not_ge (order_spec Q b _ _).1
    simp [he]
  · refine C.row (hQ.iter <| o i) i _ (fun j hj => (mem_filter.mp (mem_filter.mp hj).1).1)
      (fun j hj => (mem_filter.mp hj).2) (((order_spec Q b _ _).2.1).resolve_right ho) ?_ (hx _) (hy _)
    intro j hj
    have h₁ := (mem_filter.mp (mem_filter.mp hj).1).2
    change o (C.l j) < o (C.r j) at h₁
    rw [(mem_filter.mp hj).2] at h₁
    exact (order_spec Q b _ _).2.2 _ h₁

open scoped Classical in
private theorem in_lower [Fintype I] (C : HighContacts (J := J) A x y b K P)
    (d : ℕ) (hmin : ∀ i : I, d ≤ (C.marks.filter fun j => C.r j=i).card) (S : Finset I) :
    d*S.card ≤ (C.marks.filter fun j => C.r j ∈ S).card := by
  classical
  let T := C.marks.filter fun j => C.r j ∈ S
  change _ ≤ T.card
  rw [card_eq_sum_card_fiberwise (s := T) (f := C.r) (t := S) (fun j hj => (mem_filter.mp hj).2)]
  have hrow (i : I) (hi : i ∈ S) : d ≤ (T.filter fun j => C.r j=i).card := by
    apply (hmin i).trans <| card_le_card _
    intro j hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.symm ▸ hi⟩, (mem_filter.mp hj).2⟩
  simpa [mul_comm] using (sum_le_sum (s := S) hrow)

open scoped Classical in
private theorem rectangle (C : HighContacts (J := J) A x y b K P) (L R : Finset I) :
    (C.marks.filter fun j => C.l j ∈ L ∧ C.r j ∈ R).card ≤ P * (L.card * R.card) := by
  classical
  let T := C.marks.filter fun j => C.l j ∈ L ∧ C.r j ∈ R
  rw [← card_product]
  exact card_le_mul_card_image_of_maps_to (f := fun j => (C.l j,C.r j)) (s := T) (t := L ×ˢ R)
    (fun j hj => mem_product.mpr (mem_filter.mp hj).2) P (fun ij _ =>
      (card_le_card (fun j hj => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,
          congrArg Prod.fst (mem_filter.mp hj).2,congrArg Prod.snd (mem_filter.mp hj).2⟩)).trans (C.pair ij.1 ij.2))

open scoped Classical in
/-- Sample-to-simple-equation extraction.  The two inequalities control loss in
passing from a finite sample through its root set to a single shared positive
multiplicity class of marked endpoint pairs.  `D` is an explicit budget
independent of the multiplicity and of the sample.
-/
theorem sample [Fintype I] [Infinite V] [CharZero F] (C : HighContacts (J := J) A x y b K P)
    {Q : F[X][Y]} {E : V →₀ ℕ} (hQ0 : Q ≠ 0) (hQ : Box a b (S.bounded E) Q)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G)
    (hinj : Function.Injective x) (hb : 0 < b)
    (d : ℕ) (hmin : ∀ i : I, d ≤ (C.marks.filter fun j => C.r j=i).card)
    (W : Finset I) (hW : ∀ i ∈ W, Q.evalEval (x i) (y i) = 0) :
    let D := (K*(2*mass V E+a*H+b*G))*Fintype.card I
    ∃ M : ℕ, d*W.card ≤ D + P*(M*W.card) ∧
    ∃ B₀ ⊆ C.marks, d*M ≤ 2*D + P*(a*a) + b*B₀.card ∧
    ∃ F₀ : F[X][Y], Box a b (S.bounded E) F₀ ∧ ∀ j ∈ B₀, ∀ i ∈ ({C.l j,C.r j} : Finset I),
       F₀.evalEval (x i) (y i) = 0 ∧ F₀.derivative.evalEval (x i) (y i) ≠ 0 := by
  classical
  let o i := jetOrder Q b (x i) (y i)
  let Roots := univ.filter fun i => 0 < o i
  let Bad := univ.filter fun i => o i=b+1
  let ltHits := C.marks.filter fun j => o (C.l j) < o (C.r j)
  let gtHits := C.marks.filter fun j => o (C.r j) < o (C.l j)
  let Bads := C.marks.filter fun j => C.l j ∈ Bad ∧ C.r j ∈ Bad
  let Gds := C.marks.filter fun j => o (C.l j) = o (C.r j) ∧ 0 < o (C.l j) ∧ o (C.l j) ≤ b
  let D := (K*(2*mass V E+a*H+b*G))*Fintype.card I
  have ltBound : ltHits.card ≤ D := C.diff_order_bound hQ hx hy
  have gtBound : gtHits.card ≤ D := C.rev.diff_order_bound hQ hx hy
  have badBound : Bads.card ≤ P*(a*a) := (C.rectangle Bad Bad).trans (Nat.mul_le_mul_left P <|
    Nat.mul_le_mul (num_bad hQ0 hQ.degY hQ.degX hinj) (num_bad hQ0 hQ.degY hQ.degX hinj))
  have Wroot : ∀ i ∈ W, 0 < o i := by
    intro i hi; by_contra! hh
    have heq : jetOrder Q b (x i) (y i)=0 := Nat.eq_zero_of_le_zero hh
    have h₀ := (order_spec Q b (x i) (y i)).2.1
    simp [heq,hW i hi] at h₀
  refine ⟨Roots.card, ?_, ?_⟩
  · let RW := C.marks.filter fun j => C.l j ∈ Roots ∧ C.r j ∈ W
    have hle : C.marks.filter (fun j => C.r j ∈ W) ⊆ ltHits ∪ RW := by
      intro j hj; obtain ⟨hjm,hjr⟩ := mem_filter.mp hj
      by_cases hjl : C.l j ∈ Roots
      · exact mem_union_right _ (mem_filter.mpr ⟨hjm,hjl,hjr⟩)
      · have h₁ : ¬ 0 < o (C.l j) := fun hh => hjl (mem_filter.mpr ⟨mem_univ _,hh⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hjm,Nat.lt_of_le_of_lt (Nat.le_of_not_gt h₁) (Wroot _ hjr)⟩)
    exact (C.in_lower d hmin W).trans ((card_le_card hle).trans ((card_union_le _ _).trans <| Nat.add_le_add ltBound (C.rectangle Roots W)))
  · have cover : C.marks.filter (fun j => C.r j ∈ Roots) ⊆ ltHits ∪ gtHits ∪ Bads ∪ Gds := by
      intro j hj
      obtain ⟨hj,hjr⟩ := mem_filter.mp hj
      rcases lt_trichotomy (o (C.l j)) (o (C.r j)) with hl | he | hg
      · exact mem_union_left _ <| mem_union_left _ <| mem_union_left _ (mem_filter.mpr ⟨hj,hl⟩)
      · have hh := (mem_filter.mp hjr).2
        by_cases hle : o (C.l j) ≤ b
        · exact mem_union_right _ (mem_filter.mpr ⟨hj,he,he.symm ▸ hh,hle⟩)
        · have hle' : o (C.l j) ≤ b+1 := (order_spec Q b _ _).1
          have hx₁ : o (C.l j)=b+1 := by omega
          exact mem_union_left _ <| mem_union_right _ (mem_filter.mpr ⟨hj,mem_filter.mpr ⟨mem_univ _,hx₁⟩,
            mem_filter.mpr ⟨mem_univ _,he ▸ hx₁⟩⟩)
      · exact mem_union_left _ <| mem_union_left _ <| mem_union_right _ (mem_filter.mpr ⟨hj,hg⟩)
    let fiber (m : ℕ) := Gds.filter fun j => o (C.l j) - 1 = m
    obtain ⟨m,hm,hmmax⟩ := exists_max_image (range b) (fun m => (fiber m).card) (nonempty_range_iff.mpr hb.ne')
    have hg : Gds.card ≤ b*(fiber m).card := by
      rw [mul_comm, ← card_range b]
      apply card_le_mul_card_image_of_maps_to (f := fun j => o (C.l j)-1)
      · intro j hj; obtain ⟨_,_,hp,hv⟩ := mem_filter.mp hj; exact mem_range.mpr (by omega)
      · exact hmmax
    refine ⟨fiber m, (filter_subset _ _).trans (filter_subset _ _), ?_, derivative^[m] Q, hQ.iter _, ?_⟩
    · have hbound := (C.in_lower d hmin Roots).trans (card_le_card cover)
      have h₁ := card_union_le (s := ltHits) (t := gtHits)
      have h₂ := card_union_le (s := ltHits ∪ gtHits) (t := Bads)
      have h₃ := card_union_le (s := ltHits ∪ gtHits ∪ Bads) (t := Gds)
      omega
    · intro j hj i hi
      obtain ⟨h₁,hm⟩ := mem_filter.mp hj
      obtain ⟨_,hs,hp,hv⟩ := mem_filter.mp h₁
      have h₀ : jetOrder Q b (x i) (y i) = m+1 := by
        have h₀ : o (C.l j)=m+1 := by omega
        change o i = m+1
        rcases mem_insert.mp hi with rfl | h
        · exact h₀
        · rw [mem_singleton.mp h, ← hs]; exact h₀
      have hi' : m+1 ≤ b := by omega
      refine ⟨(order_spec Q b _ _).2.2 _ (by omega), ?_⟩
      rw [← Function.iterate_succ_apply' (⇑derivative) m Q]
      have hder := (order_spec Q b (x i) (y i)).2.1
      rw [h₀] at hder; exact hder.resolve_right (by omega)

open scoped Classical in
/-- A reservoir and *any* prescribed finite sample produce an equation simple at
both endpoints of a controlled class of true contacts. There is no irreducibility,
generic position, or special ramification-degree hypothesis in this statement. -/
theorem sample_ladder [Fintype I] [Infinite V] [CharZero F] (C : HighContacts (J := J) A x y b K P)
    (hx : ∀ i, mass V (S.pole (x i)) ≤ H) (hy : ∀ i, mass V (S.pole (y i)) ≤ G)
    (hinj : Function.Injective x) (hb : 0 < b) (W : Finset I) (hk : 2*W.card ≤ (a+1)*(b+1))
    {E₀ T : V →₀ ℕ} (hd : 0 < mass V T)
    (bank : ∀ l : ℕ, mass V T*(l+1) ≤ Module.finrank k (S.bounded (E₀+l•T)))
    (d : ℕ) (hmin : ∀ i : I, d ≤ (C.marks.filter fun j => C.r j=i).card) :
    let D := K * (4*mass V E₀ + 3*(a*H) + 3*(b*G) + 2)*Fintype.card I
    ∃ M : ℕ, d*W.card ≤ D + P*(M*W.card) ∧
    ∃ B₀ ⊆ C.marks, d*M ≤ 2*D + P*(a*a) + b*B₀.card ∧
    ∃ E : V →₀ ℕ, mass V E ≤ 2*mass V E₀+a*H+b*G+1 ∧
    ∃ F₀ : F[X][Y], Box a b (S.bounded E) F₀ ∧ ∀ j ∈ B₀, ∀ i ∈ ({C.l j,C.r j} : Finset I),
       F₀.evalEval (x i) (y i) = 0 ∧ F₀.derivative.evalEval (x i) (y i) ≠ 0 := by
  classical
  obtain ⟨E,hE,Q,hQ,hdY,hdX,hcoef,h₀⟩ := interpolate_ladder S.toPoleSpaces
    (fun i : W => x i) (fun i : W => y i) a b H G E₀ T
    (fun i => S.pole (x i)) (fun i => S.pole (y i))
    (fun i => le_refl (S.pole (x i))) (fun i => le_refl (S.pole (y i)))
    (fun i => hx i) (fun i => hy i) hd bank (by simpa using hk)
  obtain ⟨M,hM,B₀,hB,hB',F₀,hF,hF'⟩ := C.sample hQ (⟨hdY, hdX,hcoef⟩ : Box a b (S.bounded E) Q)
    hx hy hinj hb d hmin W fun i hi => h₀ ⟨i,hi⟩
  have capLe : K*(2*mass V E + a*H+b*G)*Fintype.card I ≤
      K*(4*mass V E₀+3*(a*H)+3*(b*G)+2)*Fintype.card I := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  exact ⟨M,hM.trans (Nat.add_le_add_right capLe _), B₀,hB,hB'.trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ capLe) _) _), E,hE,F₀,hF,hF'⟩

end HighContacts
end Erdos104.JetInterpolation
