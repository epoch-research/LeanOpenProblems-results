import FormalConjecturesUtil

/-!
# Determinant invariance for a Koszul row and a polynomial socle certificate

Row syzygies of independent polynomial variables do not change the class of the
Jacobian separator modulo a pure-power box.  This permits nonreduced isolated
fiber components, with no generic-simple-root assumption.
-/

namespace Erdos104.Socle
open Finset MvPolynomial Matrix
open scoped BigOperators

section Matrix
variable {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι]

/-- The linear equations among the cofactors needed for an elementary Koszul row. -/
theorem cofactor_rel (M : Matrix ι ι S) (z : ι→S) (h : M.mulVec z=0) (r j k : ι) :
    z j*M.adjugate k r=z k*M.adjugate j r := by
  let N := M.updateRow r (Pi.single j 1)
  have hv : N.mulVec z=Pi.single r (z j) := by
    change (M.updateRow r _).mulVec z=_
    rw [updateRow_mulVec,h,single_dotProduct,one_mul]; rfl
  have hN : N.adjugate k r = M.adjugate k r := by simp [N,adjugate_apply,updateRow_idem]
  have hd : N.det=M.adjugate j r := (adjugate_apply M j r).symm
  have hh := congrArg (fun a:ι→S ↦ N.adjugate.mulVec a) hv
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_single] at hh
  have hh' := congrFun hh k
  simp [Pi.smul_apply, smul_eq_mul] at hh'
  rw [hd,hN] at hh'
  rw [←mul_comm (M.adjugate k r),←hh',mul_comm]

/-- The submodule spanned by the elementary syzygies of `z`. -/
noncomputable def boundaries (z : ι→S) : Submodule S (ι→S) :=
  Submodule.span S (Set.range (fun ij : ι×ι ↦ z ij.1 • Pi.single ij.2 1-z ij.2 • Pi.single ij.1 1))

private def rowForm (M : Matrix ι ι S) (r : ι) : (ι→S) →ₗ[S] S :=
  (LinearMap.proj r).comp (Mᵀ.cramer)

@[simp] private theorem rowForm_apply (M : Matrix ι ι S) (r : ι) (h : ι→S) :
    rowForm M r h=(M.updateRow r h).det := cramer_transpose_apply M h r

theorem boundaries_le_ker (M : Matrix ι ι S) (z : ι→S) (h : M.mulVec z=0) (r : ι) :
    boundaries z ≤ LinearMap.ker (rowForm M r) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,map_smul,map_smul]
  simp only [rowForm_apply,←adjugate_apply,smul_eq_mul]
  exact sub_eq_zero.mpr (cofactor_rel M z h r i j)

theorem det_eq_of_boundaries {A B : Matrix ι ι S} {z : ι→S} (hA : A.mulVec z=0)
    (hB : B.mulVec z=0) (hd : ∀ r, A r-B r∈boundaries z) : A.det=B.det := by
  classical
  let C (s : Finset ι) : Matrix ι ι S := fun i ↦ if i∈s then A i else B i
  have hn (s : Finset ι) : (C s).mulVec z=0 := by
    ext i; change (if i∈s then A i else B i) ⬝ᵥ z=0
    split <;> first | exact congrFun hA i | exact congrFun hB i
  have hc (s : Finset ι) : (C s).det=B.det := by
    induction s using Finset.induction_on with
    | empty => simp [C]
    | insert i s his ih =>
      have hstep : C (insert i s)=(C s).updateRow i (A i) := by
        apply _root_.funext; intro j
        by_cases hj : j=i
        · subst j; rw [updateRow_self]; simp [C]
        · rw [updateRow_ne hj]; simp [C,hj]
      have hz := boundaries_le_ker (C s) z (hn s) i (hd i)
      rw [LinearMap.mem_ker,map_sub,sub_eq_zero,rowForm_apply,rowForm_apply] at hz
      have hi : B i=C s i := by simp [C,his]
      rw [hstep,hz,hi,updateRow_eq_self,ih]
  have ha : C univ=A := by ext1 i; simp [C]
  rw [←ha]; exact hc univ

end Matrix

section Polynomial
variable {k ι S M : Type*} [CommRing k] [DecidableEq ι] [CommRing S]
    [AddCommGroup M] [Module S M]

omit [DecidableEq ι] in
private theorem factor_X {s : Finset ι} {i : ι} (hi : i∉s) (h : MvPolynomial ι k)
    (hm : h*X i∈Ideal.span (X '' (s : Set ι))) : h∈Ideal.span (X '' (s : Set ι)) := by
  apply mem_ideal_span_X_image.mpr
  intro d hd
  have hd' : d+Finsupp.single i 1 ∈ (h*X i).support := by
    rw [mem_support_iff,coeff_mul_X]; exact mem_support_iff.mp hd
  obtain ⟨j,hj,hv⟩ := mem_ideal_span_X_image.mp hm _ hd'
  have hji : i≠j := by rintro rfl; exact hi hj
  use j,hj
  simpa [Finsupp.single_apply,hji] using hv

/-- Test any polynomial-coordinate syzygy against a vector satisfying just the
pairwise Koszul equalities in a target module. No flatness of the target required. -/
theorem syzygy_test (phi : MvPolynomial ι k →+* S) (g : ι→M)
    (hp : ∀ i j, phi (X i) • g j = phi (X j) • g i)
    (s : Finset ι) (u : ι→MvPolynomial ι k) (hz : ∑ j∈s, u j*X j=0) :
    ∑ j∈s, phi (u j) • g j=0 := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi] at hz ⊢
    have hm : u i*X i∈Ideal.span (X '' (s : Set ι)) := by
      rw [eq_neg_of_add_eq_zero_left hz]
      apply Submodule.neg_mem
      exact Submodule.sum_mem _ (fun j hj ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span
        ⟨j,hj,rfl⟩))
    obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (MvPolynomial ι k)).mp (factor_X hi _ hm)
    have huc : ∑ j∈s,c j*X j=u i := by simpa [smul_eq_mul] using hc
    have hsum : ∑ j∈s, (u j+c j*X i)*X j=0 := by
      calc
        _ = (∑ j∈s,u j*X j)+(∑ j∈s,c j*X j)*X i := by simp only [add_mul,sum_add_distrib,sum_mul]; congr 1; apply sum_congr rfl; intro j hj; ring
        _ = _ := by rw [huc,add_comm]; exact hz
    have hh := ih (fun j ↦ u j+c j*X i) hsum
    have he : (∑ j∈s, phi (c j*X i) • g j)=phi (u i) • g i := by
      rw [←huc,map_sum,Finset.sum_smul]
      apply sum_congr rfl
      intro j hj; simp only [map_mul,mul_smul,hp i j]
    simp only [map_add,add_smul,sum_add_distrib,he] at hh
    rwa [add_comm]

variable [Fintype ι]
/-- Any polynomial syzygy maps into the Koszul boundary submodule over any ring. -/
theorem row_mem_boundaries (phi : MvPolynomial ι k →+* S) (u : ι→MvPolynomial ι k)
    (hu : ∑ j,u j*X j=0) : (fun j ↦ phi (u j)) ∈ boundaries (fun j ↦ phi (X j)) := by
  classical
  let B := boundaries (fun j ↦ phi (X j))
  let g := fun j ↦ B.mkQ (Pi.single j (1:S))
  have hpair (i j:ι) : phi (X i) • g j=phi (X j) • g i := by
    rw [←sub_eq_zero,←B.mkQ.map_smul,←B.mkQ.map_smul,←map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨⟨i,j⟩,rfl⟩
  have h := syzygy_test phi g hpair univ u hu
  have he : (∑ j, phi (u j) • g j) = B.mkQ (fun j ↦ phi (u j)) := by
    simp only [g,←B.mkQ.map_smul,←map_sum]
    congr 1; ext j; simp [Pi.single_apply]
  rwa [he,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h

end Polynomial

section Certificate
variable {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
local notation "P" => MvPolynomial ι k

noncomputable def boxIdeal (k : Type*) [Field k] {ι} (n : ι→ℕ) : Ideal (MvPolynomial ι k) :=
  Ideal.span (Set.range fun i ↦ (X i)^(n i+1))

/-- Multiplying the socle monomial of a pure-power box by a polynomial that does
not vanish at zero still gives a nonzero class modulo that box. -/
theorem top_not_mem_box (n : ι→ℕ) (g : P) (hg : constantCoeff g≠0) :
    g*(∏i,X i^n i) ∉ boxIdeal k n := by
  classical
  let m : ι→₀ℕ := ∑ i, Finsupp.single i (n i)
  have hm (i) : m i=n i := by simp [m,Finsupp.finsetSum_apply,Finsupp.single_apply]
  have he : (∏ i, (X i : P)^n i) = monomial m 1 := by simp only [m,monomial_sum_one,←X_pow_eq_monomial]
  have hc : m∈(g*(∏ i,X i^n i)).support := by
    rw [he,mem_support_iff,coeff_mul_monomial']; simpa using (show coeff 0 g≠0 from hg)
  let u := fun i:ι ↦ Finsupp.single i (n i+1)
  have hi : boxIdeal k n=Ideal.span ((fun j ↦ monomial j (1:k)) '' Set.range u) := by
    rw [←Set.range_comp,boxIdeal]; simp [u,X_pow_eq_monomial,Function.comp_def]
  rw [hi,mem_ideal_span_monomial_image]
  intro h
  obtain ⟨_,⟨i,rfl⟩,hd⟩ := h _ hc
  have hj := Finsupp.single_le_iff.mp hd
  rw [hm] at hj; omega

/-- An elementary Artin-socle certificate for a possibly multiple isolated zero.
`A X = f` and `C f = diag(g) X^(n+1)`, with each multiplier a local unit at zero.
Then the determinant of the division matrix remains nonzero in the *finite* algebra
modulo the equations and the raw box powers, regardless of all other components. -/
theorem det_not_mem_box_sup (n : ι→ℕ) (f g : ι→P) (A C : Matrix ι ι P)
    (hg : ∀i, constantCoeff (g i)≠0) (ha : A.mulVec X=f)
    (hc : C.mulVec f=fun i ↦ g i * X i^(n i+1)) :
    A.det∉boxIdeal k n ⊔ Ideal.span (Set.range f) := by
  classical
  let J := boxIdeal k n
  let phi := Ideal.Quotient.mk J
  let z := fun i : ι ↦ phi (X i)
  let H := C*A
  let D : Matrix ι ι P := diagonal fun i ↦ g i * X i^n i
  have hvH : H.mulVec X=fun i ↦ g i*X i^(n i+1) := by rw [show H=C*A from rfl,←mulVec_mulVec,ha,hc]
  have hvD : D.mulVec X=fun i ↦ g i*X i^(n i+1) := by ext1 i; rw [mulVec_diagonal,pow_succ]; ring
  have hP (i) : phi (X i^(n i+1))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have hn (M : Matrix ι ι P) (hM : M.mulVec X=fun i ↦ g i*X i^(n i+1)) :
      (M.map phi).mulVec z=0 := by
    ext i; change (M.map phi *ᵥ ⇑phi ∘ X) i=0
    rw [←phi.map_mulVec,hM]; simp only [map_mul,hP,mul_zero]
  have hs : phi H.det=phi D.det := by
    rw [RingHom.map_det,RingHom.map_det]
    apply det_eq_of_boundaries (hn H hvH) (hn D hvD)
    intro i
    have hrow := congrFun (hvH.trans hvD.symm) i
    have hdiff : ∑ j,(H i j-D i j)*X j=0 := by
      simpa only [sub_mul,sum_sub_distrib,sub_eq_zero,Matrix.mulVec,dotProduct] using hrow
    change (fun j ↦ phi (H i j)-phi (D i j)) ∈ boundaries (fun j ↦ phi (X j))
    simpa only [map_sub] using row_mem_boundaries phi (fun j ↦ H i j-D i j) hdiff
  have hD : phi D.det ≠0 := by
    rw [show D.det=∏i, g i * X i^n i from det_diagonal,prod_mul_distrib]
    exact fun h ↦ top_not_mem_box n (∏i,g i) (by simpa only [map_prod] using (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hg i))) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hf (i) : phi C.det *phi (f i)=0 := by
    have he : (C.map phi).mulVec (fun j ↦ phi (f j))=0 := by
      ext j; change ((C.map phi).mulVec (⇑phi ∘ f)) j=0
      rw [←phi.map_mulVec,hc]; simp only [map_mul,hP,mul_zero]
    have h := congrArg (fun v ↦ (C.map phi).adjugate.mulVec v) he
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at h
    rw [RingHom.map_det]; exact congrFun h i
  intro hA
  obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hA
  obtain ⟨c,hc'⟩ := Ideal.mem_span_range_iff_exists_fun.mp hq
  have hq0 : phi C.det*phi q=0 := by
    rw [←hc',map_sum,mul_sum]
    apply sum_eq_zero
    intro i hi; rw [map_mul,mul_left_comm,hf,mul_zero]
  apply hD
  rw [←hs,show H=C*A from rfl,det_mul,←he,map_mul,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hp,zero_add,hq0]

end Certificate
end Erdos104.Socle
