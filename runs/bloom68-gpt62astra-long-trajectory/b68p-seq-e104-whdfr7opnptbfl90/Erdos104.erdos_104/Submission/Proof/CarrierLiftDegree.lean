import Submission.Proof.CarrierLiftResidual

/-! # A transcendental slope sees the full total degree

The top coefficient of `F(X,mX+n)` is a nonzero polynomial in `m`, independent
of the intercept even over a power-series ring. Thus the leading coefficient
can be normalized by a *constant* on the intercept deformation. -/
namespace Audit104.CarrierLift
noncomputable section
open Polynomial
open scoped PowerSeries
variable {k R : Type*} [Field k] [CommRing R] [Nontrivial R] [Algebra k R]

private def weight (e : Fin 2 →₀ ℕ) := e 0+e 1

/-- Top homogeneous part evaluated at `(1,M)`, with `M` still an indeterminate. -/
def directionPoly (F : Bivar k) (d : ℕ) : k[X] := ∑ e ∈ F.support,
  if weight e = d then monomial (e 1) (F.coeff e) else 0

private theorem weight_le (F : Bivar k) {e} (h : e ∈ F.support) : weight e ≤ F.totalDegree := by
  have hh := MvPolynomial.le_totalDegree h; rwa [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at hh

omit [CommRing R] [Nontrivial R] [Algebra k R] in
theorem directionPoly_ne_zero {F : Bivar k} (hf : F ≠ 0) : directionPoly F F.totalDegree ≠ 0 := by
  classical
  obtain ⟨e,he,h⟩ := F.support.exists_mem_eq_sup (MvPolynomial.support_nonempty.mpr hf) weight
  have heq : F.totalDegree = weight e := by
    rw [← h]; unfold MvPolynomial.totalDegree; apply Finset.sup_congr rfl; intro m _
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]; rfl
  intro hz; apply MvPolynomial.mem_support_iff.mp he
  have hc := congrArg (fun p : k[X] ↦ p.coeff (e 1)) hz
  simp only [directionPoly,finsetSum_coeff,coeff_zero] at hc
  rw [Finset.sum_eq_single_of_mem e he] at hc
  · simpa [heq] using hc
  · intro a _ ha; by_cases b : weight a = F.totalDegree
    · have ne : a 1 ≠ e 1 := by
        intro e₁; apply ha; ext i; fin_cases i
        · change a 0 = e 0; dsimp [weight] at heq b; omega
        · exact e₁
      simp [b,coeff_monomial,ne]
    · simp [b]

omit [Nontrivial R] in
private theorem cut_mono (m n : R) (e : Fin 2 →₀ ℕ) (c : k) :
    cut (MvPolynomial.monomial e c) m n = C (algebraMap k R c) * (X^(e 0)*(C m*X+C n)^(e 1)) := by
  rw [cut,val₂,MvPolynomial.aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two]
  · rfl
  · simp

private theorem mono_bound (m n : R) (e : Fin 2 →₀ ℕ) (c : k) :
    (cut (MvPolynomial.monomial e c) m n).natDegree ≤ weight e := by
  rw [cut_mono]; apply natDegree_mul_le.trans; rw [natDegree_C,zero_add]
  apply natDegree_mul_le.trans; rw [natDegree_X_pow]; apply Nat.add_le_add_left
  simpa using (natDegree_pow_le_of_le (e 1) (natDegree_linear_le (a := m) (b := n)))

theorem cut_bound (F : Bivar k) (m n : R) : (cut F m n).natDegree ≤ F.totalDegree := by
  classical
  conv_lhs => rw [F.as_sum]
  simp only [cut,val₂,map_sum]; apply natDegree_sum_le_of_forall_le
  intro e he; exact (mono_bound m n e _).trans (weight_le F he)

theorem cut_top (F : Bivar k) (m n : R) : (cut F m n).coeff F.totalDegree = aeval m (directionPoly F F.totalDegree) := by
  classical
  conv_lhs => lhs; rw [F.as_sum]
  simp only [directionPoly,cut,val₂,map_sum,finsetSum_coeff]; apply Finset.sum_congr rfl; intro e he
  change (cut (MvPolynomial.monomial e (F.coeff e)) m n).coeff F.totalDegree = _
  by_cases ee : weight e = F.totalDegree
  · rw [if_pos ee,aeval_monomial,cut_mono,coeff_C_mul,← ee,weight,
      coeff_mul_add_eq_of_natDegree_le (natDegree_X_pow_le (e 0)) (by simpa using (natDegree_pow_le_of_le (e 1) (natDegree_linear_le (a := m) (b := n))))]
    have h : ((C m*X+C n)^(e 1)).coeff (e 1) = m^(e 1) := by
      simpa using coeff_pow_of_natDegree_le (m := e 1) (natDegree_linear_le (a := m) (b := n))
    simp [h]
  · rw [if_neg ee,map_zero]; apply coeff_eq_zero_of_natDegree_lt
    exact (mono_bound m n e _).trans_lt ((weight_le F he).lt_of_ne ee)

variable {K : Type*} [Field K] [Algebra k K]

/-- Monic normalization at every transcendental slope, in particular for
quartics. The same nonzero top coefficient gives the degree on the tangent. -/
theorem full_degree {F : Bivar k} (hf : F ≠ 0) {m : K} (hm : Transcendental k m) (n : K) :
    (cut F m n).natDegree = F.totalDegree ∧ ∃ g : K, g ≠ 0 ∧ (family F m n g).Monic ∧
      (family F m n g).natDegree = F.totalDegree := by
  let p := directionPoly F F.totalDegree
  let a := aeval m p
  have ha : a ≠ 0 := fun eq ↦ hm ⟨p,directionPoly_ne_zero hf,eq⟩
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero (cut_bound ..) ((cut_top ..).trans_ne ha),a⁻¹,inv_ne_zero ha,?_⟩
  let P := family F m n a⁻¹
  have bound : P.natDegree ≤ F.totalDegree := natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; apply cut_bound)
  have eq : P.coeff F.totalDegree = 1 := by
    change (C (PowerSeries.C a⁻¹)*_).coeff F.totalDegree = 1
    rw [coeff_C_mul,cut_top]; change PowerSeries.C a⁻¹ * aeval (algebraMap K K⟦X⟧ m) p = 1
    rw [aeval_algebraMap_apply]; change PowerSeries.C a⁻¹ * PowerSeries.C a = 1
    rw [← map_mul,inv_mul_cancel₀ ha,map_one]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ bound eq,natDegree_eq_of_le_of_coeff_ne_zero bound (eq.trans_ne one_ne_zero)⟩
end
end Audit104.CarrierLift
