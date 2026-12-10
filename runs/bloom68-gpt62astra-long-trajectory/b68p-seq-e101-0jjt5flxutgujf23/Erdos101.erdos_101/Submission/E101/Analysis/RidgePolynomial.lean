import Submission.E101.Analysis.RidgeFourSlopes

/-! # Ordinary bivariate polynomials for the projective normal form -/

namespace E101.Ridge
open MeasureTheory MvPolynomial
noncomputable section

private def formPoly (A : Plane →ₗ[ℝ] ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 0 * C (A (1,0)) + X 1 * C (A (0,1))

private theorem formPoly_eval (A : Plane →ₗ[ℝ] ℝ) (q : Plane) :
    eval ![q.1,q.2] (formPoly A) = A q := by
  rw [linear_coordinates A q]; simp [formPoly]

private theorem formPoly_degree (A : Plane →ₗ[ℝ] ℝ) : (formPoly A).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans (max_le ?_ ?_)
  all_goals apply (totalDegree_mul ..).trans; simp

/-- Polynomial representing any scalar linear reading of the field. -/
def ProjectiveField.scalarPolynomial (J : ProjectiveField) (N : Plane →ₗ[ℝ] ℝ) : MvPolynomial (Fin 2) ℝ :=
  C (N J.e) + formPoly (N.comp J.M) + formPoly J.L * formPoly N

theorem ProjectiveField.scalarPolynomial_eval (J : ProjectiveField) (N : Plane →ₗ[ℝ] ℝ) (q : Plane) :
    MvPolynomial.eval ![q.1,q.2] (J.scalarPolynomial N) = N (J.eval q) := by
  simp [scalarPolynomial, formPoly_eval, ProjectiveField.eval]

theorem ProjectiveField.scalarPolynomial_degree (J : ProjectiveField) (N : Plane →ₗ[ℝ] ℝ) :
    (J.scalarPolynomial N).totalDegree ≤ 2 := by
  apply (totalDegree_add ..).trans (max_le ?_ ?_)
  · apply (totalDegree_add ..).trans (max_le ?_ (le_trans (formPoly_degree _) (by decide)))
    simp
  · exact (totalDegree_mul ..).trans (add_le_add (formPoly_degree _) (formPoly_degree _))

/-- Total degree, not merely separate degree in each variable. -/
theorem ae_eq_polynomial_of_four_slopes {v : Fin 4 → ℝ} (hv : Function.Injective v)
    {Z : Plane → Plane} {f g : Fin 4 → ℝ → ℝ}
    (hf : ∀ i, AEMeasurable (f i) volume) (hg : ∀ i, AEMeasurable (g i) volume)
    (h : ∀ i, ∀ᵐ q : Plane, normal (v i) (Z q) = f i (normal (v i) q) + q.1*g i (normal (v i) q)) :
    ∃ p r : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 2 ∧ r.totalDegree ≤ 2 ∧
      Z =ᵐ[volume] fun q ↦ (MvPolynomial.eval ![q.1,q.2] p, MvPolynomial.eval ![q.1,q.2] r) := by
  obtain ⟨e,M,L,hJ⟩ := ae_eq_projective_of_four_slopes hv hf hg h
  let J : ProjectiveField := ⟨e,M,L⟩
  refine ⟨J.scalarPolynomial (LinearMap.fst ℝ ℝ ℝ), J.scalarPolynomial (LinearMap.snd ℝ ℝ ℝ),
    J.scalarPolynomial_degree _, J.scalarPolynomial_degree _, ?_⟩
  filter_upwards [hJ] with q hq
  simpa only [J.scalarPolynomial_eval, LinearMap.fst_apply, LinearMap.snd_apply] using! hq

end
end E101.Ridge
