import Mathlib

namespace BCResearch
open MvPolynomial Matrix
open scoped Matrix

/-- Full row rank gives a pivot *chosen from the fixed coefficient columns*, not linear
    combinations of columns that might depend on the field extension. -/
theorem pivot_columns {E J : Type} [Field E] [Fintype J] {h : ℕ} (A : Matrix (Fin h) J E)
    (hA : Function.Surjective A.mulVec) :
    ∃ f : Fin h ↪ J, (A.submatrix id f).det ≠ 0 := by
  classical
  have hsp : Submodule.span E (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin]; exact LinearMap.range_eq_top.mpr hA
  have hr : Module.finrank E (Submodule.span E (Set.range A.col)) = h := by
    rw [hsp]; simp
  have sel := Submodule.exists_fun_fin_finrank_span_eq E (Set.range A.col)
  rw [hr] at sel
  obtain ⟨g, hg, _, hi⟩ := sel
  choose f hf using hg
  have inj : Function.Injective f := fun i j hij ↦ hi.injective (by rw [← hf, ← hf, hij])
  refine ⟨⟨f, inj⟩, Matrix.nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_col ?_)⟩
  change LinearIndependent E (fun i ↦ A.col (f i))
  simpa only [hf] using hi

/-- All pivot entries are polynomial outputs using just *one* extra scalar, the inverse of
    the common pivot determinant. `σ` indexes vertex coordinates and free coefficients. -/
noncomputable def pivotPoly {K σ ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) (b : ι → MvPolynomial σ K) (i : ι) :
    MvPolynomial (Option σ) K := X none * rename some ((A.updateCol i b).det)

theorem pivotPoly_recovers {K E σ ι : Type} [Field K] [Field E] [Algebra K E]
    [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (MvPolynomial σ K)) (b : ι → MvPolynomial σ K) (v : σ → E)
    (u : ι → E) (hu : (aeval v).mapMatrix A *ᵥ u = fun i ↦ aeval v (b i))
    (hd : ((aeval v).mapMatrix A).det ≠ 0) (i : ι) :
    aeval (Option.elim' ((aeval v).mapMatrix A).det⁻¹ v) (pivotPoly A b i) = u i := by
  let A' := (aeval v).mapMatrix A
  change A'.det ≠ 0 at hd
  rw [pivotPoly, map_mul, aeval_X, aeval_rename]
  change A'.det⁻¹ * aeval v ((A.updateCol i b).det) = u i
  have hm : (aeval v).mapMatrix (A.updateCol i b) = A'.updateCol i (fun j ↦ aeval v (b j)) := by
    ext j k; by_cases hk : k = i <;> simp [A', hk]
  rw [AlgHom.map_det, hm, ← cramer_apply, ← hu, cramer_eq_adjugate_mulVec, mulVec_mulVec,
    adjugate_mul, smul_mulVec, one_mulVec]
  change A'.det⁻¹ * (A'.det * u i) = u i
  rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

#print axioms pivot_columns
#print axioms pivotPoly_recovers
end BCResearch
