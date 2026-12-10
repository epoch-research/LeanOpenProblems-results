import Mathlib

/-! # Complex vector states on a compact space

A `⋆`-representation of `C(X,ℂ)` on a complex Hilbert space has a scalar
spectral measure at each vector. We derive the complex assertion from mathlib's
real Riesz–Markov–Kakutani theorem, including positivity and finite mass.
-/

open MeasureTheory CompactlySupportedContinuousMap CompactlySupported
set_option linter.unusedSectionVars false
open scoped ComplexConjugate

noncomputable section
namespace HNFormal.Bochner

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Regard a real continuous test as complex-valued. -/
private def cTest (f : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private def rTest (f : C(X, ℂ)) : C_c(X, ℝ) :=
  ⟨⟨fun x ↦ (f x).re, Complex.continuous_re.comp f.continuous⟩, HasCompactSupport.of_compactSpace _⟩

private def iTest (f : C(X, ℂ)) : C_c(X, ℝ) :=
  ⟨⟨fun x ↦ (f x).im, Complex.continuous_im.comp f.continuous⟩, HasCompactSupport.of_compactSpace _⟩

private def vecFunctional (π : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (v : E) : C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun f := inner ℂ v (π f v)
  map_add' f g := by simp
  map_smul' c f := by simp

private lemma vecFunctional_star (π : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (v : E) (f : C(X, ℂ)) :
    vecFunctional π v (star f) = star (vecFunctional π v f) := by
  change inner ℂ v (π (star f) v) = star (inner ℂ v (π f v))
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

private lemma cTest_vecFunctional_real (π : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (v : E) (f : C(X, ℝ)) :
    ((vecFunctional π v (cTest f)).re : ℂ) = vecFunctional π v (cTest f) := by
  have hs : star (cTest f) = cTest f := by ext x; simp [cTest]
  have he := vecFunctional_star π v (cTest f)
  rw [hs] at he
  exact Complex.conj_eq_iff_re.mp he.symm

private lemma cTest_positive (π : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (v : E)
    (f : C_c(X, ℝ)) (hf : 0 ≤ f) : 0 ≤ (vecFunctional π v (cTest f.toContinuousMap)).re := by
  let s : C(X, ℂ) := cTest ⟨fun x ↦ Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩
  have he : cTest f.toContinuousMap = star s * s := by
    ext x
    change (f x : ℂ) = star (Real.sqrt (f x) : ℂ) * (Real.sqrt (f x) : ℂ)
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (hf x)).symm
  rw [he]
  change 0 ≤ (inner ℂ v (π (star s * s) v)).re
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_nonneg (𝕜 := ℂ) (x := π s v)

private def rFunctional (π : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (v : E) : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ (vecFunctional π v (cTest f.toContinuousMap)).re
      map_add' := fun f g ↦ by
        have e : cTest (f+g).toContinuousMap = cTest f.toContinuousMap + cTest g.toContinuousMap :=
          ContinuousMap.ext fun x ↦ Complex.ofReal_add ..
        simp [e]
      map_smul' := fun a f ↦ by
        have e : cTest (a • f).toContinuousMap = (a : ℂ) • cTest f.toContinuousMap :=
          ContinuousMap.ext fun x ↦ Complex.ofReal_mul ..
        simp [e] }
    (cTest_positive π v)

/-- The scalar measure of an arbitrary vector in a representation of the continuous
functions on a compact Hausdorff space. No nonzero/unit-vector requirement. -/
theorem exists_vectorMeasure (π : C(X, ℂ) →⋆ₐ[ℂ] (E →L[ℂ] E)) (v : E) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ f : C(X, ℂ), ∫ x, f x ∂μ = inner ℂ v (π f v) := by
  let μ := RealRMK.rieszMeasure (rFunctional π v)
  refine ⟨μ, inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure _)), fun f ↦ ?_⟩
  have hR (g : C_c(X, ℝ)) : ∫ x, (g x : ℂ) ∂μ = vecFunctional π v (cTest g.toContinuousMap) := by
    rw [integral_complex_ofReal, RealRMK.integral_rieszMeasure]
    exact cTest_vecFunctional_real π v _
  let r := rTest f
  let i := iTest f
  have he : f = cTest r.toContinuousMap + Complex.I • cTest i.toContinuousMap := by
    ext x
    change f x = ((f x).re : ℂ) + Complex.I * ↑(f x).im
    rw [mul_comm, Complex.re_add_im]
  change _ = vecFunctional π v f
  rw [he, map_add, map_smul]
  change (∫ x, (r x : ℂ) + Complex.I * (i x : ℂ) ∂μ) = _
  rw [integral_add (r.integrable.ofReal) (i.integrable.ofReal.const_mul _), integral_const_mul, hR, hR]
  rfl

end HNFormal.Bochner
