import Submission.HN.OrbitMidpoint
import Submission.HN.OrbitPolynomial
import Submission.HN.OrbitProjection

/-!
# The midpoint estimate on the algebraic plane

The exact unit multiplier at `t` is `t + i √(1 - t²)`. The scalar average and
polynomial cancellation come from §2; line orthogonality and radiality of a
rotation-fixed residual come from §1. The resulting projection preserves
translation coefficients at every nonzero algebraic displacement.
-/

noncomputable section

open HN.Regularize
open scoped InnerProductSpace

namespace HN.Orbit.Midpoint

private def algebraicUnitPoint (t : UnitInterval RealAlg) : AlgPlane :=
  algOfReal (t : RealAlg) + algOfReal (realAlgSqrt (1 - (t : RealAlg)^2)) * algI

private theorem algebraicUnitPoint_coe (t : UnitInterval RealAlg) :
    (algebraicUnitPoint t : ℂ) = (((t : RealAlg) : ℝ) : ℂ) +
      (↑(√(1 - ((t : RealAlg) : ℝ)^2)) : ℂ) * Complex.I := rfl

private theorem algebraicUnitPoint_re (t : UnitInterval RealAlg) :
    (algebraicUnitPoint t : ℂ).re = ((t : RealAlg) : ℝ) := by
  simp [algebraicUnitPoint_coe, Complex.mul_re]

private theorem algebraicUnitPoint_im (t : UnitInterval RealAlg) :
    (algebraicUnitPoint t : ℂ).im = √(1 - ((t : RealAlg) : ℝ)^2) := by
  simp [algebraicUnitPoint_coe, Complex.mul_im]

private theorem algebraicUnitPoint_norm (t : UnitInterval RealAlg) :
    ‖(algebraicUnitPoint t : ℂ)‖ = 1 := by
  have ht₀ : 0 ≤ ((t : RealAlg) : ℝ) := t.2.1
  have ht₁ : ((t : RealAlg) : ℝ) ≤ 1 := t.2.2
  have hsq : ((t : RealAlg) : ℝ)^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ ht₀ (zero_le_one : (0 : ℝ) ≤ 1)).mpr ht₁
  rw [Complex.norm_def, Complex.normSq_apply, algebraicUnitPoint_re, algebraicUnitPoint_im,
    ← pow_two, ← pow_two, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  rw [show ((t : RealAlg) : ℝ)^2 + (1 - ((t : RealAlg) : ℝ)^2) = 1 by ring, Real.sqrt_one]

/-- The exact algebraic rotation with the indicated real part. -/
def algebraicRotation (t : UnitInterval RealAlg) : algebraicRotations :=
  algRotationOfNormOne (algebraicUnitPoint t) (algebraicUnitPoint_norm t)

/-- The rotation plus its inverse is exactly twice the real interval parameter. -/
theorem algebraicRotation_trace (t : UnitInterval RealAlg) :
    algMultiplier (algebraicRotation t) + algMultiplier (algebraicRotation t)⁻¹ =
      algebraMap RealAlg AlgPlane (2 * (t : RealAlg)) := by
  apply Subtype.ext
  change ((algebraicRotation t).val : ℂ) + (((algebraicRotation t).val⁻¹ : Circle) : ℂ) =
    (((2 * (t : RealAlg) : RealAlg) : ℝ) : ℂ)
  rw [Circle.coe_inv_eq_conj, Complex.add_conj]
  change (↑(2 * (algebraicUnitPoint t : ℂ).re) : ℂ) = _
  rw [algebraicUnitPoint_re]
  push_cast
  rfl

end HN.Orbit.Midpoint

namespace HN.Orbit.Action

open Midpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ρ : Action AlgPlane H)

/-- An interval average from §2 and orthogonality on the specified field line
provide the polynomial cancellation required by the midpoint estimate. -/
theorem inner_algTranslate_eq_zero_of_line_orthogonal (M : IntervalAverage RealAlg) (w : H)
    (a : AlgPlane) (hrad : ∀ u x, ⟪ρ.T (algRotate u x) w, w⟫_ℝ = ⟪ρ.T x w, w⟫_ℝ)
    (hw : ∀ y ∈ ρ.algLineSubmodule a, ⟪y, w⟫_ℝ = 0) : ⟪ρ.T a w, w⟫_ℝ = 0 := by
  refine coefficient_eq_zero_of_polynomialCancellation ρ w a algMultiplier algebraicRotation M.onInterval
    algebraicRotation_trace hrad M.onInterval_nonneg (M.onInterval_const 1) ?_
  intro Q hQ
  have hcoeff : coefficientAlong ρ w (fun t : UnitInterval RealAlg => Q.eval (t : RealAlg) • a) =
      BoundedFunctions.precomp (Subtype.val : UnitInterval RealAlg → RealAlg)
        ((ρ.polynomialOrbit (algLine a) Q w).innerConst w) := by
    apply BoundedFunctions.ext
    intro t
    simp only [coefficientAlong_apply, BoundedFunctions.precomp_apply, BoundedVectors.innerConst_apply,
      polynomialOrbit_apply, algLine_apply]
  rw [hcoeff]
  exact ρ.polynomial_coefficient_onInterval_eq_zero (algLine a) M w hw Q hQ

/-- The discontinuous residual of a rotation-fixed vector has zero coefficient
at every nonzero algebraic displacement. -/
theorem inner_algResidual_translate_eq_zero (R : algebraicRotations → H ≃ₗᵢ[ℝ] H)
    (hR : ρ.AlgCovariant R) (v : H) (hv : ∀ u, R u v = v) {a : AlgPlane} (ha : a ≠ 0) :
    ⟪ρ.T a (ρ.residual v), ρ.residual v⟫_ℝ = 0 :=
  ρ.inner_algTranslate_eq_zero_of_line_orthogonal (IntervalAverage.ofSubfield RealAlg) (ρ.residual v) a
    (ρ.inner_algRotate_of_fixed R hR (ρ.algResidual_fixed R hR v hv))
    (ρ.inner_residual_eq_zero_on_algLine R hR v hv ha)

/-- Ordinary translation-continuity projection preserves the nonzero
translation coefficients of any origin-rotation-fixed vector. -/
theorem inner_algContinuousProjection_translate_eq (R : algebraicRotations → H ≃ₗᵢ[ℝ] H)
    (hR : ρ.AlgCovariant R) (v : H) (hv : ∀ u, R u v = v) {a : AlgPlane} (ha : a ≠ 0) :
    ⟪ρ.T a (ρ.continuousProjection v), ρ.continuousProjection v⟫_ℝ = ⟪ρ.T a v, v⟫_ℝ := by
  let K := (ρ.continuousSubmodule : Submodule ℝ H)
  let x := ρ.continuousProjection v
  let w := ρ.residual v
  have hv' : v = x + w := by
    dsimp only [x, w, residual]
    abel
  have hx : x ∈ K := K.starProjection_apply_mem _
  have hTx : ρ.T a x ∈ K := by
    change ρ.T a (ρ.continuousProjection v) ∈ K
    rw [← ρ.continuousProjection_translate]
    exact K.starProjection_apply_mem _
  have hw : w ∈ Kᗮ := ρ.residual_mem_orthogonal v
  have hTw : ρ.T a w ∈ Kᗮ := K.starProjection_apply_eq_zero_iff.mp (by
    change ρ.continuousProjection (ρ.T a (ρ.residual v)) = 0
    rw [ρ.continuousProjection_translate, ρ.continuousProjection_residual, map_zero])
  have h₁ : ⟪ρ.T a x, w⟫_ℝ = 0 := (K.mem_orthogonal _).mp hw _ hTx
  have h₂ : ⟪ρ.T a w, x⟫_ℝ = 0 := (real_inner_comm _ _).trans ((K.mem_orthogonal _).mp hTw _ hx)
  have hww : ⟪ρ.T a w, w⟫_ℝ = 0 := ρ.inner_algResidual_translate_eq_zero R hR v hv ha
  change ⟪ρ.T a x, x⟫_ℝ = _
  calc
    _ = ⟪ρ.T a (x + w), x + w⟫_ℝ := by
      simp only [map_add, inner_add_left, inner_add_right, h₁, h₂, hww, add_zero]
    _ = _ := by rw [← hv']

/-- The coefficient equality in the notation of a representation of the
algebraic frames, ready to apply to the lifted `L²` action. -/
theorem inner_algContinuousProjection_translate_eq_ofAlgFrames (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H))
    (v : H) (hv : ∀ u, π (algOriginRotation u) v = v) {a : AlgPlane} (ha : a ≠ 0) :
    let ρ := ofAlgFrames π
    ⟪π (algTranslate a) (ρ.continuousProjection v), ρ.continuousProjection v⟫_ℝ =
      ⟪π (algTranslate a) v, v⟫_ℝ :=
  (ofAlgFrames π).inner_algContinuousProjection_translate_eq (algRotationRep π) (ofAlgFrames_covariant π) v hv ha

end HN.Orbit.Action
