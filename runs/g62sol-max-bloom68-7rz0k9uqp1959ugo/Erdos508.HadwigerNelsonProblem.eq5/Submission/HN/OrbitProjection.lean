import Submission.HN.OrbitProjectionBasic
import Submission.HN.OrbitProjectionGeometry

/-!
# The line projections of a rotation-fixed residual vanish

For the algebraic plane, ordinary continuity on any two distinct field lines
is equivalent to ordinary translation continuity. Their orthogonal projections
therefore multiply to the full projection. Rotation covariance makes all line
projection norms of the residual equal. The finite orthogonality bound over
arbitrarily many slopes forces these norms to vanish.
-/

namespace HN.Orbit.Action

open Filter Topology HN.Regularize
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Restrict a discrete algebraic motion representation to translations. -/
def ofAlgFrames (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H)) : Action AlgPlane H where
  T a := π (algTranslate a)
  zero_apply x := by rw [algTranslate_zero, map_one]; rfl
  add_apply a b x := by rw [algTranslate_add, map_mul]; rfl

@[simp] theorem ofAlgFrames_T (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H)) (a : AlgPlane) :
    (ofAlgFrames π).T a = π (algTranslate a) := rfl

/-- The restriction of the representation to origin rotations. -/
def algRotationRep (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H)) :
    algebraicRotations →* (H ≃ₗᵢ[ℝ] H) := π.comp algOriginRotation

@[simp] theorem algRotationRep_apply (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H)) (u : algebraicRotations) :
    algRotationRep π u = π (algOriginRotation u) := rfl

variable (ρ : Action AlgPlane H)

/-- Exact covariance with the origin rotations. The conclusions only need this intertwining,
not any continuity or even the representation law for the implementing isometries. -/
def AlgCovariant (R : algebraicRotations → H ≃ₗᵢ[ℝ] H) : Prop :=
  ∀ u a x, R u (ρ.T a x) = ρ.T (algRotate u a) (R u x)

theorem ofAlgFrames_covariant (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H)) :
    (ofAlgFrames π).AlgCovariant (algRotationRep π) := by
  intro u a x
  change (π (algOriginRotation u) * π (algTranslate a)) x =
    (π (algTranslate (algRotate u a)) * π (algOriginRotation u)) x
  rw [← map_mul, ← map_mul, algOriginRotation_mul_algTranslate]

/-- The ordinary continuity space along the field line `RealAlg ∙ a`. -/
abbrev algLineSubmodule (a : AlgPlane) : ClosedSubmodule ℝ H := ρ.continuousAlong (algLine a)

/-- Two transverse directions have exact continuous splitting coordinates. Their common
continuity space is the full ordinary continuity space. -/
theorem algLineSubmodule_inf_eq_of_transverse {a b : AlgPlane} (ha : a ≠ 0)
    (hab : algIm (b / a) ≠ 0) :
    (ρ.algLineSubmodule a : Submodule ℝ H) ⊓ (ρ.algLineSubmodule b : Submodule ℝ H) =
      (ρ.continuousSubmodule : Submodule ℝ H) := by
  have hp := (continuous_algCoords a b).fst.tendsto 0
  have hq := (continuous_algCoords a b).snd.tendsto 0
  rw [algCoords_zero] at hp hq
  exact ρ.continuousAlong_inf_eq (algLine a) (algLine b) (continuous_algLine _) (continuous_algLine _)
    (fun z => (algCoords a b z).1) (fun z => (algCoords a b z).2) hp hq (algCoords_spec ha hab)

/-- Continuity along two distinct field lines is precisely ordinary continuity. -/
theorem algLineSubmodule_inf_eq_of_ne {a b : AlgPlane} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Submodule.span RealAlg {a} ≠ Submodule.span RealAlg {b}) :
    (ρ.algLineSubmodule a : Submodule ℝ H) ⊓ (ρ.algLineSubmodule b : Submodule ℝ H) =
      (ρ.continuousSubmodule : Submodule ℝ H) :=
  ρ.algLineSubmodule_inf_eq_of_transverse ha ((algIm_div_ne_zero_iff_span_ne ha hb).mpr hab)

/-- The line-continuity space does not depend on the choice of nonzero generator. -/
theorem algLineSubmodule_smul {c : RealAlg} (hc : c ≠ 0) (a : AlgPlane) :
    ρ.algLineSubmodule (c • a) = ρ.algLineSubmodule a := by
  let e := (LinearEquiv.smulOfNeZero RealAlg RealAlg c hc).toAddEquiv
  have he : Continuous e := continuous_const.mul continuous_id
  have he' : Continuous e.symm := continuous_const.mul continuous_id
  have heq : algLine (c • a) = (algLine a).comp e.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro t
    change t • c • a = (c * t) • a
    rw [smul_smul, mul_comm t c]
  change ρ.continuousAlong (algLine (c • a)) = ρ.continuousAlong (algLine a)
  rw [heq, ρ.continuousAlong_comp_equiv (algLine a) e he he']

/-- Coefficients of a rotation-fixed vector are invariant under rotating the displacement. -/
theorem inner_algRotate_of_fixed (R : algebraicRotations → H ≃ₗᵢ[ℝ] H)
    (hR : ρ.AlgCovariant R) {w : H} (hw : ∀ u, R u w = w) (u : algebraicRotations) (a : AlgPlane) :
    ⟪ρ.T (algRotate u a) w, w⟫_ℝ = ⟪ρ.T a w, w⟫_ℝ := by
  have h := (R u).inner_map_map (ρ.T a w) w
  rwa [hR u a w, hw u] at h

variable [CompleteSpace H]

/-- The orthogonal projection onto the ordinary continuity space of the field line `RealAlg ∙ a`. -/
abbrev algLineProjection (a : AlgPlane) : H →L[ℝ] H := ρ.projectionAlong (algLine a)

/-- All line projections commute, including for coincident lines. -/
theorem algLineProjection_commute (a b : AlgPlane) :
    (ρ.algLineProjection a).comp (ρ.algLineProjection b) =
      (ρ.algLineProjection b).comp (ρ.algLineProjection a) :=
  ρ.projectionAlong_commute (algLine a) (algLine b)

/-- The product of two transverse line projections is the full translation-continuity projection. -/
theorem algLineProjection_comp_of_transverse {a b : AlgPlane} (ha : a ≠ 0) (hab : algIm (b / a) ≠ 0) :
    (ρ.algLineProjection a).comp (ρ.algLineProjection b) = ρ.continuousProjection :=
  ρ.projectionAlong_comp_eq (algLine a) (algLine b) (ρ.algLineSubmodule_inf_eq_of_transverse ha hab)

/-- In particular, this holds for any two distinct field lines with nonzero generators. -/
theorem algLineProjection_comp_of_ne {a b : AlgPlane} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : Submodule.span RealAlg {a} ≠ Submodule.span RealAlg {b}) :
    (ρ.algLineProjection a).comp (ρ.algLineProjection b) = ρ.continuousProjection :=
  ρ.algLineProjection_comp_of_transverse ha ((algIm_div_ne_zero_iff_span_ne ha hb).mpr hab)

/-- The line projections of a full residual are pairwise orthogonal for distinct lines. -/
theorem inner_algLineProjection_residual_eq_zero_of_ne (v : H) {a b : AlgPlane}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : Submodule.span RealAlg {a} ≠ Submodule.span RealAlg {b}) :
    ⟪ρ.algLineProjection a (ρ.residual v), ρ.algLineProjection b (ρ.residual v)⟫_ℝ = 0 :=
  ρ.inner_projectionAlong_eq_zero_of_comp (algLine a) (algLine b)
    (ρ.continuousProjection_residual v) (ρ.algLineProjection_comp_of_ne ha hb hab)

theorem algLineProjection_smul {c : RealAlg} (hc : c ≠ 0) (a : AlgPlane) :
    ρ.algLineProjection (c • a) = ρ.algLineProjection a := by
  change (ρ.algLineSubmodule (c • a) : Submodule ℝ H).starProjection =
    (ρ.algLineSubmodule a : Submodule ℝ H).starProjection
  rw [ρ.algLineSubmodule_smul hc]

section Covariance

variable (R : algebraicRotations → H ≃ₗᵢ[ℝ] H) (hR : ρ.AlgCovariant R)

include hR

/-- Ordinary translation continuity is preserved by origin rotations. -/
theorem continuousProjection_algRotate (u : algebraicRotations) (v : H) :
    ρ.continuousProjection (R u v) = R u (ρ.continuousProjection v) :=
  ρ.continuousProjection_transport (algRotate u) (continuous_algRotate u)
    (continuous_algRotate_symm u) (R u) (hR u) v

/-- The residual of an origin-rotation-fixed vector is again fixed. -/
theorem algResidual_fixed (v : H) (hv : ∀ u, R u v = v) (u : algebraicRotations) :
    R u (ρ.residual v) = ρ.residual v := by
  rw [residual, map_sub, ← ρ.continuousProjection_algRotate R hR u v, hv u]

/-- Conjugation by a rotation transports a line projection to the rotated line. -/
theorem algLineProjection_rotate (u : algebraicRotations) (a : AlgPlane) (v : H) :
    ρ.algLineProjection (algRotate u a) (R u v) = R u (ρ.algLineProjection a v) :=
  ρ.projectionAlong_transport (algLine a) (algLine (algRotate u a)) (R u)
    (fun t x => by rw [hR u, algRotate_line]) v

/-- The line projection norm of an origin-rotation-fixed vector is independent of its direction. -/
theorem norm_algLineProjection_eq_of_fixed {w : H} (hw : ∀ u, R u w = w)
    {a b : AlgPlane} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖ρ.algLineProjection a w‖ = ‖ρ.algLineProjection b w‖ := by
  obtain ⟨u, c, hc, hu⟩ := exists_algRotate_eq_smul ha hb
  have h := ρ.algLineProjection_rotate R hR u a w
  rw [hw u, hu, ρ.algLineProjection_smul hc] at h
  rw [h, (R u).norm_map]

/-- Any rotation-fixed vector in the kernel of the full projection lies in the kernel of
every nonzero line projection. -/
theorem algLineProjection_eq_zero_of_fixed {w : H} (hw₀ : ρ.continuousProjection w = 0)
    (hw : ∀ u, R u w = w) {a : AlgPlane} (ha : a ≠ 0) : ρ.algLineProjection a w = 0 :=
  ρ.projectionAlong_eq_zero_of_same_norm (algLine a) hw₀ (fun i => algLine (algSlope i))
    (fun i _ hij => ρ.algLineProjection_comp_of_transverse (algSlope_ne_zero i) (algSlope_transverse hij))
    (fun i => ρ.norm_algLineProjection_eq_of_fixed R hR hw ha (algSlope_ne_zero i))

/-- The residual of an origin-rotation-fixed vector has zero projection on every nonzero
real algebraic field line. -/
theorem algLineProjection_residual (v : H) (hv : ∀ u, R u v = v) {a : AlgPlane} (ha : a ≠ 0) :
    ρ.algLineProjection a (ρ.residual v) = 0 :=
  ρ.algLineProjection_eq_zero_of_fixed R hR (ρ.continuousProjection_residual v)
    (ρ.algResidual_fixed R hR v hv) ha

/-- In the form needed for weak polynomial cancellation: every line-continuous vector is
orthogonal to the residual of a rotation-fixed vector. -/
theorem inner_residual_eq_zero_on_algLine (v : H) (hv : ∀ u, R u v = v)
    {a : AlgPlane} (ha : a ≠ 0) :
    ∀ y ∈ ρ.algLineSubmodule a, ⟪y, ρ.residual v⟫_ℝ = 0 :=
  (ρ.projectionAlong_eq_zero_iff (algLine a)).mp (ρ.algLineProjection_residual R hR v hv ha)

end Covariance

/-- The residual projection result for a representation of the discrete algebraic motions. -/
theorem algLineProjection_residual_ofAlgFrames (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H))
    (v : H) (hv : ∀ u, π (algOriginRotation u) v = v) {a : AlgPlane} (ha : a ≠ 0) :
    (ofAlgFrames π).algLineProjection a ((ofAlgFrames π).residual v) = 0 :=
  (ofAlgFrames π).algLineProjection_residual (algRotationRep π) (ofAlgFrames_covariant π) v hv ha

/-- The corresponding orthogonality hypothesis for every nonzero real algebraic line. -/
theorem inner_residual_eq_zero_ofAlgFrames (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H))
    (v : H) (hv : ∀ u, π (algOriginRotation u) v = v) {a : AlgPlane} (ha : a ≠ 0) :
    ∀ y ∈ (ofAlgFrames π).algLineSubmodule a, ⟪y, (ofAlgFrames π).residual v⟫_ℝ = 0 :=
  (ofAlgFrames π).inner_residual_eq_zero_on_algLine (algRotationRep π) (ofAlgFrames_covariant π) v hv ha

end

end HN.Orbit.Action
