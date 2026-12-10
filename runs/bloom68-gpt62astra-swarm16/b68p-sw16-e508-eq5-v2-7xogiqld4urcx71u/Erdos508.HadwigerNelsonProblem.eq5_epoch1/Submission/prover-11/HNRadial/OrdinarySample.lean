import Submission.HNRadial.RadialDecomposition
import Submission.HNRadial.KoopmanPlaneAudit
import Submission.HNRadial.AEColorExtension

/-! # Measurable sampling from unrestricted colorability

The original coloring is *not* assumed measurable. A countable dense set of unit
vectors suffices for the single sample; extending in the displacement variable
preserves a.e. properness separately for **each** unit displacement. -/

noncomputable section
namespace HNRadial

open MeasureTheory SimpleGraph KoopmanPlane KoopmanPlaneAudit

/-- Sample on prescribed countably many unit shifts, using the radial covariance identity. -/
theorem sample_countable {k : ℕ} (h : (UnitDistancePlaneGraph Set.univ).Colorable k)
    (D : Set JointSample.E) (hD : D.Countable) (hu : ∀ d ∈ D, ‖d‖ = 1) :
    ∃ c : JointSample.E → Fin k, Measurable c ∧ ∀ d ∈ D, ∀ᵐ x ∂volume, c x ≠ c (x + d) := by
  obtain ⟨c, hc⟩ := EuclideanMean.proper_from_colorable h
  have hk : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (c 0).isLt)
  let A := translations c
  let T : PlaneTranslations.Rep (H (StateLaw.law c)) := ⟨A.T, A.T_add⟩
  let K := (T.contSub id).toSubmodule
  apply sample_of_projected_zero hk A K (fun _ => Iff.rfl) StateLaw.C0 StateLaw.measurable_C0 _ D hD hu
  intro i d hd
  let v := vi (StateLaw.law c) StateLaw.C0 StateLaw.measurable_C0 i
  have hv : T.RotFixed v := by
    intro a ha
    refine ⟨(rotations c).T a.arg, rotation_fixes_vi c a.arg i, ?_⟩
    have harg : EuclideanMean.rho a.arg = a := by
      simpa only [EuclideanMean.rho, ha, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I a
    intro z w
    simpa only [harg] using rotation_translation c a.arg z w
  have hd0 : d ≠ 0 := fun he => by simp [he] at hd
  calc
    inner ℝ (K.starProjection v) (A.T d (K.starProjection v)) =
        inner ℝ (T.U d (K.starProjection v)) (K.starProjection v) := real_inner_comm _ _
    _ = inner ℝ (T.U d v) v := (T.coeff_eq_continuousPart hv hd0).symm
    _ = inner ℝ v (A.T d v) := real_inner_comm _ _
    _ = 0 := original_zero c hc i d hd

/-- One Borel coloring, proper at volume-a.e. site for each fixed unit shift.
The exceptional set of sites may depend on the shift. -/
theorem sample_all_units {k : ℕ} (h : (UnitDistancePlaneGraph Set.univ).Colorable k) :
    ∃ c : JointSample.E → Fin k, Measurable c ∧
      ∀ d : JointSample.E, ‖d‖ = 1 → ∀ᵐ x ∂volume, c x ≠ c (x + d) := by
  let S : Set JointSample.E := {d | ‖d‖ = 1}
  obtain ⟨Q, hQ, hDense⟩ := TopologicalSpace.exists_countable_dense S
  let D := Subtype.val '' Q
  have hu : ∀ d ∈ D, ‖d‖ = 1 := fun _ ⟨y, _, hy⟩ => hy ▸ y.property
  obtain ⟨c, hm, hc⟩ := sample_countable h D (hQ.image Subtype.val) hu
  refine ⟨c, hm, fun d hd => PlaneAEColor.ae_proper_on_closure D c hm hc d ?_⟩
  exact mem_closure_image continuous_subtype_val.continuousAt (hDense ⟨d, hd⟩)

/-- If pointwise properness is needed, there is a coloring measurable for the
Lebesgue completion. This does not claim that the exact coloring is Borel. -/
theorem exact_aeMeasurable_of_colorable {k : ℕ} (h : (UnitDistancePlaneGraph Set.univ).Colorable k) :
    ∃ c : JointSample.E → Fin k, AEMeasurable c volume ∧
      ∀ d : JointSample.E, ‖d‖ = 1 → ∀ x, c x ≠ c (x + d) := by
  obtain ⟨c, hm, hc⟩ := sample_all_units h
  obtain ⟨c', _, hm', hc'⟩ := PlaneAEColor.measurable_coloring_exactify {d | ‖d‖ = 1} c hm hc
  exact ⟨c', hm', hc'⟩

/-- Complex-plane Borel readout, with the minus sign used by the feasible-palette tests. -/
theorem sample_complex {k : ℕ} (h : (UnitDistancePlaneGraph Set.univ).Colorable k) :
    ∃ c : ℂ → Fin k, Measurable c ∧ ∀ u : ℂ, ‖u‖ = 1 → ∀ᵐ x ∂volume, c x ≠ c (x - u) := by
  obtain ⟨c, hm, hc⟩ := sample_all_units h
  let e : ℂ ≃ₗᵢ[ℝ] JointSample.E := Complex.orthonormalBasisOneI.repr
  refine ⟨c ∘ e, hm.comp e.continuous.measurable, fun u hu => ?_⟩
  have hd : ‖-(e u)‖ = 1 := by rw [norm_neg, e.norm_map, hu]
  have he := e.measurePreserving.quasiMeasurePreserving.ae (hc (-(e u)) hd)
  simpa only [Function.comp_apply, sub_eq_add_neg, map_add, map_neg] using he

end HNRadial
