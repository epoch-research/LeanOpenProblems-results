import Submission.HN.RegularizeFactorProjection

/-!
# Weighted soft lists on algebraic sites

A projected color indicator is only used with a finite frame-band weight.
The sole coefficient hypothesis is the equality at algebraic unit steps for
origin-rotation-fixed vectors. Positivity turns that equality into disjoint
positive supports, and ordinary frame locality retains the original lists.
-/

namespace HN.Regularize

open Set Filter Function MeasureTheory Topology
open scoped ENNReal InnerProductSpace BigOperators

noncomputable section

namespace Factor

/-- The radial coefficient input, in the exact form needed by closed transfer. -/
def UnitCoefficientIdentity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (π : AlgFrames →* (H ≃ₗᵢ[ℝ] H)) : Prop :=
  ∀ v : H, (∀ u : algebraicRotations, π (algOriginRotation u) v = v) →
    ∀ a : AlgPlane, ‖(a : ℂ)‖ = 1 →
      let P := (HN.Orbit.Action.ofAlgFrames π).continuousProjection
      ⟪π (algTranslate a) (P v), P v⟫_ℝ = ⟪π (algTranslate a) v, v⟫_ℝ

end Factor

/-- A band centered at the placed site, rather than at the origin of the frame. -/
def siteBand (r : ℝ) (x : ℂ) : Set Frames := {g | ‖frameApply g x‖ ≤ r}

theorem measurableSet_siteBand (r : ℝ) (x : ℂ) : MeasurableSet (siteBand r x) :=
  (isClosed_le (continuous_frameApply x).norm continuous_const).measurableSet

@[simp] theorem siteBand_zero (r : ℝ) : siteBand r 0 = frameBand r := rfl

namespace InvariantLift

variable {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
variable {c : AlgebraicPattern I}
variable (L : InvariantLift (algPatternAction I) algebraicFrames.subtype c frameHaar)

/-- Configuration-frame pairs wearing color `i` at the site and in the given band. -/
def siteColorSet (r : ℝ) (a : AlgPlane) (i : I) : Set (AlgebraicPattern I × Frames) :=
  {z | z.2 ∈ siteBand r (a : ℂ) ∧ z.1.label a = i}

theorem measurableSet_siteColorSet (r : ℝ) (a : AlgPlane) (i : I) :
    MeasurableSet (siteColorSet r a i) := by
  let h : IsClosed {p : AlgebraicPattern I | p.label a = i} :=
    isClosed_singleton.preimage (ProperPattern.continuous_label a)
  exact ((measurableSet_siteBand r (a : ℂ)).preimage measurable_snd).inter
    (h.measurableSet.preimage measurable_fst)

omit [DiscreteTopology I] in
theorem measure_siteColorSet_zero_lt_top (r : ℝ) (i : I) :
    L.measure (siteColorSet r 0 i) < ∞ :=
  (measure_mono (fun _ h => h.1 : siteColorSet r 0 i ⊆ Prod.snd ⁻¹' frameBand r)).trans_lt
    (measure_liftedFrameBand_lt_top L r)

/-- Finite-band indicator of the color at the origin. -/
def originColorVector (r : ℝ) (i : I) : Lp ℝ 2 L.measure :=
  indicatorConstLp 2 (measurableSet_siteColorSet r 0 i) (L.measure_siteColorSet_zero_lt_top r i).ne 1

theorem originColorVector_ae (r : ℝ) (i : I) :
    (L.originColorVector r i : AlgebraicPattern I × Frames → ℝ) =ᵐ[L.measure]
      (siteColorSet r 0 i).indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

omit [DiscreteTopology I] in
private theorem siteColorSet_shift (h : AlgFrames) (r : ℝ) (i : I) :
    frameShift (algPatternAction I) algebraicFrames.subtype h ⁻¹' siteColorSet r 0 i =
      siteColorSet r (h • 0) i := by
  ext z
  change (‖frameApply (z.2 * h.1) 0‖ ≤ r ∧ ((algPatternAction I) h⁻¹ z.1).label 0 = i) ↔
    (‖frameApply z.2 ((h • (0 : AlgPlane) : AlgPlane) : ℂ)‖ ≤ r ∧ z.1.label (h • 0) = i)
  simp only [algPatternAction, ProperPattern.label_action, inv_inv, frameApply_mul, algFrame_smul_coe,
    Subalgebra.coe_zero]

theorem originColorVector_shift_ae (h : AlgFrames) (r : ℝ) (i : I) :
    (L.shiftLp (𝕜 := ℝ) h (L.originColorVector r i) : AlgebraicPattern I × Frames → ℝ) =ᵐ[L.measure]
      (siteColorSet r (h • 0) i).indicator (fun _ => 1) := by
  refine (L.shiftLp_ae (𝕜 := ℝ) h _).trans ?_
  filter_upwards [(L.measurePreserving_shift h).quasiMeasurePreserving.ae (L.originColorVector_ae r i)]
    with z hz
  rw [Function.comp_apply, hz, ← siteColorSet_shift h r i]
  by_cases hz' : frameShift (algPatternAction I) algebraicFrames.subtype h z ∈ siteColorSet r 0 i
  · rw [indicator_of_mem hz', indicator_of_mem (mem_preimage.mpr hz')]
  · rw [indicator_of_notMem hz', indicator_of_notMem (fun h => hz' (mem_preimage.mp h))]

theorem originColorVector_rotation_fixed (r : ℝ) (i : I) (u : algebraicRotations) :
    L.frameRep (algOriginRotation u) (L.originColorVector r i) = L.originColorVector r i := by
  apply Lp.ext
  refine (L.originColorVector_shift_ae _ r i).trans ?_
  rw [algOriginRotation_smul, map_zero]
  exact (L.originColorVector_ae r i).symm

theorem originColorVector_nonneg (r : ℝ) (i : I) : 0 ≤ L.originColorVector r i := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [L.originColorVector_ae r i] with z hz
  change 0 ≤ L.originColorVector r i z
  rw [hz]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem originColorVector_mono {r s : ℝ} (hrs : r ≤ s) (i : I) :
    L.originColorVector r i ≤ L.originColorVector s i := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [L.originColorVector_ae r i, L.originColorVector_ae s i] with z hz hw
  rw [hz, hw]
  have hsub : siteColorSet r 0 i ⊆ siteColorSet s 0 i := fun _ h => ⟨h.1.trans hrs, h.2⟩
  exact indicator_le_indicator_of_subset hsub (fun _ => (zero_le_one : (0 : ℝ) ≤ 1)) z

/-- The band partition of unity before projection. -/
theorem sum_originColorVector [Fintype I] (r : ℝ) :
    ∑ i : I, L.originColorVector r i =
      L.frameIndicator (isCompact_frameBand r).measurableSet (isCompact_frameBand r).measure_lt_top.ne := by
  classical
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (L.originColorVector r),
    eventually_all.mpr (L.originColorVector_ae r),
    L.frameIndicator_ae (isCompact_frameBand r).measurableSet (isCompact_frameBand r).measure_lt_top.ne]
    with z hz hall hband
  rw [hz, hband]
  rw [Finset.sum_apply]
  by_cases hz' : z.2 ∈ frameBand r
  · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' frameBand r from hz'),
      Finset.sum_eq_single (z.1.label (0 : AlgPlane))]
    · rw [hall, indicator_of_mem (show z ∈ siteColorSet r 0 (z.1.label 0) from ⟨hz', rfl⟩)]
    · intro i _ hi
      rw [hall, indicator_of_notMem (show z ∉ siteColorSet r 0 i from fun h => hi h.2.symm)]
    · simp
  · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' frameBand r from hz')]
    apply Finset.sum_eq_zero
    intro i _
    rw [hall, indicator_of_notMem (show z ∉ siteColorSet r 0 i from fun h => hz' h.1)]

/-- Positive projected band vector for color `i` at the origin. -/
def originWeight (r : ℝ) (i : I) : Lp ℝ 2 L.measure :=
  L.factorProjection (L.originColorVector r i)

/-- Shift the projected origin weight. The band is now centered at the placed site. -/
def algWeight (r : ℝ) (i : I) (a : AlgPlane) : Lp ℝ 2 L.measure :=
  L.translationAction.T a (L.originWeight r i)

theorem algWeight_eq_project_shift (r : ℝ) (i : I) (a : AlgPlane) :
    L.algWeight r i a = L.factorProjection (L.shiftLp (𝕜 := ℝ) (algTranslate a) (L.originColorVector r i)) :=
  (L.translationAction.continuousProjection_translate a (L.originColorVector r i)).symm

theorem algWeight_nonneg (r : ℝ) (i : I) (a : AlgPlane) : 0 ≤ L.algWeight r i a := by
  rw [L.algWeight_eq_project_shift]
  apply L.factorProjection_nonneg
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [L.originColorVector_shift_ae (algTranslate a) r i] with z hz
  change 0 ≤ L.shiftLp (𝕜 := ℝ) (algTranslate a) (L.originColorVector r i) z
  rw [hz]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem algWeight_mono {r s : ℝ} (hrs : r ≤ s) (i : I) (a : AlgPlane) :
    L.algWeight r i a ≤ L.algWeight s i a := by
  rw [L.algWeight_eq_project_shift, L.algWeight_eq_project_shift]
  apply L.factorProjection_mono
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [L.originColorVector_shift_ae (algTranslate a) r i,
    L.originColorVector_shift_ae (algTranslate a) s i] with z hz hw
  rw [hz, hw]
  have hsub : siteColorSet r (algTranslate a • 0) i ⊆ siteColorSet s (algTranslate a • 0) i := fun _ h => ⟨h.1.trans hrs, h.2⟩
  exact indicator_le_indicator_of_subset hsub (fun _ => (zero_le_one : (0 : ℝ) ≤ 1)) z

theorem sum_algWeight [Fintype I] (r : ℝ) (a : AlgPlane) :
    ∑ i : I, L.algWeight r i a =
      L.shiftLp (𝕜 := ℝ) (algTranslate a)
        (L.frameIndicator (isCompact_frameBand r).measurableSet (isCompact_frameBand r).measure_lt_top.ne) := by
  simp only [algWeight, originWeight, ← map_sum, L.sum_originColorVector r]
  rw [frameIndicator, L.factorProjection_pullFrame]
  rfl

/-- The original closed lists survive projection and algebraic translation. -/
theorem algWeight_ae_list {F : I → Set ℂ} (hF : ∀ i, IsClosed (F i))
    (hlist : ∀ᵐ z ∂L.measure, ∀ a : AlgPlane, frameApply z.2 (a : ℂ) ∈ F (z.1.label a))
    (r : ℝ) (i : I) (a : AlgPlane) :
    ∀ᵐ z ∂L.measure, frameApply z.2 (a : ℂ) ∉ F i → L.algWeight r i a z = 0 := by
  rw [L.algWeight_eq_project_shift]
  apply L.factorProjection_vanish_outside ((hF i).measurableSet.preimage (continuous_frameApply _).measurable)
  filter_upwards [hlist, L.originColorVector_shift_ae (algTranslate a) r i] with z hz hv hnot
  rw [hv, indicator_of_notMem]
  intro h
  have he := h.2
  simp only [algTranslate_smul, add_zero] at he
  exact hnot (he ▸ hz a)

/-- Exact properness makes the original unit coefficient vanish. -/
theorem inner_originColorVector_unit (r : ℝ) (i : I) (a : AlgPlane) (ha : ‖(a : ℂ)‖ = 1) :
    ⟪L.shiftLp (𝕜 := ℝ) (algTranslate a) (L.originColorVector r i), L.originColorVector r i⟫_ℝ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [L.originColorVector_shift_ae (algTranslate a) r i, L.originColorVector_ae r i]
    with z hz h0
  change ⟪L.shiftLp (𝕜 := ℝ) (algTranslate a) (L.originColorVector r i) z, L.originColorVector r i z⟫_ℝ = 0
  rw [hz, h0, Real.inner_apply]
  have hedge : algUnitEdge (0 : AlgPlane) a := by simpa [algUnitEdge, dist_zero_left] using ha
  by_cases h : z ∈ siteColorSet r 0 i
  · have hnot : z ∉ siteColorSet r (algTranslate a • 0) i := by
      intro h'
      exact z.1.proper hedge (h.2.trans (by simpa only [algTranslate_smul, add_zero] using h'.2.symm))
    rw [indicator_of_notMem hnot, zero_mul]
  · rw [indicator_of_notMem h, mul_zero]

/-- Projected band weights have zero inner product across every algebraic unit edge. -/
theorem inner_algWeight_unit (hcoef : Factor.UnitCoefficientIdentity L.frameRep) (r : ℝ) (i : I)
    (a b : AlgPlane) (hab : algUnitEdge a b) : ⟪L.algWeight r i b, L.algWeight r i a⟫_ℝ = 0 := by
  let d := b - a
  have hd : ‖(d : ℂ)‖ = 1 := by
    change ‖(b : ℂ) - (a : ℂ)‖ = 1
    rw [← dist_eq_norm, dist_comm]
    exact hab
  have he : a + d = b := add_sub_cancel a b
  have h := hcoef (L.originColorVector r i) (L.originColorVector_rotation_fixed r i) d hd
  change ⟪L.translationAction.T d (L.originWeight r i), L.originWeight r i⟫_ℝ =
    ⟪L.shiftLp (𝕜 := ℝ) (algTranslate d) (L.originColorVector r i), L.originColorVector r i⟫_ℝ at h
  rw [L.inner_originColorVector_unit r i d hd] at h
  change ⟪L.translationAction.T b (L.originWeight r i), L.translationAction.T a (L.originWeight r i)⟫_ℝ = 0
  rw [← he, L.translationAction.add_apply, (L.translationAction.T a).inner_map_map]
  exact h

/-- No color has positive projected weight at both ends of a fixed algebraic unit edge. -/
theorem algWeight_ae_disjoint (hcoef : Factor.UnitCoefficientIdentity L.frameRep) (r : ℝ) (i : I)
    (a b : AlgPlane) (hab : algUnitEdge a b) :
    ∀ᵐ z ∂L.measure, L.algWeight r i b z * L.algWeight r i a z = 0 :=
  Factor.ae_mul_eq_zero_of_inner_eq_zero (L.algWeight_nonneg r i b) (L.algWeight_nonneg r i a)
    (L.inner_algWeight_unit hcoef r i a b hab)

end InvariantLift

end

end HN.Regularize
