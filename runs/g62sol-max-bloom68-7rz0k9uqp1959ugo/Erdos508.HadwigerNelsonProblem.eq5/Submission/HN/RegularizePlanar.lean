import Submission.HN.RegularizeLiftAction
import Submission.HN.RegularizeMotion
import Submission.HN.RegularizePatterns

/-!
# Sigma-finite invariant Haar lift for closed lists on the plane

The starting palette need only be a proper palette on the algebraic sites. The
lift has the ordinary frame as a coordinate and retains all closed constraints
a.e.; it does not turn the original palette into an ordinarily measurable map.
The subsequent continuous-factor step is separate.
-/

namespace HN.Regularize

open Set Filter MeasureTheory Topology
open scoped ENNReal

noncomputable section

/-- A pattern on the algebraic unit graph. -/
abbrev AlgebraicPattern (I : Type*) := ProperPattern algUnitEdge I

/-- On the compact pattern space, algebraic motions act by inverse precomposition. -/
def algPatternAction (I : Type*) [TopologicalSpace I] :
    AlgFrames →* (AlgebraicPattern I ≃ₜ AlgebraicPattern I) := ProperPattern.action algUnitEdge_smul

/-- A proper closed-list palette on the algebraic plane gives a sigma-finite
regular lift, with right Haar frame marginal and all closed lists valid
simultaneously almost surely. The measure is invariant by every algebraic
right motion on patterns and frames. -/
theorem exists_algebraicClosedListLift {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [CompactSpace I] (F : I → Set ℂ) (hF : ∀ i, IsClosed (F i)) (c : AlgebraicPattern I)
    (hc : ∀ a, (a : ℂ) ∈ F (c.label a)) :
    ∃ L : InvariantLift (algPatternAction I) algebraicFrames.subtype c frameHaar,
      ∀ᵐ z ∂L.measure, ∀ a : AlgPlane, frameApply z.2 (a : ℂ) ∈ F (z.1.label a) := by
  obtain ⟨M⟩ := exists_algFrames_mean
  exact exists_closedListLift algebraicFrames.subtype dense_algebraicFrames algUnitEdge_smul
    frameHaar M (fun g a => frameApply g (a : ℂ)) (fun a => continuous_frameApply (a : ℂ))
    ((↑) : AlgPlane → ℂ) algFrame_smul_coe F hF c hc

/-- In particular, start from an arbitrary ordinarily unmeasurable full-plane coloring. -/
theorem exists_planarClosedListLift {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [CompactSpace I] (F : I → Set ℂ) (hF : ∀ i, IsClosed (F i)) (c : ℂ → I)
    (hc : ∀ x, x ∈ F (c x)) (hproper : ∀ x y, dist x y = 1 → c x ≠ c y) :
    ∃ L : InvariantLift (algPatternAction I) algebraicFrames.subtype
        (⟨fun a => c (a : ℂ), fun _ _ h => hproper _ _ h⟩ : AlgebraicPattern I) frameHaar,
      ∀ᵐ z ∂L.measure, ∀ a : AlgPlane, frameApply z.2 (a : ℂ) ∈ F (z.1.label a) :=
  exists_algebraicClosedListLift F hF _ (fun a => hc (a : ℂ))

/-- The usual frame band in the sigma-finite localization. -/
def frameBand (r : ℝ) : Set Frames := {g | ‖frameApply g 0‖ ≤ r}

theorem isCompact_frameBand (r : ℝ) : IsCompact (frameBand r) := by
  have h : frameBand r = frameCoords ⁻¹' (Metric.closedBall (0 : ℂ) r ×ˢ (univ : Set Circle)) := by
    ext g
    change ‖frameApply g 0‖ ≤ r ↔ g.left.toAdd ∈ Metric.closedBall (0 : ℂ) r ∧
      g.right ∈ (univ : Set Circle)
    simp [frameApply, Metric.mem_closedBall, dist_zero_right]
  rw [h]
  exact frameCoords.isCompact_preimage.mpr ((isCompact_closedBall _ _).prod isCompact_univ)

/-- The ordinary frames are exhausted by nonnegative integer bands. -/
theorem iUnion_frameBand_nat : (⋃ n : ℕ, frameBand n) = univ := by
  apply eq_univ_of_forall
  intro g
  obtain ⟨n, hn⟩ := exists_nat_ge ‖frameApply g 0‖
  exact mem_iUnion.mpr ⟨n, hn⟩

section Band

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable {ρ : AlgFrames →* (X ≃ₜ X)} {x₀ : X}
variable (L : InvariantLift ρ algebraicFrames.subtype x₀ frameHaar)

/-- The finite measure of a band is preserved by the exact frame marginal. -/
theorem measure_liftedFrameBand_lt_top (r : ℝ) : L.measure (Prod.snd ⁻¹' frameBand r) < ∞ := by
  rw [L.measure_preimage_snd (isCompact_frameBand r).measurableSet]
  exact (isCompact_frameBand r).measure_lt_top

/-- The localized band indicator is an `L²` frame vector. -/
def liftedFrameBandIndicator (r : ℝ) : Lp ℝ 2 L.measure :=
  indicatorConstLp 2 ((isCompact_frameBand r).measurableSet.preimage measurable_snd)
    (measure_liftedFrameBand_lt_top L r).ne 1

/-- In particular, the band indicator has an ordinarily continuous orbit on the
ordinary frame group extending its discrete orbit on the lift. -/
theorem exists_continuous_bandOrbit [BorelSpace X] (r : ℝ) :
    ∃ v : Frames → Lp ℝ 2 L.measure, Continuous v ∧
      ∀ h : AlgFrames, v h.1 = L.shiftLp (𝕜 := ℝ) h (liftedFrameBandIndicator L r) := by
  let f : Lp ℝ 2 frameHaar := indicatorConstLp 2 (isCompact_frameBand r).measurableSet
    ((isCompact_frameBand r).measure_lt_top (μ := frameHaar)).ne 1
  refine ⟨L.ordinaryFrameOrbit (𝕜 := ℝ) f, L.continuous_ordinaryFrameOrbit (by simp) f, fun h => ?_⟩
  rw [show h.1 = algebraicFrames.subtype h from rfl, L.ordinaryFrameOrbit_eq_shift]
  rfl

end Band

end

end HN.Regularize
