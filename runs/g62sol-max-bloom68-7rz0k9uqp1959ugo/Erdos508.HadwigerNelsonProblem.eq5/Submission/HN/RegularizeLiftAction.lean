import Submission.HN.RegularizeLift
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The discrete action on the lift and the ordinary-continuous frame subspace

All lifted motions induce surjective linear isometries on `Lᵖ`. On vectors that
only depend on the frame, the discrete orbit extends to a norm-continuous orbit
on the ordinary frame group. This continuity does not assert any regularity
of the pattern coordinate as a function of a motion.
-/

namespace HN.Regularize.InvariantLift

open Function MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal

noncomputable section

variable {X Y Γ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [Group Γ] [Group Y] [IsTopologicalGroup Y]
variable [MeasurableSpace X] [MeasurableSpace Y]
variable {ρ : Γ →* (X ≃ₜ X)} {ι : Γ →* Y} {x₀ : X} {m : Measure Y}
variable (L : InvariantLift ρ ι x₀ m) {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Embed the ordinary frame functions as an isometric copy in the lifted `Lᵖ`. -/
def pullFrame : Lp E p m →ₗᵢ[𝕜] Lp E p L.measure :=
  Lp.compMeasurePreservingₗᵢ 𝕜 Prod.snd L.measurePreserving_snd

variable [BorelSpace X] [BorelSpace Y] [SecondCountableTopologyEither X Y]

/-- The discrete motion isometry, given by composition on the domain. -/
def shiftLp (h : Γ) : Lp E p L.measure →ₗᵢ[𝕜] Lp E p L.measure :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (frameShift ρ ι h) (L.measurePreserving_shift h)

theorem shiftLp_ae (h : Γ) (f : Lp E p L.measure) :
    (L.shiftLp (𝕜 := 𝕜) h f : X × Y → E) =ᵐ[L.measure] f ∘ frameShift ρ ι h :=
  Lp.coeFn_compMeasurePreserving f (L.measurePreserving_shift h)

@[simp] theorem shiftLp_one (f : Lp E p L.measure) : L.shiftLp (𝕜 := 𝕜) 1 f = f := by
  apply Lp.ext
  filter_upwards [L.shiftLp_ae (𝕜 := 𝕜) 1 f] with z hz
  rw [hz, Function.comp_apply, show frameShift ρ ι 1 z = z by simp]

theorem shiftLp_mul (g h : Γ) (f : Lp E p L.measure) :
    L.shiftLp (𝕜 := 𝕜) (g * h) f = L.shiftLp (𝕜 := 𝕜) g (L.shiftLp (𝕜 := 𝕜) h f) := by
  apply Lp.ext
  filter_upwards [L.shiftLp_ae (𝕜 := 𝕜) (g * h) f, L.shiftLp_ae (𝕜 := 𝕜) g (L.shiftLp (𝕜 := 𝕜) h f),
    (L.measurePreserving_shift g).quasiMeasurePreserving.ae (L.shiftLp_ae (𝕜 := 𝕜) h f)]
    with z hgh hg hh
  rw [hgh, hg, Function.comp_apply, Function.comp_apply, hh, Function.comp_apply, frameShift_mul]

/-- The discrete action has inverses on `Lᵖ`, and so is unitary in the Hilbert case `p = 2`. -/
def shiftLpEquiv (h : Γ) : Lp E p L.measure ≃ₗᵢ[𝕜] Lp E p L.measure where
  toLinearEquiv :=
    { (L.shiftLp (𝕜 := 𝕜) h).toLinearMap with
      invFun := L.shiftLp (𝕜 := 𝕜) h⁻¹
      left_inv f := by
        change L.shiftLp (𝕜 := 𝕜) h⁻¹ (L.shiftLp (𝕜 := 𝕜) h f) = f
        rw [← L.shiftLp_mul, inv_mul_cancel, L.shiftLp_one]
      right_inv f := by
        change L.shiftLp (𝕜 := 𝕜) h (L.shiftLp (𝕜 := 𝕜) h⁻¹ f) = f
        rw [← L.shiftLp_mul, mul_inv_cancel, L.shiftLp_one] }
  norm_map' := (L.shiftLp (𝕜 := 𝕜) h).norm_map

section OrdinaryContinuity

variable [m.IsMulRightInvariant]

/-- Even though the pattern need not move continuously, the frame factor does. -/
def ordinaryFrameOrbit (f : Lp E p m) (y : Y) : Lp E p L.measure :=
  L.pullFrame (𝕜 := 𝕜) (Lp.compMeasurePreserving (· * y) (measurePreserving_mul_right m y) f)

@[simp] theorem ordinaryFrameOrbit_eq_shift (f : Lp E p m) (h : Γ) :
    L.ordinaryFrameOrbit (𝕜 := 𝕜) f (ι h) = L.shiftLp (𝕜 := 𝕜) h (L.pullFrame (𝕜 := 𝕜) f) := by
  rw [ordinaryFrameOrbit]
  change Lp.compMeasurePreserving Prod.snd L.measurePreserving_snd
      (Lp.compMeasurePreserving (· * ι h) (measurePreserving_mul_right m (ι h)) f) =
    Lp.compMeasurePreserving (frameShift ρ ι h) (L.measurePreserving_shift h)
      (Lp.compMeasurePreserving Prod.snd L.measurePreserving_snd f)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  rfl

variable [R1Space Y] [LocallyCompactSpace Y] [m.Regular]

omit [BorelSpace X] [SecondCountableTopologyEither X Y] in
/-- A frame-dependent vector has an ordinary norm-continuous orbit on all
frames. Restriction to the small translations gives continuous vectors in
the sense used for the localized projection. -/
theorem continuous_ordinaryFrameOrbit (hp : p ≠ ∞) (f : Lp E p m) :
    Continuous (L.ordinaryFrameOrbit (𝕜 := 𝕜) f) := by
  let r : C(Y, C(Y, Y)) := (⟨fun z : Y × Y => z.2 * z.1, continuous_snd.mul continuous_fst⟩ :
    C(Y × Y, Y)).curry
  exact (L.pullFrame (𝕜 := 𝕜)).continuous.comp
    (continuous_const.compMeasurePreservingLp r.continuous (measurePreserving_mul_right m) hp)

end OrdinaryContinuity

end

end HN.Regularize.InvariantLift
