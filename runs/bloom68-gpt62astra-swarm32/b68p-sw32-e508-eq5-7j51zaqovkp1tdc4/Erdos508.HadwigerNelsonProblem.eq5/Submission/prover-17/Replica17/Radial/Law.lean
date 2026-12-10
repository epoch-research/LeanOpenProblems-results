import Submission.Replica17.Radial.Orbit18Cov
import Submission.Replica17.Radial.Radial12Bridge

/-! # A proper random coloring with continuous radial coincidence off the diagonal -/

open MeasureTheory
noncomputable section

namespace Orbit18

variable {k : ℕ}

/-- The orbit/Riesz law exists even if the original coloring is not measurable. -/
theorem exists_law (c : ℂ → Fin k) (hc : ∀ x y, dist x y = 1 → c x ≠ c y) :
    Nonempty (Law k) :=
  ⟨lawOfMean frameMean ⟨c, fun x y h ↦ hc x y ((dist_eq_norm x y).trans h)⟩⟩

namespace Law

/-- Every rotation-fixed translation coefficient of the law agrees off the origin
with a continuous function of radius. -/
theorem regular_coeff (L : Law k) (v : L.H) (hv : ∀ a, L.R a v = v) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ z : ℂ, z ≠ 0 → inner ℝ (L.T z v) v = F ‖z‖ := by
  let π : Radial1.Rep ℂ L.H := ⟨fun z ↦ (L.T z).toLinearIsometry, L.T_zero, L.T_add⟩
  exact Radial12.plane_regular π L.R L.R_T v hv

/-- Continuous off-diagonal joint occupation probabilities, separately for each hue. -/
theorem hue_regular (L : Law k) :
    ∀ i : Fin k, ∃ F : ℂ → ℝ, Continuous F ∧ ∀ x y : ℂ, x ≠ y →
      L.μ.real ({ω : Config k | ω x = i} ∩ {ω | ω y = i}) = F (x - y) := by
  apply L.hueParts
  intro v hv
  obtain ⟨F, hF, he⟩ := L.regular_coeff v hv
  exact ⟨fun z ↦ F ‖z‖, hF.comp continuous_norm, he⟩

/-- Continuous radial agreement for the total coincidence probability. The value at zero
of the continuous extension is not asserted to be the diagonal coincidence probability. -/
theorem regular (L : Law k) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ x y : ℂ, x ≠ y →
      L.μ.real {ω : Config k | ω x = ω y} = F (dist x y) :=
  L.covariance L.regular_coeff

end Law
end Orbit18

namespace Replica17Radial

/-- A countably additive law, with pointwise proper samples, measurable individual
coordinates, and continuous radial coincidence probability away from the diagonal. -/
def HasRegularColorLaw (k : ℕ) : Prop :=
  ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ (X : ℂ → Ω → Fin k) (F : ℝ → ℝ),
      (∀ x, Measurable (X x)) ∧ (∀ ω x y, dist x y = 1 → X x ω ≠ X y ω) ∧
      Continuous F ∧ ∀ x y, x ≠ y → μ.real {ω | X x ω = X y ω} = F (dist x y)

/-- Unrestricted deterministic coloring to countably additive proper random coloring.
The sample space witnessing this existential is `Orbit18.Config k`; every sample,
not just almost every sample, is proper on all unit pairs simultaneously. -/
theorem law_of_coloring {k : ℕ} (c : ℂ → Fin k)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) : HasRegularColorLaw k := by
  obtain ⟨L⟩ := Orbit18.exists_law c hc
  obtain ⟨F, hF, he⟩ := L.regular
  exact ⟨Orbit18.Config k, inferInstance, L.μ, inferInstance,
    fun x ω ↦ ω x, F, Orbit18.measurable_color,
    fun ω x y hxy ↦ Orbit18.config_proper ω x y ((dist_eq_norm x y).symm.trans hxy), hF, he⟩

end Replica17Radial
