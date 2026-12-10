import Submission.Radial29.Orbit18Cov
import Submission.Masks29.ColorCovBridge23

/-! # From off-diagonal orbit coefficients to conull independent masks

The base coloring need not be measurable. Regularity is a hypothesis on its orbit law,
not a conclusion about arbitrary proper colorings.
-/

namespace Orbit18

variable {k : ℕ}

namespace Law

/-- Every rotation-fixed vector has a continuous representative for its translation
coefficient away from zero. No equality is required at zero. -/
def OffDiagRegular (L : Law k) : Prop :=
  ∀ v : L.H, (∀ a : Circle, L.R a v = v) →
    ∃ F : ℂ → ℝ, Continuous F ∧ ∀ z : ℂ, z ≠ 0 → inner ℝ (L.T z v) v = F z

/-- Apply off-diagonal regularity to the hue indicators of the law. -/
theorem conullMasks_of_offDiagRegular (L : Law k) (h : L.OffDiagRegular) :
    ColorCov23.HasConullMasks (Fin k) :=
  ColorCov23.masks_of_regular_hues L.μ (fun x (ω : Config k) => ω x)
    (fun x i => col_meas i x) (L.hueParts h) (fun _ _ hxy => L.ae_proper hxy)

end Law

/-- The orbit law of a base coloring in the `dist` form of the graph reduction. -/
noncomputable def lawOfProper (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) : Law k :=
  lawOfMean frameMean ⟨c, fun x y hxy => hc x y ((dist_eq_norm x y).trans hxy)⟩

/-- A proper base coloring whose orbit law is off-diagonally regular yields conull masks. -/
theorem conullMasks_of_proper (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) (h : (lawOfProper c hc).OffDiagRegular) :
    ColorCov23.HasConullMasks (Fin k) :=
  (lawOfProper c hc).conullMasks_of_offDiagRegular h

/-- The masks give a Borel coloring proper on every unit pair in one Borel conull set. -/
theorem conullColoring_of_proper (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y) (h : (lawOfProper c hc).OffDiagRegular) :
    ColorCov23.HasConullColoring (Fin k) := by
  have : Nonempty (Fin k) := ⟨c 0⟩
  exact (conullMasks_of_proper c hc h).coloring

end Orbit18
