import Submission.OrbitalMasks18
import Submission.OfPlaneSplit6

/-! Integration adapter for the analytic branch. `RadialNugget` is an input to the
implication, not a theorem about all proper colorings. -/

namespace Orbit20

open Orbit18
variable {k : ℕ}

/-- The radial Gram / singular-line implication expected by `Radial6.hnOfRadialNugget`,
specialized later to the Hilbert space of an orbit law. -/
def RadialNugget (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] : Prop :=
  ∀ (V : ℂ → H) (F : ℝ → ℝ), (∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x - y‖) →
    ∀ (ρ : Radial1.Rep ℝ H) (s : H),
      (∀ t : ℝ, F |t| = inner ℝ (ρ.op t s) s) →
      (∀ w : H, Continuous (fun t : ℝ => ρ.op t w) → inner ℝ s w = 0) →
      ∀ r : ℝ, 0 < r → F r = 0

/-- Compose the plane split with the radial nugget; no identity at the origin is asserted. -/
theorem offDiagRegular_of_radialNugget (L : Law k) (hn : RadialNugget L.H) : L.OffDiagRegular := by
  let π : Radial1.Rep ℂ L.H :=
    { op := fun z => (L.T z).toLinearIsometry
      zero_op := L.T_zero
      add_op := L.T_add }
  have hRT : ∀ a z w, L.R a (π.op z w) = π.op ((a : ℂ) * z) (L.R a w) := L.R_T
  intro v hv
  obtain ⟨F, hF, heq⟩ := Radial6.ofPlaneSplit π L.R hRT
    (Radial6.hnOfRadialNugget π L.R hRT hn) v hv
  exact ⟨fun z : ℂ => F ‖z‖, hF.comp continuous_norm, heq⟩

/-- No sample regularity is assumed of the proper coloring; the analytic hypothesis
is explicit and concerns its orbit-law Hilbert space. -/
theorem conullMasks_of_radialNugget (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, dist x y = 1 → c x ≠ c y)
    (hn : RadialNugget (lawOfProper c hc).H) : ColorCov23.HasConullMasks (Fin k) :=
  conullMasks_of_proper c hc (offDiagRegular_of_radialNugget (lawOfProper c hc) hn)

end Orbit20
