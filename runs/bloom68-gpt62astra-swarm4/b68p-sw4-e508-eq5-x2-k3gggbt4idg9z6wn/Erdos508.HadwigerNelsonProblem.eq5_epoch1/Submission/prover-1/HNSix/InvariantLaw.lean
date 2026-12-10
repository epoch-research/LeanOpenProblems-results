import Submission.HNSix.InvariantLawStates
import Submission.HNSix.InvariantLawSpace

/-! From a completely arbitrary proper five-coloring of `ℂ`, construct a
regular Borel probability law supported on proper colorings and preserved by
pullback along each translation and each rotation. -/

namespace HNSix
open MeasureTheory

/-- There is no regularity assumption on `c`. The measure is defined on the
Borel σ-algebra of the full compact Hausdorff space of proper colorings. -/
theorem exists_invariant_law (c : ℂ → Hue)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) :
    ∃ μ : Measure ProperColoring, IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ a : ℂ, MeasurePreserving (ProperColoring.translate a) μ μ) ∧
      ∀ (u : ℂ) (hu : ‖u‖ = 1), MeasurePreserving (ProperColoring.rotate u hu) μ μ := by
  let R (u : {u : ℂ // ‖u‖ = 1}) := ProperColoring.rotate u.val u.property
  have ht : ∀ a b, Function.Commute (ProperColoring.translate a) (ProperColoring.translate b) := by
    intro a b ω
    apply Subtype.ext
    funext z
    simp only [ProperColoring.translate_apply, add_right_comm]
  have hr : ∀ u v, Function.Commute (R u) (R v) := by
    intro u v ω
    apply Subtype.ext
    funext z
    simp only [R, ProperColoring.rotate_apply, mul_left_comm]
  have hn : ∀ a u, ∃ a', ∀ ω, ProperColoring.translate a (R u ω) = R u (ProperColoring.translate a' ω) := by
    intro a u
    refine ⟨u.val * a, fun ω => ?_⟩
    apply Subtype.ext
    funext z
    simp only [R, ProperColoring.translate_apply, ProperColoring.rotate_apply, mul_add]
  obtain ⟨μ, hp, hreg, htrans, hrot⟩ :=
    InvariantLaw.exists_two_stage_law (X := ProperColoring) (⟨c, hc⟩ : ProperColoring) ProperColoring.translate R ht hr hn
  exact ⟨μ, hp, hreg, htrans, fun u hu => hrot ⟨u, hu⟩⟩

end HNSix
