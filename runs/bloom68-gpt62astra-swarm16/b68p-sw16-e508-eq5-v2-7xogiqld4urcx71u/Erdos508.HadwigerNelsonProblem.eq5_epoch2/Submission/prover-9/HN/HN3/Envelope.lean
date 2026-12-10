import Submission.HN.HN3.SupportOpen
import Submission.HN.HNTemp.EndgameInput3

/-! # Post-nullity regularization and open-domain coloring for a binary rim

Given nullity of the mixed support, the angular masks can be regularized without
changing them a.e. and the *same* displacement domain of these regularized open signs
has a measurable three-coloring proper on every edge. -/

namespace HN3
open MeasureTheory HNRibbon

variable [MeasurableSpace Circle] [BorelSpace Circle]
variable {μ : Measure Circle} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
variable {b : Circle → Bool} {c : ℂ → Fin 5} {hue : Bool → Fin 5}
variable {g : Bool → Circle → ℝ} {x : ℂ}

/-- Exact tuple for the circle-ribbon endgame, on displacement coordinates centered at `x`. -/
theorem exists_envelope (H : R16Mask.BinaryRim μ g c hue x b)
    (hinj : Function.Injective hue) (hc : AEMeasurable c volume)
    (hp : ∀ z w : ℂ, ‖z - w‖ = 1 → c z ≠ c w)
    (hnull : μ ((μ.restrict {u | b u = true}).support ∩
                 (μ.restrict {u | b u = false}).support) = 0) :
    ∃ U V : Set Circle, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ Dense (U ∪ V) ∧ (U ∪ V)ᶜ ⊆ closure U ∩ closure V ∧
      Swaps rot60 U V ∧ ∃ d : ℂ → Fin 3, AEMeasurable d volume ∧
        HN15.UnitProperOn d (oppositeSums U V) := by
  obtain ⟨S⟩ := exists_openSigns H.measurable H.flip hnull
  refine ⟨S.U, S.V, S.openU, S.openV, S.nonemptyU, S.nonemptyV, S.disjoint, S.dense,
    S.boundary, ⟨S.left, S.right⟩, ?_⟩
  exact HNTemp.EndgameInput3.exists_ribbon_color H hinj hc
    (fun z w h ↦ hp z w ((dist_eq_norm z w).symm.trans h))
    S.openU S.openV S.aeU S.aeV

omit [BorelSpace Circle] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
/-- The exact conull-domain input for the finite `H9` boundary-null obstruction.
This step does not regularize the sign or assume any purity. -/
theorem exists_initial_conull (H : R16Mask.BinaryRim μ g c hue x b)
    (hinj : Function.Injective hue) (hc : AEMeasurable c volume)
    (hp : ∀ z w : ℂ, ‖z - w‖ = 1 → c z ≠ c w) :
    ∃ N : Set ℂ, volume N = 0 ∧ ∃ d : ℂ → Fin 3,
      ∀ z ∈ R16Mask.oppositeSums b \ N, ∀ w ∈ R16Mask.oppositeSums b \ N,
        dist z w = 1 → d z ≠ d w := by
  obtain ⟨N, _, d, _, hN, _, _, _, hprop⟩ := H.conull_threeColor hinj hc
    (fun z w h ↦ hp z w ((dist_eq_norm z w).symm.trans h))
  exact ⟨N, hN, d, hprop⟩
end HN3
