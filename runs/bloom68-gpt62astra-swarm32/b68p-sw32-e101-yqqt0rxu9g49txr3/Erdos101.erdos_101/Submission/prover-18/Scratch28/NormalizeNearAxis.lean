import Submission.Scratch28.Normalize
import Submission.NearAxisBound

/-! Connect the ordinary coefficient-family estimate of `NearAxisBound` to the
normalized countersequence. The finite front end itself does not import that estimate. -/
namespace E101Normalize

/-- The witnesses from `axis_witness` meet the two-family incidence test, on the same sites. -/
theorem nearAxisBound : NearAxisBound := by
  intro δ hδ
  obtain ⟨N, ε₀, hpos, h⟩ := Erdos101.NearAxisGap.uniform_aperture_families hδ
  refine ⟨N, ε₀, hpos, ?_⟩
  intro n hn ε hε W
  exact h n hn W.P W.A W.B (ε := ε) hε W.cardA W.cardB W.boundA W.boundB
    (fun z hz => ⟨W.incidentA z hz, W.incidentB z hz⟩)

open E101SlopeChart E101SpecBridge E101Reframe E101FrontData Filter Asymptotics

/-- Negation of the Spec bound gives one fixed palette and a positive-density sequence.
This reduction does not exclude such a sequence. -/
theorem from_spec_negation
    (hneg : ¬ (fun n => (numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n : ℝ)^2)) :
    ∃ k > 0, ∃ q : Fin 4 → Fin (gridSize k + 1), ∃ δ > 0, ∃ D : ℕ → OrderedDual,
      ∀ n, n ≤ (D n).S.card ∧ δ*((D n).S.card : ℝ)^2 ≤ (D n).P.card ∧ QuantizedBands k q (D n) :=
  normalized_countersequence nearAxisBound hneg

end E101Normalize
