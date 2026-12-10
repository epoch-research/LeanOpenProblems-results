import Submission.Block
import Submission.Chunk
import Submission.Coarse
import Submission.Midpoint
import Submission.Peak
import Submission.Reflect
import Submission.Round

/-! # A bipartite graph without a pure-power asymptotic

The four-fold polarity examples and the upper bound fix the normalization at
`n * √n` under the pure-power hypothesis. Apply it to extremizers at the
midpoint orders. Stability extracts a near-linear split-Fano-free seed, in
contradiction to the power-of-two order obstruction at those orders.
-/
namespace E713
open SimpleGraph Filter Topology
open scoped Classical

private lemma realized (n : ℕ) : ∃ G : SimpleGraph (Fin n), H.Free G ∧
    G.edgeFinset.card = extremalNumber n H := by
  have hne : H ≠ ⊥ := H.edgeFinset_nonempty.mp <| Finset.card_pos.mp <|
    lt_of_lt_of_le (by decide : 0 < 2) two_le_H_edgeFinset_card
  obtain ⟨G, d, h⟩ := exists_isExtremal_free (V := Fin n) hne
  obtain rfl : d = fun x y => Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  refine ⟨G, h.prop, ?_⟩
  simpa only [Fintype.card_fin] using card_edgeFinset_of_isExtremal_free h

/-- No positive multiple of a real power is asymptotically equivalent to the
extremal number of the 735-vertex graph. -/
theorem not_pure {α c : ℝ} (hc : 0 < c) :
    ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n H735 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ α) := by
  intro heq
  have layouts : LayoutBound := layoutBound_of_ball_partner (ballBound_of_tail tailBound) partnerBound
  have limit := (pure_edgeLimit layouts trimBound hc heq).comp midpoint_tendsto
  choose G avoid attains using fun i => realized (midpoint i)
  have extremal : EdgeLimit midpoint G := by
    change Tendsto (fun i => ((G i).edgeFinset.card : ℝ) / size32 (midpoint i)) atTop (𝓝 1)
    simpa only [Function.comp_def, attains] using limit
  exact midpoint_no_seed (hasSeedSeq_of_layoutSeq reflectionBound midpoint_tendsto
    (hasLayoutSeq_of_edgeLimit layouts trimBound midpoint_tendsto G avoid extremal))

end E713
