import Submission.Proof.CliqueConstants
import Submission.Proof.CliqueClusters
import Submission.Proof.CliqueReduction
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# General finite clique removal

This proof works on arbitrary simple graphs. The produced reduced graph is a
spanning graph on the ORIGINAL vertex type. Small finite orders are handled by
the first term of the explicit constant, not discarded by an asymptotic premise.
-/
set_option maxHeartbeats 0

open Finset Fintype
namespace SimpleGraph

open CliqueRemoval

variable {α : Type*} [DecidableEq α] [Fintype α] (G : SimpleGraph α)
  [DecidableRel G.Adj]

/-- **General finite clique removal lemma.** Fewer than `δ |α|^n` unordered
`n`-cliques permit deletion of at most `ε |α|²` actual edges. No vertex is
removed. `δ = cliqueRemovalBound n ε` is positive for every positive `ε`.

The strict-premise version is valid even for `n = 0, 1` (where the relevant
premises are vacuous); the intended application is `n ≥ 2`. -/
theorem clique_removal {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hG : (#(G.cliqueFinset n) : ℝ) < cliqueRemovalBound n ε * (card α : ℝ) ^ n) :
    ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
      G'.CliqueFree n ∧ (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (card α : ℝ) ^ 2 := by
  classical
  by_cases hsmall : card α ≤ minParts ε
  · have hlt : (#(G.cliqueFinset n) : ℝ) < 1 := by
      have hδ0 := (cliqueRemovalBound_pos n hε).le
      calc
        _ < cliqueRemovalBound n ε * (card α : ℝ) ^ n := hG
        _ ≤ cliqueRemovalBound n ε * (minParts ε : ℝ) ^ n := by gcongr
        _ < 1 := cliqueRemovalBound_mul_minParts_pow_lt n hε
    have hz : #(G.cliqueFinset n) = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hlt)
    refine ⟨G, le_rfl, inferInstance, cliqueFinset_eq_empty_iff.1 (card_eq_zero.1 hz), ?_⟩
    simpa using mul_nonneg hε.le (sq_nonneg (card α : ℝ))
  have hlarge : minParts ε ≤ card α := (lt_of_not_ge hsmall).le
  let : Nonempty α := Fintype.card_pos_iff.1 ((minParts_pos hε).trans_le hlarge)
  have hacc := accuracy_pos hε
  have hρ := regularityParameter_pos n hε
  have hq : 0 < accuracy ε / 8 := by positivity
  have hq1 : accuracy ε / 8 ≤ 1 := by linarith [accuracy_le_one ε]
  obtain ⟨P, hPeq, hPl, hPM, hPreg⟩ := szemeredi_regularity G hρ hlarge
  let G' := G.regularityReduced P (regularityParameter n ε) (accuracy ε / 4)
  have hsub : G' ≤ G := regularityReduced_le
  have hfree : G'.CliqueFree n := by
    intro C hC
    have hcount := regularityReduced_clique_count hq hq1 hρ
      (regularityParameter_budget n ε) (density_cutoff n ε) hPeq hPM hC
    apply hG.not_ge
    apply le_trans _ hcount
    calc
      _ ≤ (cliqueCountingFactor (accuracy ε / 8) n /
          (2 * (maxParts n ε : ℝ)) ^ n) * (card α : ℝ) ^ n := by
        exact mul_le_mul_of_nonneg_right (cliqueRemovalBound_le n ε) (by positivity)
      _ = cliqueCountingFactor (accuracy ε / 8) n *
          ((card α : ℝ) / (2 * (maxParts n ε : ℝ))) ^ n := by rw [div_pow]; ring
  have hcost := regularityReduced_edges_card_lt hacc hρ (regularityParameter_le n ε)
    hPeq hPreg ((le_minParts ε).trans (Nat.cast_le.2 hPl))
  refine ⟨G', hsub, inferInstance, hfree, ?_⟩
  rw [cast_card_sdiff (edgeFinset_mono hsub)]
  exact hcost.le.trans (mul_le_mul_of_nonneg_right (accuracy_le ε) (sq_nonneg _))

/-- The same result as a literal finite set of deleted original edges.
`deleteEdges` retains the entire original vertex type, including isolated
vertices. The budget is the cardinality of a union, not a multiplicity sum. -/
theorem clique_removal_deleteEdges {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hG : (#(G.cliqueFinset n) : ℝ) < cliqueRemovalBound n ε * (card α : ℝ) ^ n) :
    ∃ D : Finset (Sym2 α), D ⊆ G.edgeFinset ∧ (G.deleteEdges D).CliqueFree n ∧
      (#D : ℝ) ≤ ε * (card α : ℝ) ^ 2 := by
  obtain ⟨G', hsub, hdec, hfree, hcost⟩ := G.clique_removal hε hG
  let := hdec
  refine ⟨G.edgeFinset \ G'.edgeFinset, sdiff_subset, ?_, hcost⟩
  simpa only [coe_sdiff, coe_edgeFinset, deleteEdges_sdiff_eq_of_le hsub] using hfree

/-- A non-strict hypothesis, including an actually satisfiable empty-vertex
case. The factor `1/2` buys the strict inequality when the vertex type is
nonempty. Every order `n ≥ 2` is allowed. -/
theorem clique_removal_le {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hG : (#(G.cliqueFinset n) : ℝ) ≤ (cliqueRemovalBound n ε / 2) * (card α : ℝ) ^ n) :
    ∃ D : Finset (Sym2 α), D ⊆ G.edgeFinset ∧ (G.deleteEdges D).CliqueFree n ∧
      (#D : ℝ) ≤ ε * (card α : ℝ) ^ 2 := by
  classical
  cases isEmpty_or_nonempty α
  · refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simpa using (cliqueFree_of_card_lt (G := G)
        (show card α < n by simp only [Fintype.card_eq_zero]; omega))
    · simp
  · apply G.clique_removal_deleteEdges hε
    apply hG.trans_lt
    have hδ := cliqueRemovalBound_pos n hε
    have hN : 0 < (card α : ℝ) ^ n := by positivity
    nlinarith

end SimpleGraph
