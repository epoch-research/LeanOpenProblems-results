import Submission.UniversalSubdivisionPowerCounting
import Submission.UniversalSubdivisionSeedStrict

/-!
# Concrete test and kernel dependency audit

The example checks the exact `(19,30)` counts for the operation list
`[2,3]` on the endpoint-rooted 3-edge path.  No upper estimate is inferred.
-/

open E571UniversalSubdivision E571UniversalOrbitArithmetic
open scoped Classical
open Filter Asymptotics

/-- The actual two-step graph in the note exists with its displayed counts. -/
theorem realization_41_30_counts : Nonempty (Realization 19 30) := by
  have h := realize_counts 3 (by omega) [2,3] (by simp)
  simpa [counts] using h

/-- Its `p`-fold disjoint power has exactly `30p` edges, for every `p`. -/
theorem realization_41_30_power_edge_count :
    ∃ R : Realization 19 30, ∀ p : ℕ,
      (E571RootedPower.graph R.F R.U p).edgeFinset.card = 30*p := by
  obtain ⟨R⟩ := realization_41_30_counts
  refine ⟨R, ?_⟩
  intro p
  have h := power_edge_card R.F R.c R.U p R.rootCover R.proper
  simpa [R.edgeCount, Nat.mul_comm] using h

/-- The very same explicitly iterated graph is strictly balanced and has
both the `30p` edge count and the lower exponent `41/30` for large fixed
powers.  No corresponding upper estimate is asserted. -/
theorem realization_41_30_strict_lower :
    ∃ R : Realization 19 30, E571UniversalOrbitSlack.StrictBalanced R.F R.U ∧
      ∃ P : ℕ, 0 < P ∧ ∀ p ≥ P,
        (E571RootedPower.graph R.F R.U p).IsBipartite ∧
        (E571RootedPower.graph R.F R.U p).edgeFinset.card = 30*p ∧
        (fun n : ℕ => (n : ℝ) ^ ((41 : ℝ)/30)) =O[atTop]
          (fun n : ℕ => (SimpleGraph.extremalNumber n (E571RootedPower.graph R.F R.U p) : ℝ)) := by
  have h := strictly_realize_counts 3 (by omega) [2,3] (by simp)
  have h' : ∃ R : Realization 19 30, E571UniversalOrbitSlack.StrictBalanced R.F R.U := by
    simpa [counts] using h
  obtain ⟨R,hstrict⟩ := h'
  have hsize : R.U.card < 2*30 := by rw [R.nonrootCount]; norm_num
  obtain ⟨P,hP,hbound⟩ := E571UniversalOrbitLowerBridge.rpow_lower_all_large R.F R.U 30
    R.balanced R.edgeCount (by decide) hsize R.nonroot R.no_isolated R.bipartite
  have hexp : (2 : ℝ) - (R.U.card : ℝ)/30 = (41 : ℝ)/30 := by
    rw [R.nonrootCount]
    norm_num
  refine ⟨R,hstrict,P,hP,?_⟩
  intro p hp
  have he := power_edge_card R.F R.c R.U p R.rootCover R.proper
  refine ⟨E571RootedPower.graph_bipartite R.F R.U p R.bipartite, ?_, ?_⟩
  · simpa [R.edgeCount, Nat.mul_comm] using he
  · have h := hbound p hp
    rw [R.nonrootCount] at h
    norm_num at h ⊢
    exact h

#print axioms E571UniversalSubdivision.card_edge
#print axioms E571UniversalSubdivision.nonroots_card
#print axioms E571UniversalSubdivision.edge_card
#print axioms E571UniversalSubdivision.Q_counts
#print axioms E571UniversalSubdivision.pathCopy
#print axioms E571UniversalSubdivision.Q_bipartite
#print axioms E571UniversalSubdivision.J_bipartite
#print axioms E571UniversalSubdivision.Q_connected
#print axioms E571UniversalSubdivision.Q_rootCover
#print axioms E571UniversalSubdivision.edgeLift_injective
#print axioms E571UniversalSubdivision.edgeLift_surjective
#print axioms E571UniversalSubdivision.power_edge_card
#print axioms E571UniversalSubdivision.QPowerCopyJPower
#print axioms E571UniversalSubdivision.QPower_extremal_le_JPower
#print axioms E571UniversalSubdivisionPath.selectedSegments_card_le_of_missing
#print axioms E571UniversalSubdivisionPath.path_slack_lower
#print axioms E571UniversalSubdivision.selection_card
#print axioms E571UniversalSubdivision.internal_card
#print axioms E571UniversalSubdivision.slack_ge_old
#print axioms E571UniversalSubdivision.Q_balanced
#print axioms E571UniversalSubdivision.Q_slack_minimum
#print axioms E571UniversalSubdivision.Q_slack_unique_minimum
#print axioms E571UniversalSubdivision.Q_balanced_iff
#print axioms E571UniversalSubdivision.Q_strictBalanced_iff
#print axioms E571UniversalSubdivision.realize_counts
#print axioms E571UniversalSubdivision.rational_realization
#print axioms E571UniversalSubdivision.universal_rational_power_lower
#print axioms realization_41_30_counts
#print axioms realization_41_30_power_edge_count

#print axioms E571UniversalSubdivision.path_strictBalanced
#print axioms E571UniversalSubdivision.strictly_realize_counts
#print axioms E571UniversalSubdivision.rational_strict_realization
#print axioms E571UniversalSubdivision.universal_rational_strict_power_lower
#print axioms realization_41_30_strict_lower
