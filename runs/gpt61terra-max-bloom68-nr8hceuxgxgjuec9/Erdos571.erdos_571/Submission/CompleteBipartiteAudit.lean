import Submission.CompleteBipartite

/-!
# Complete-bipartite theorem: examples and axiom audit

These tests cover the extreme zero-copy power, several rational exponents,
the literal finite-labelled witness, the general upper bound, the rooted
star construction, and the final single-graph and infinite-family results.
The specification file is not imported.
-/

open Filter SimpleGraph
open E571CompleteBipartiteUpper E571CompleteBipartiteStar E571CompleteBipartite

example : exponent 2 = (3 : ℚ)/2 := by norm_num [exponent]
example : exponent 3 = (5 : ℚ)/3 := by norm_num [exponent]
example : exponent 4 = (7 : ℚ)/4 := by norm_num [exponent]
example : (Star 0).IsTree := star_isTree 0
example : Nonempty (E571RootedPower.graph (Star 0) (nonroots 0) 0 ≃g KFin 0 0) :=
  ⟨powerFinIso 0 0⟩
example (p : ℕ) : Nonempty (E571RootedPower.graph (Star 4) (nonroots 4) p ≃g KFin 4 p) :=
  ⟨powerFinIso 4 p⟩

/-- The general upper bound also handles an empty second part. -/
example (n : ℕ) : (SimpleGraph.extremalNumber n (K 2 0) : ℝ) ≤
    4 * (n : ℝ)^((3 : ℝ)/2) := by
  have h := extremalNumber_le_rpow 2 0 (by decide) n
  norm_num at h ⊢
  exact h

example : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
    Asymptotics.IsTheta atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ)^(((7 : ℚ)/4 : ℚ) : ℝ)) := by
  have h := erdos571_exponent 4 (by decide)
  norm_num at h ⊢
  exact h

#print axioms E571CompleteBipartiteUpper.card_diagonal_le
#print axioms E571CompleteBipartiteUpper.card_repeated_le
#print axioms E571CompleteBipartiteUpper.common_neighbors_le
#print axioms E571CompleteBipartiteUpper.sum_commonNeighbors_eq_sum_degree_pow
#print axioms E571CompleteBipartiteUpper.sum_degree_pow_le_succ
#print axioms E571CompleteBipartiteUpper.edges_pow_le_succ
#print axioms E571CompleteBipartiteUpper.edges_pow_le
#print axioms E571CompleteBipartiteUpper.extremalNumber_le_rpow
#print axioms E571CompleteBipartiteUpper.extremalNumber_isBigO
#print axioms E571CompleteBipartiteStar.roots_independent
#print axioms E571CompleteBipartiteStar.star_isTree
#print axioms E571CompleteBipartiteStar.root_degree_one
#print axioms E571CompleteBipartiteStar.star_edge_count
#print axioms E571CompleteBipartiteStar.balanced
#print axioms E571CompleteBipartiteStar.powerIso
#print axioms E571CompleteBipartiteStar.rooted_star_integral_lower
#print axioms E571CompleteBipartite.powerFinIso
#print axioms E571CompleteBipartite.integral_lower_all_large_p
#print axioms E571CompleteBipartite.theta_all_large_p
#print axioms E571CompleteBipartite.rational_theta_all_large_p
#print axioms E571CompleteBipartite.fin_labeled_cases_all_large_p
#print axioms E571CompleteBipartite.explicit_single_graph
#print axioms E571CompleteBipartite.erdos571_exponent
#print axioms E571CompleteBipartite.erdos571_exponent_integer
#print axioms E571CompleteBipartite.infinite_exponents
#print axioms E571CompleteBipartite.infinitely_many_erdos571_cases
