import Submission.RootedPowerLower
import Submission.RootedPowerExamples

/-!
# Kernel/axiom audit

No declaration in these files imports `Submission.Spec`.  The audits below
cover the construction, the actual Copy-based fibre bound, graph-distinct
family membership, extremal monotonicity, isolated padding, the explicit
all-orders dense transfer, and the bridge to the existing finite-field
construction.  Expected logical axioms are only mathlib's standard
`propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms E571RootedPower.root_card
#print axioms E571RootedPower.vertex_card
#print axioms E571RootedPower.vertexCopy
#print axioms E571RootedPower.graph
#print axioms E571RootedPower.tupleCopies
#print axioms E571RootedPower.orderedTupleCopies
#print axioms E571RootedPower.vertexCopy_eq_iff
#print axioms E571RootedPower.nonroot_cross_nonadj
#print axioms E571RootedPower.canonicalCopy
#print axioms E571RootedPower.graph_bipartite
#print axioms E571RootedPower.graph_no_isolated
#print axioms E571RootedPower.tupleCopies_card_eq_rootedCopies
#print axioms E571RootedPower.card_tupleCopies_ge_of_power_copy
#print axioms E571RootedPower.graph_free_of_tupleCopies_lt
#print axioms E571RootedPower.graph_free_of_orderedTupleCopies_lt
#print axioms E571RootedPower.hasRootedPower_of_graph_copy
#print axioms E571RootedPower.graph_free_of_rootedCopies_le
#print axioms E571RootedPower.canonicalCopy_subgraph_injective
#print axioms E571RootedPower.tupleSubgraphCopies
#print axioms E571RootedPower.orderedTupleSubgraphCopies
#print axioms E571RootedPower.card_tupleSubgraphCopies_ge_of_power_copy
#print axioms E571RootedPower.graph_free_of_tupleSubgraphCopies_lt
#print axioms E571RootedPower.graph_free_of_orderedTupleSubgraphCopies_lt
#print axioms E571RootedPower.packed_mem_graphDistinctFamily
#print axioms E571RootedPower.packed_bipartite
#print axioms E571RootedPower.extremalNumber_power_eq_packed
#print axioms E571RootedPower.exists_graphDistinctFamily_iso
#print axioms E571RootedPower.graph_free_of_graphDistinctFamily_free
#print axioms E571RootedPower.card_edges_le_extremalNumber_of_family_free
#print axioms E571RootedPower.graphDistinctExtremalNumber_le_power
#print axioms E571RootedPower.overlapExtremalNumber_le_power
#print axioms E571RootedPower.unpadCopy
#print axioms E571RootedPower.free_map_iff
#print axioms E571RootedPower.padEmbedding
#print axioms E571RootedPower.padGraph
#print axioms E571RootedPower.padGraph_outside_isolated
#print axioms E571RootedPower.padGraph_edges
#print axioms E571RootedPower.padGraph_bipartite
#print axioms E571RootedPower.tupleCopies_map_le_of_nonempty
#print axioms E571RootedPower.tupleCopies_map_lt
#print axioms E571RootedPower.padGraph_graphDistinctFamily_free
#print axioms E571RootedPower.padGraph_power_free_iff
#print axioms E571RootedPower.padGraph_rootedCopy_properties
#print axioms E571RootedPower.dense_all_n_from_comparable_seeds
#print axioms E571RootedPower.dense_family_all_n_from_comparable_seeds
#print axioms E571RootedPower.dense_family_all_n_from_indexed_seeds
#print axioms E571RootedPower.isolated_forbidden_padding_counterexample
#print axioms E571RootedPower.graph_eq_standardPowerGraph
#print axioms E571RootedPower.balanced_dense_graphDistinctFamily_all_n
#print axioms E571RootedPower.balanced_dense_family_and_power_all_n
#print axioms E571RootedPower.balanced_family_and_power_extremal_lower
#print axioms E571RootedPower.balanced_family_and_power_extremal_lower_exists_degree
#print axioms E571RootedPower.balanced_finite_bipartite_power_lower
#print axioms E571RootedPowerExamples.allRoots_bound_does_not_forbid_power
#print axioms E571RootedPowerExamples.three_edge_star_vertex_count
#print axioms E571RootedPowerExamples.power_free_but_not_graphDistinctFamily_free
