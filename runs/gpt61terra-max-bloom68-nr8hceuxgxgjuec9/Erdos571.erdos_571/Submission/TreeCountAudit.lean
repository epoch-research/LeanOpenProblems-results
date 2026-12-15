import Submission.TreeCountExamples

/-! Axiom and statement audit for the reusable counting and finite-family
extremal theorems.  In particular, no theorem here imports `Submission.Spec`.
-/

#check @E571TreeCount.card_copies_ge
#check @E571TreeCount.card_copies_ge_edges
#check @E571TreeCount.labelledCopyCount_ge
#check @E571TreeCount.min_degree_root_fibre_bound
#check @E571TreeCount.graph_power_iff_contains_family
#check @E571TreeCount.graphDistinctExtremalNumber_le_nthRoot
#check @E571TreeCount.graphDistinctExtremalNumber_isBigO
#check @E571TreeCount.canonical_graphDistinctExtremalNumber_isBigO_of_pos

#print axioms E571TreeCount.card_copies_eq_labelledCopyCount
#print axioms E571TreeCount.card_copies_ge
#print axioms E571TreeCount.card_copies_ge_edges
#print axioms E571TreeCount.labelledCopyCount_ge
#print axioms E571TreeCount.card_copies_le_root_fibres
#print axioms E571TreeCount.min_degree_root_fibre_bound
#print axioms E571TreeCount.overlapUnionFamily_finite
#print axioms E571TreeCount.graphDistinctFamily_finite
#print axioms E571TreeCount.graphSignature_eq_iff_toSubgraph_eq
#print axioms E571TreeCount.graph_power_iff_contains_family
#print axioms E571TreeCount.graphDistinctExtremalNumber_le_nthRoot
#print axioms E571TreeCount.graphDistinctExtremalNumber_isBigO
#print axioms E571TreeCount.canonical_min_degree_root_fibre_bound
#print axioms E571TreeCount.canonical_graphDistinctExtremalNumber_isBigO_of_pos
#print axioms E571TreeCount.path_three_copies_in_complete_five
#print axioms E571TreeCount.singleton_tree_card_copies
#print axioms E571TreeCount.tree_copies_empty_host
#print axioms E571TreeCount.triangle_contains_two_path_union
