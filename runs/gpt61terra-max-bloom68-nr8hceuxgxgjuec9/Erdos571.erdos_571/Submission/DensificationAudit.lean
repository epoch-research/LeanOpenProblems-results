import Submission.DensificationExamples
import Submission.DensificationBoundary

/-!
# Densification theorem and dependency audit

The declarations printed below include the graph construction, the local
counting argument, the one-step and iterated upper transfers, the rooted
balance and lower transfer, an explicit `Fin`-labelled application, and the
counterexample beyond the stated parameter range.  Their dependency lists
are intended to contain only Lean's standard classical logical axioms.
-/

#print axioms E571Densification.graph
#print axioms E571Densification.graph_bipartite
#print axioms E571Densification.stepIso
#print axioms E571DensificationCounting.walks₂_sq_le
#print axioms E571DensificationCounting.min_degree_le_of_local_density
#print axioms E571DensificationRectangular.block_bound_large
#print axioms E571Densification.densification_contained_of_patch_copy
#print axioms E571Densification.patch_free
#print axioms E571Densification.local_density_of_free
#print axioms E571Densification.min_degree_rpow_le
#print axioms E571Densification.edges_le
#print axioms E571Densification.extremalNumber_isBigO
#print axioms E571Densification.extremalNumber_isBigO_rational
#print axioms E571Densification.extremalNumber_isBigO_t
#print axioms E571Densification.extremalNumber_isBigO_t_rational
#print axioms E571Densification.exists_bipartite_densification_upper_t_rational
#print axioms E571Densification.incidentEdges_reduced_card
#print axioms E571Densification.reduced_balanced
#print axioms E571Densification.reduced_power_extremal_lower
#print axioms E571Densification.reducedPowerCopy
#print axioms E571Densification.reducedPower_upper_rational
#print axioms E571Densification.reduced_power_lower_all_large
#print axioms E571Densification.balanced_rootedPower_transfer
#print axioms E571Densification.relabel_fin_theta
#print axioms E571Densification.balanced_rootedPower_transfer_fin
#print axioms E571DensificationExamples.path_three_fin_exact_all_large
#print axioms E571DensificationExamples.path_three_attains_rational
#print axioms E571DensificationExamples.eight_fifths_rational
#print axioms E571DensificationBoundary.alpha_gt_one_counterexample
#print axioms E571RootedPower.balanced_family_and_power_extremal_lower_exists_degree
#print axioms E571ThetaFamilyThreeUpper.theta_three_upper
#print axioms E571SquareLower.rpow_three_halves_isBigO
