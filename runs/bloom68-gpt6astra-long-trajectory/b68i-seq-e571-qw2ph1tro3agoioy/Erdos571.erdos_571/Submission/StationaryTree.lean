import FormalConjecturesUtil
import Submission.StationaryTreeExamples

/-!
# Complete stationary-tree upper-bound foundation

Main namespace: `Erdos571.StationaryTree`.

* `pi`, `transition`, `sum_transition`, `sum_pi`, `stationary`, `reversible`,
  `uniform_oriented_edge`, `walkKernel_le_inv`: the finite host Markov law.
* `weight`, `hom_weight_formula`, `sum_weight`, `sum_hom_weight`: the normalized
  root-free stationary homomorphism law of every finite Mathlib tree.
* `exists_growth`, `Growth.law_eq_weight`, `rootedLaw_root_independent`,
  `rootedLaw_formula`: realization by simple-walk growth from any root.
* `sum_weight_subtree_copy`, `sum_weight_induce`, `subtree_marginal`,
  `prob_subtree`: exact connected-subtree marginals, including singletons.
* `collision_pair_le_inv`, `collision_le_choose`, `injective_prob_ge`: collision
  control for all source coordinates, with unordered-pair constant.
* `weight_le_inv_card_pow`: the full-atom bound, **only for sources with at
  least one edge**. `Examples.singleton_counterexample` verifies the necessary
  exclusion in the positive-degree host K₁,₂.
* `injective_subtree_event_le`, `injective_subtree_event_lower`,
  `injective_tail_union_le`, `clean_tail_prob_ge`, `exists_clean_copy`: ordinary
  injective subtree tails, without independence or maximum-degree assumptions.
* `prob_mul_le_homEventCount`, `card_copies_ge`, `clean_count_ge`: actual counting
  consequences derived from the law, with no tree-count hypothesis.

The host is finite and nonempty, with all degrees positive. It need not be
connected, regular, or bipartite. Source graphs use `SimpleGraph.IsTree`;
connected subtree occurrences use ordinary `SimpleGraph.Copy` maps.

All probabilities are nonnegative real finite sums. The word "injective"
always means injectivity on **every** source vertex, not on a designated
subset. The tail bounds are unconditioned probabilities, not probabilities
renormalized after imposing injectivity.
-/
