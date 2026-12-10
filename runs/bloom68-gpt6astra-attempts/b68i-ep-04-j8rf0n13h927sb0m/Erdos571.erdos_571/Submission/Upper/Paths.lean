import Submission.Upper.Paths.Packing
import Submission.Upper.Paths.Avoidance
import Submission.Upper.Paths.CommonNeighborhood

/-!
# Path and combinatorial foundations for the all-length two-anchor transfer

Public entry point for the elementary foundations of
`erdos571-research/long_anchor_transfer.md`. Everything is proved in Lean; no
extra axioms, assumed extraction principles, or changes to the problem
specification are used.

## Indexed finite paths (`Erdos571Proof.Paths`)

* `Path G k`: an injective `Fin (k+1) → V` with consecutive adjacency.
  `Walk G k` drops injectivity. Both have finite-host instances.
* `Path.start`, `finish`, `endpoints`, `prefix`, `suffix`, `segment`, `reverse`,
  `cons`, `snoc`, `tail`, `init`, `map`, `induce`.
* `Path.vertices`, `internal`, `card_vertices`, `card_internal`,
  `internal_reverse`, `disjoint_vertices_iff`.
* `PathFrom`, `PathFromTo` and their walk analogues have finite instances without
  requiring decidable adjacency or decidable equality of host vertices.

## Counting

* `card_pathFrom_le`, `card_walkFrom_le`: fixed-start bound `Δ^k`.
* `card_path_at_le`: a specified positive position and value, with fixed start,
  gives at most `Δ^(k-1)` paths.
* `card_extensions_le`, `card_extensions_finset_le`: a prescribed segment of
  length `b` at a prescribed position has at most `Δ^(k-b)` extensions.
* `card_pathFrom_ge`, `card_path_ge`: minimum-degree bounds `(d-k)^k` and
  `|V| (d-k)^k`, including zero-length and empty-host edge cases.
* `card_le_mul_split_images`, `card_filter_internal_le_sum`: prefix/suffix and
  internal-position counts for arbitrary (e.g. admissible) subfamilies.
* `card_meeting_set_le`: manuscript (1.1), including terminal intersections.

## Selection and packing

* `exists_disjoint_labels_distinct_keys`: generic selection losing at most
  `r B + C`, with pairwise disjoint labels and injective keys. This supports the
  middle-vertex labels and middle-endpoint keys of a fixed-anchor fibre.
* `exists_disjoint_internal_distinct_endpoints`: path-specialized form.
* `exists_internal_packing_hitting`, `exists_many_internal_disjoint`: the
  maximal-family hitting set and quantitative packing step of Lemma 4.
* `exists_path_avoiding`: internally disjoint alternatives avoid a smaller
  forbidden vertex set, when the endpoints are outside that set.

## Manuscript Lemmas 1 and 2

* `Density.exists_common_neighborhood`: the exact `(p/2)^M |Y|` bound for an
  arbitrary finite relation, selecting an `M`-element subset of distinct vertices.
* `card_walkFromTo_le_of_not_mem_layer`: the recursive first-crossing bound.
* `rootedTreeEmbedding_of_many_paths`: more than
  `ell (treeSize Q ell + 1) Δ^(ell-1)` simple paths from `z` into `Y` give a
  complete `Q`-ary rooted tree with all last-level vertices in `Y`.
* `RootedTreeEmbedding` uses bounded words (`TreeNode`) and append-one-letter
  adjacency. Its vertex map is globally injective, across different levels too.
* `rootedTreeEmbedding_of_many_paths_induced` and
  `rootedTreeEmbedding_avoiding_of_many_paths`: vertex-deleted variants, with
  explicit avoidance on return to the original graph.

All cardinal bounds use natural numbers and avoid division/rounding issues.
Regression examples and a full exported-namespace axiom audit are in
`Submission.Upper.Paths.Checks` (not imported here).
-/
