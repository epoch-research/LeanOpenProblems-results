import Submission.EG.SelectorSpokes

/-!
# Degree-capped incidence selection

Import this module for the `EG.Selector` API:

* `cappedHall_iff` characterizes `IsSelection` by all capped neighbor sums.
* `exists_robust_selection` accepts any quota `k` with `3*k ≤ s`;
  `exists_robust_selector` gives the explicit `s/8` neighbor lists, and
  `exists_robust_degree_subgraph` forgets orientation.
* `cappedHall_of_degrees` is the degree-only criterion for a palette;
  `exists_reserved_spokes` and `exists_two_spokes` reserve undirected-edge-disjoint
  spokes into two palettes.
-/
