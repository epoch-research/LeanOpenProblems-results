import Submission.Construction.Consequences

/-!
# Rooted graph constructions for Erdős problem 571

This is the public entry point. All declarations are in `Erdos571Proof`, and only
`Submission.Basic` and standard library results are used (not `Submission.Spec`).

## Input convention

For `G : SimpleGraph V` and `[Fintype V]`, supply a proper colouring
`c : G.Coloring (Fin 2)`. It can be obtained from `G.IsBipartite`, or made with
`SimpleGraph.Coloring.mk`. Old edges are indexed once, as `OrientedEdge G c`, from
colour zero to colour one. All the results allow cyclic old graphs.

## Public constructions

* `Bm G c m : SimpleGraph (BmVertex G c m)` retains both anchors and joins them to
  all vertices of their respective old colour classes.
* `Am G c R m : SimpleGraph (AmVertex G c R m)` joins anchors only to old nonroots
  and omits unused new anchors. `AmRoots G c R m` consists of all old roots and
  all retained anchors.
* Vertices have disjoint tags `oldVertex v`, `innerVertex e j`, `anchorVertex a`.
  The replacement path has `m - 1` internal vertices, indexed by `Fin (m - 1)`.
  Its vertices are `pathVertex e i`, with `i : Fin ((m - 1) + 2)`.
  Consecutive pairs are indexed by `Fin ((m - 1) + 1)`.
* Length-`m` statements assume `1 ≤ m`. At zero the definitions use the harmless
  length-one convention; all closure statements still hold.

## Main theorems

* `Bm_isBipartite`, `Am_isBipartite`, `BmColoring`, `AmColoring`.
* `Am_connected`, `Am_roots_nonempty`, `Am_roots_independent`.
* `Bm_connected` assumes old connectedness and an old edge. This is necessary:
  retaining both anchors for a singleton old graph leaves one isolated anchor.
* `Am_nonrootCount` gives `a + (m - 1)b`; `Am_edgeCount` gives `a + mb` for `m ≥ 1`.
* `Am_rootBalanced` preserves the shared division-free balance predicate. It needs
  only input balance, and is stronger than the positive-density version.
* `Am_power_copy` and `Am_power_isContained` give the injective ordinary containment
  `Am(F,R)^p ⊑ Bm(F^p)` for `p > 0` and independent old roots.
* `Am_rooted_closure` packages connectedness, bipartiteness, nonempty independent
  roots, balance, positive nonroot count and density at least one.
* `Bm_adj_iff`, `Am_adj_iff`, `Bm_path_adj`, `Am_path_adj`, `Bm_spoke_adj`,
  `Am_spoke_adj` expose the complete adjacency interface.

The imported power API includes `rootedPower_isBipartite`, `rootedPower_connected`,
`rootedPower_edgeCount`, `rootedPower_nonrootCount`, and `rootedPower_roots_independent`.
All constructions are ordinary loopless simple graphs; edge-label injectivity is proved
by `anchored_edge_injective` and private-path injectivity by `pathVertex_injective`.
-/
