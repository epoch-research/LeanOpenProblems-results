import Submission.RootedGraph
import Submission.AnchoredGraph.Power
import Submission.AnchoredGraph.Incidence

/-!
# Anchored subdivisions of finite bipartite rooted graphs

All declarations are in `Erdos571Proof`. The principal public constructions are
`AnchoredGraph.Q J c k` and `AnchoredGraph.P F c k` (also `F.anchored c k`).

* `QVertex J c k = Bool ⊕ (V ⊕ (Subdivision.OrientedEdge J c × Fin (k-1)))`.
  The constructors `Q.anchor`, `Q.old`, and `Q.inner`, and the `Q.adj_*` lemmas
  give the exact adjacency cases. Both anchors are retained.
* `Anchor F c = {b : Bool // ∃ u : U, c (Sum.inr u) = b}`.
  `PRoot F c = R ⊕ Anchor F c` and
  `PNonroot F c k = U ⊕ (F.OrientedEdge c × Fin (k-1))`.
  The constructors are `P.root`, `P.anchor`, `P.old`, and `P.inner`;
  `P.oldVertex` includes either kind of old vertex. Anchors attach only to
  old nonroots. Unused anchors do not exist in the vertex type.
* `Q.edgePath` and `P.edgePath` give actual injective length-`k` paths in the
  sequence API. `vertex_one_cases` makes the absence of private vertices at
  length one explicit.
* `P.card_nonroots` and `P.edgeCount` prove the transformations
  `a' = a + (k-1)b` and `b' = a + kb`. `P.edgeEquiv` gives the underlying
  edge decomposition, not just an equality of cardinalities.
* `P.bicoloring`, `P.isBipartite`, `P.connected`, and `P.proper_roots` establish
  the structural properties. Independence is built into `P : RootedGraph`.
  `Subdivision.oldColor_of_even` and `oldColor_of_odd` describe both parities.
* `P.powerCopyToQ` is an explicit injective homomorphism and
  `P.power_isContained_Q` proves `(P F c k)^t ⊑ Q (F^t) (F.powerColoring c t) k`.
  There is no positive-power hypothesis: the result also holds at `t = 0`.
* `P.card_selected`, `P.incidentCount_eq`, and the `mem_incidentEdges_*` lemmas
  give exact local incidence formulas for a subsequent balancedness proof.

The construction vertex types inherit `Finite` from `Finite` input types and
(noncomputable) `Fintype` from `Fintype` input types, without requiring decidable adjacency.
The graph constructions themselves require neither finiteness nor connectedness.
Positive length is required only for connectedness and the terminal path-vertex
identity. At length zero the subdivision body is edgeless. `Q.connected` asks
that both old color classes occur, since `Q` deliberately keeps both anchors;
`P.connected` has no such condition because it trims unused anchors.

Balancedness is deliberately not asserted in this construction module.
-/

namespace Erdos571Proof

variable {R U : Type*}

/-- Dot-notation alias for the rooted anchored construction. -/
abbrev RootedGraph.anchored (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ) :=
  AnchoredGraph.P F c k

/-- Both exact count transformations in one theorem. -/
theorem AnchoredGraph.P.counts [Fintype R] [Fintype U]
    (F : RootedGraph R U) (c : F.Bicoloring) (k : ℕ) :
    Fintype.card (AnchoredGraph.PNonroot F c k) =
        Fintype.card U + (k - 1) * F.edgeCount ∧
      (F.anchored c k).edgeCount = Fintype.card U + k * F.edgeCount :=
  ⟨AnchoredGraph.P.card_nonroots F c k, AnchoredGraph.P.edgeCount F c k⟩

end Erdos571Proof
