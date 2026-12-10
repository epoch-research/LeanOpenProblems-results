import Submission.Rooted.Construction

/-!
# Rooted graph components for Erdős 571

This umbrella module exports the finite rooted-graph framework, clean powers,
the subdivision/apex operation Ψ, its integral incident-balance proof, and the
explicit transfer Ψ_(m+1)(F)^t ⊑ A_(m+1)(F^t).

## Main API (namespace `Erdos571.Rooted`)

* `Graph`: finite root/nonroot/edge types and simple endpoint data; roots independent.
* `Graph.Admissible`: nonempty roots and nonroots, connectedness and bipartiteness.
* `Graph.Balanced`: incident-edge balance for all selected nonroot sets.
* `Graph.power`: share roots, copy nonroots; exact counts and positive-power connectedness.
* `Graph.psi c m`: Ψ at path length `m+1`; exact counts, explicit parity colouring,
  used-apex connectedness, and `Graph.psi_balanced`.
* `Graph.augmentedGraph`: the two-apex augmentation with every old core vertex attached.
* `Graph.psiPowerCopy`: explicit inclusion of the clean Ψ-power in the augmentation.
* `rootedEdge`: balanced admissible base; its powers are stars with a linear extremal bound.
* `Graph.finGraph`, `Graph.finIso`, `Graph.finite_bipartite_power`: exact `Fin` relabeling.
* `Graph.balanced_iff_vertexFinset`, `Graph.balanced_iff_edgeFinset`: standard-graph interfaces.
* `Graph.density`, `Graph.psi_density`, `Graph.psi_exponent`: rational arithmetic interfaces.
* `BalancedModel.ofWord`: iterate actual constructions while retaining all invariants.

All theorems in these files are proved.  They do not assert the rich-tree/regularization
upper estimate, the random-algebraic lower bound, or exhaustion of rational densities
by operation words; these are separate components of the whole Erdős 571 argument.
-/
