import Submission.Rooted.Interop

/-!
# A closed class of balanced rooted bipartite constructions

`BalancedModel` packages all invariants required by both upper and lower transfer
arguments.  It has an actual base object and an actual Ψ operation, not target
hypotheses standing in for the constructions.  `ofWord` evaluates any finite word
of subdivision/apex operations, and `ofWord_density` identifies its rational density.
The separate number-theoretic assertion that these words exhaust rational densities
is not assumed or claimed here.
-/

namespace Erdos571.Rooted

/-- The nondegenerate connected bipartite balanced class, with a chosen bipartition. -/
structure BalancedModel where
  graph : Graph
  coloring : graph.Bicoloring
  admissible : graph.Admissible
  balanced : graph.Balanced

namespace BalancedModel

/-- The actual rooted-edge base. -/
def edge : BalancedModel where
  graph := rootedEdge
  coloring := rootedEdgeColoring
  admissible := rootedEdge_admissible
  balanced := rootedEdge_balanced

/-- The closed operation Ψ_(m+1). -/
noncomputable def psi (F : BalancedModel) (m : ℕ) : BalancedModel where
  graph := F.graph.psi F.coloring m
  coloring := F.graph.psiColoring F.coloring m
  admissible := F.graph.psi_admissible F.coloring m F.admissible
  balanced := F.graph.psi_balanced F.coloring m F.balanced

@[simp] theorem psi_density (F : BalancedModel) (m : ℕ) :
    (F.psi m).graph.density =
      (1 + (m + 1) * F.graph.density) / (1 + m * F.graph.density) :=
  F.graph.psi_density F.coloring m (F.graph.a_pos F.admissible.nonroots_nonempty)

/-- Evaluate the tail first, then apply Ψ for the head entry.  Entry `m` means
path length `m+1`, so the entry `0` is densification. -/
noncomputable def ofWord : List ℕ → BalancedModel
  | [] => edge
  | m :: w => (ofWord w).psi m

/-- The exact rational recursion followed by the rooted construction. -/
def wordDensity : List ℕ → ℚ
  | [] => 1
  | m :: w => (1 + (m + 1) * wordDensity w) / (1 + m * wordDensity w)

theorem ofWord_density (w : List ℕ) : (ofWord w).graph.density = wordDensity w := by
  induction w with
  | nil => exact rootedEdge_density
  | cons m w ih =>
    rw [ofWord, psi_density, ih]
    rfl

theorem wordDensity_ge_one (w : List ℕ) : 1 ≤ wordDensity w := by
  rw [← ofWord_density]
  exact (ofWord w).graph.density_ge_one (ofWord w).admissible

/-- Every fixed clean power of every generated construction is a finite bipartite
graph, available on an exact `Fin` vertex type.  Positive powers are connected by
`connected_powers` below. -/
theorem finite_bipartite_powers (F : BalancedModel) (t : ℕ) :
    ∃ G : SimpleGraph (Fin (F.graph.r + t * F.graph.a)), G.IsBipartite ∧
      Nonempty ((F.graph.power t).toSimpleGraph ≃g G) :=
  F.graph.finite_bipartite_power t F.admissible.bipartite

theorem connected_powers (F : BalancedModel) (t : ℕ) (ht : 0 < t) :
    (F.graph.power t).toSimpleGraph.Connected :=
  F.graph.power_connected t ht F.admissible.roots_nonempty F.admissible.connected

end BalancedModel
end Erdos571.Rooted
