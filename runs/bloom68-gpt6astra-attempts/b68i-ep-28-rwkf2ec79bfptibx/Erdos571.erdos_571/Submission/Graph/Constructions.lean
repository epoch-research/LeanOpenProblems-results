import Submission.Graph.ConstructionsBalance
import Submission.Graph.ConstructionsEmbedding
import Submission.Graph.ConstructionsPaths
import Submission.Graph.ConstructionsRelabel
import Submission.Graph.ConstructionsSeed

/-!
# Finite two-hub graph constructions

Public entry point for the finite-graph part of the closure argument.

* `B G c k` replaces each edge by a private length-`k` path (`k ≥ 1`) and
  attaches two distinct hubs to *all* old vertices, according to `c`.
* `RootedGraph.A F k` attaches hubs only to old nonroots, and makes both hubs
  new roots. It retains the old roots and reindexes the two finite vertex sets.
* `RootedGraph.A_nonroots`, `A_edges`, `A_balanced`, `A_connected`, and
  `A_bothColors` prove the exact structural assertions.
* `RootedGraph.APowerCopy` and `A_power_isContained_B` implement the ordinary
  injective containment of the rooted power into the unrooted constructor.
* `RootedGraph.seed` is the endpoint-rooted length-two path, with counts
  `(roots,nonroots,edges) = (1,2,2)` and both nonroot colors.

The internal parameter `m` used in helper modules is `k - 1`. Definitions are
also total at `k = 0`, where they agree with `k = 1`; exact length/edge formulas
in terms of `k` require `1 ≤ k`.

For a general rooted graph, connectedness of a positive power needs a nonempty
root set. `A` always supplies two roots, so `A_power_connected` needs no extra
root-positivity hypothesis.
-/
namespace Erdos571Proof

open Function SimpleGraph
attribute [local instance] Classical.propDecidable

 theorem B_isBipartite {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (k : ℕ) :
    (B G c k).IsBipartite := ⟨B_coloring G c k⟩

 theorem B_card_vertices {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (k : ℕ) :
    Fintype.card (TwoHub.Vertex G c (k - 1)) =
      Fintype.card V + 2 + (k - 1) * G.edgeFinset.card := by
  simp only [TwoHub.Vertex, Subdivision.Vertex, Subdivision.Edge, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin, ColoredEdge.card]
  ac_rfl

 theorem B_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 2)) {k : ℕ} (hk : 1 ≤ k) :
    (B G c k).edgeFinset.card = Fintype.card V + k * G.edgeFinset.card := by
  change (TwoHub.graph G c (k - 1) (fun _ => True)).edgeFinset.card = _
  rw [TwoHub.card_edges, Nat.sub_add_cancel hk]
  simp

namespace RootedGraph

 theorem isBipartite (F : RootedGraph) : F.graph.IsBipartite := ⟨F.coloring⟩

 theorem power_isBipartite (F : RootedGraph) (t : ℕ) : (F.power t).IsBipartite :=
  ⟨F.powerColoring t⟩

 theorem bothColors_two_le_nonroots (F : RootedGraph) (hc : F.BothColors) :
    2 ≤ F.nonroots := by
  obtain ⟨u, hu⟩ := hc 0
  obtain ⟨v, hv⟩ := hc 1
  have hne : u ≠ v := by
    intro h
    subst v
    rw [hu] at hv
    norm_num at hv
  have h := Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩
  simp only [Fintype.card_fin] at h
  omega

 theorem edges_pos_of_connected_bothColors (F : RootedGraph)
    (hF : F.graph.Connected) (hc : F.BothColors) : 0 < F.edges := by
  have h : 0 < Fintype.card F.AEdge := Fintype.card_pos_iff.mpr (F.aEdge_nonempty hF hc)
  simpa only [AEdge, ColoredEdge.card, edges] using h

 theorem powerColoring_nonroots_surjective (F : RootedGraph) (hc : F.BothColors)
    {t : ℕ} (ht : 0 < t) (d : Fin 2) :
    ∃ p : Fin t × Fin F.nonroots, F.powerColoring t (.inr p) = d := by
  obtain ⟨u, hu⟩ := hc d
  exact ⟨(⟨0, ht⟩, u), hu⟩

 theorem powerColoring_surjective (F : RootedGraph) (hc : F.BothColors)
    {t : ℕ} (ht : 0 < t) : Surjective (F.powerColoring t) := by
  intro d
  obtain ⟨p, hp⟩ := F.powerColoring_nonroots_surjective hc ht d
  exact ⟨.inr p, hp⟩

@[simp] theorem card_powerVertex (F : RootedGraph) (t : ℕ) :
    Fintype.card (F.PowerVertex t) = F.roots + t * F.nonroots := by
  simp [PowerVertex]

 theorem A_independent (F : RootedGraph) (k : ℕ) (r s : Fin (F.A k).roots) :
    ¬ (F.A k).graph.Adj (.inl r) (.inl s) := (F.A k).independent r s

 theorem A_edges_eq_nonroots_add (F : RootedGraph) {k : ℕ} (hk : 1 ≤ k) :
    (F.A k).edges = (F.A k).nonroots + F.edges := by
  rw [A_edges _ hk, A_nonroots]
  have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk']
  ring

 theorem A_nonroots_le_edges (F : RootedGraph) {k : ℕ} (hk : 1 ≤ k) :
    (F.A k).nonroots ≤ (F.A k).edges := by
  rw [F.A_edges_eq_nonroots_add hk]
  omega

 theorem A_nonroots_pos (F : RootedGraph) (k : ℕ) (hc : F.BothColors) :
    0 < (F.A k).nonroots := by
  rw [A_nonroots]
  have := F.bothColors_two_le_nonroots hc
  omega

end RootedGraph
end Erdos571Proof
