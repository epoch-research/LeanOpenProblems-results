import FormalConjecturesUtil

/-! # Restricting away from deleted edges -/

open SimpleGraph
namespace Erdos74.Disproof

variable {V : Type*}

/-- Deleting edges disjoint from an induced subgraph does not affect any of its
    edges. The deleted set need not be finite, for this observation. -/
theorem induce_after_deleting_elsewhere (G : SimpleGraph V) (S : Set V)
    (E : Set (Sym2 V)) (away : ∀ x ∈ S, ∀ y ∈ S, s(x, y) ∉ E) :
    (G.deleteEdges E).induce S = G.induce S := by
  ext x y
  change (G.deleteEdges E).Adj x.val y.val ↔ G.Adj x.val y.val
  simpa only [deleteEdges_adj, and_iff_left_iff_imp] using
    (fun (_ : G.Adj x.val y.val) => away _ x.prop _ y.prop)

/-- The exterior is bipartite, since any closed walk has some finite length and
    none of the edges in the relevant exceptional set is in this subgraph. -/
theorem residual_bipartite (G : SimpleGraph V) (S : Set V)
    (E : ℕ → Finset (Sym2 V)) (L : ℕ → ℕ) (hL : ∀ n, ∃ i, n ≤ L i)
    (away : ∀ i, ∀ x ∈ S, ∀ y ∈ S, s(x, y) ∉ E i)
    (evenWalk : ∀ i x (w : (G.deleteEdges ↑(E i)).Walk x x),
      w.length ≤ L i → Even w.length) : (G.induce S).Colorable 2 := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x w
  obtain ⟨i, hi⟩ := hL w.length
  let φ : G.induce S →g G.deleteEdges (E i) := ⟨Subtype.val, fun {u v} h =>
    deleteEdges_adj.mpr ⟨h, away i _ u.prop _ v.prop⟩⟩
  simpa only [Walk.length_map] using
    evenWalk i _ (w.map φ) (by simpa only [Walk.length_map] using hi)

end Erdos74.Disproof
