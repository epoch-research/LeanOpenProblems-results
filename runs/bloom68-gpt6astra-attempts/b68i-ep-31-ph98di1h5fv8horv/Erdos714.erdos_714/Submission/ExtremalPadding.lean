import FormalConjecturesUtil

/-!
# Padding extremal constructions by isolated vertices

A forbidden graph with no isolated vertices cannot acquire a copy when isolated
vertices are added to the host. Consequently a finite construction bounds the
extremal number at every larger vertex count.
-/

namespace Erdos714BaseCase

open SimpleGraph

/-- Adding isolated vertices preserves avoidance of any graph without isolated vertices. -/
theorem free_map_of_no_isolated {U V W : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (hH : ∀ u, ∃ v, H.Adj u v) (hG : H.Free G) (f : V ↪ W) : H.Free (G.map f) := by
  classical
  rintro ⟨g⟩
  have hrange (u : U) : ∃ v, f v = g u := by
    obtain ⟨u', hu⟩ := hH u
    obtain ⟨v, v', _, hv, _⟩ := (SimpleGraph.map_adj f G (g u) (g u')).mp
      (g.toHom.map_rel hu)
    exact ⟨v, hv⟩
  choose k hk using hrange
  apply hG
  refine ⟨{ toHom := { toFun := k, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro u v huv
    apply (SimpleGraph.map_adj_apply (f := f)).mp
    rw [hk u, hk v]
    exact g.toHom.map_rel huv
  · intro u v huv
    apply g.injective
    change g u = g v
    change k u = k v at huv
    rw [← hk u, ← hk v, huv]

/-- A free graph is an extremal lower bound at every larger order, provided the
forbidden graph has no isolated vertices. -/
theorem card_edges_le_extremalNumber_of_no_isolated
    {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    (hH : ∀ u, ∃ v, H.Adj u v) (hG : H.Free G)
    {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  classical
  obtain ⟨f⟩ : Nonempty (V ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  have hb := SimpleGraph.card_edgeFinset_le_extremalNumber (free_map_of_no_isolated hH hG f)
  simpa only [Fintype.card_fin, SimpleGraph.card_edgeFinset_map] using hb

end Erdos714BaseCase
