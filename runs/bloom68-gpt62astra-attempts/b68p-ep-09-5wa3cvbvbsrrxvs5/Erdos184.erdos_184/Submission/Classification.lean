import Submission.Parts
import Submission.Cycles

/-! Rephrase `IsCycleOrEdge` entirely using the *ambient* graph and its unordered edge set. -/

namespace Audit184
open SimpleGraph E184Base
open scoped Classical

/-- A legal part is exactly a (possibly chorded in the ambient graph) ordinary simple cycle
subgraph or a subgraph with a singleton ambient edge set (extra isolated vertices allowed). -/
theorem piece_iff_ambient_cycle_or_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) : IsCycleOrEdge H.coe ↔
      (∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ p.toSubgraph = H) ∨
      ∃ e : Sym2 V, H.edgeSet = {e} := by
  refine or_congr ?_ (one_edge_iff H)
  constructor
  · intro hc
    obtain ⟨u, p, hp, htop⟩ := (cycle_iff_whole_walk H.coe).mp hc
    exact ⟨H.hom u, p.map H.hom, hp.map H.hom_injective, by
      rw [Walk.toSubgraph_map, htop, Subgraph.map_hom_top]⟩
  · rintro ⟨u, p, hp, rfl⟩
    obtain ⟨hc, hr⟩ := walkCycle_piece p hp
    refine ⟨hc, ?_⟩
    -- The instantiated subgraph and the definition of `IsCycleOrEdge` may infer
    -- different enumerations of the same finite neighbor sets. They are equal.
    have transfer {K : SimpleGraph p.toSubgraph.verts} {a b : K.LocallyFinite}
        (h : @SimpleGraph.IsRegularOfDegree _ K a 2) : @SimpleGraph.IsRegularOfDegree _ K b 2 :=
      Subsingleton.elim a b ▸ h
    exact transfer hr

end Audit184
