import Submission.Core

/-! # Purchasing the union of an edge-disjoint family of cycles -/

open SimpleGraph Finset

namespace EGSolve.Pool

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Classical in
private lemma piece_of_cycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    EG184Reduction.Piece p.toSubgraph.coe := by
  refine Or.inl ⟨p.toSubgraph_connected, fun x => ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.property)

/-- The cycles need only be edge-disjoint, not vertex-disjoint. Transfer them
into their edge union before taking subgraphs, so each piece has exactly its
cycle vertices even if the purchased graph contains other vertices. -/
theorem budget_iSup_cycles {m : ℕ} {x : Fin m → V} (c : (i : Fin m) → G.Walk (x i) (x i))
    (hc : ∀ i, (c i).IsCycle) (sep : Pairwise fun i j => Disjoint (c i).edgeSet (c j).edgeSet) :
    Budget (⨆ i, (c i).toSubgraph.spanningCoe) m := by
  classical
  let A := ⨆ i, (c i).toSubgraph.spanningCoe
  have edgesA : A.edgeSet = ⋃ i, (c i).edgeSet := by
    simp only [A, SimpleGraph.edgeSet_iSup, Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
  have inc (i : Fin m) (e) (he : e ∈ (c i).edges) : e ∈ A.edgeSet := by
    rw [edgesA]
    exact Set.mem_iUnion.mpr ⟨i, he⟩
  let part (i : Fin m) : A.Subgraph := ((c i).transfer A (inc i)).toSubgraph
  have edges (i) : (part i).edgeSet = (c i).edgeSet := by
    simp only [part, Walk.edgeSet_toSubgraph, Walk.edgeSet_transfer]
  change Budget A m
  refine ⟨univ.image part, ?_, ⟨?_, ?_⟩, card_image_le.trans (by simp)⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := mem_image.mp hH
    exact piece_of_cycle ((hc i).transfer (inc i))
  · intro H hH J hJ hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp (show H ∈ univ.image part from hH)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (show J ∈ univ.image part from hJ)
    change Disjoint (part i).edgeSet (part j).edgeSet
    rw [edges, edges]
    exact sep (fun hij => hne (congrArg part hij))
  · rw [set_biUnion_finset_image]
    simp only [mem_univ, Set.iUnion_true, edges, edgesA]

end EGSolve.Pool
