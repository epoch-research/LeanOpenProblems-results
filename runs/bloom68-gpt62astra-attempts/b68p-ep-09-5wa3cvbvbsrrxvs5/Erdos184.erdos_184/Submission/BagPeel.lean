import Submission.BagSeparator

/-! Buy the long cycles one at a time, charging each to its own deleted edges. -/
namespace EG.Bags
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem part_cost (H : G.Subgraph) (hH : E184Base.IsCycleOrEdge H.coe) :
    q H.spanningCoe ≤ 1 := by
  classical
  let T : H.spanningCoe.Subgraph := {
    verts := H.verts, Adj := H.Adj, adj_sub := id, edge_vert := H.edge_vert, symm := H.symm }
  refine q_le_of_fits ⟨{T}, ?_, ?_, by simp⟩
  · intro P hP
    obtain rfl := mem_singleton.mp hP
    have transfer {i j : Fintype H.verts}
        (h : @E184Base.IsCycleOrEdge H.verts i H.coe) : @E184Base.IsCycleOrEdge H.verts j H.coe :=
      Subsingleton.elim i j ▸ h
    exact transfer hH
  · constructor
    · simp
    · simpa using (show T.edgeSet = H.spanningCoe.edgeSet from rfl)

omit [Fintype V] in
private theorem cycle_size {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    p.toSubgraph.spanningCoe.edgeSet.ncard = p.length := by
  have hh : p.toSubgraph.spanningCoe.edgeSet = (↑p.edges.toFinset : Set (Sym2 V)) := by
    rw [Subgraph.edgeSet_spanningCoe, Walk.edgeSet_toSubgraph]
    exact (List.coe_toFinset _).symm
  rw [hh,Set.ncard_coe_finset,List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges]

/-- `J` is the actual residue after deleting the bought simple cycles. -/
theorem peel (G : SimpleGraph V) (t : ℕ) :
    ∃ (J : SimpleGraph V) (c : ℕ), J ≤ G ∧ ShortCycles J t ∧
      q G ≤ c + q J ∧ c*t ≤ G.edgeSet.ncard := by
  classical
  by_cases hc : ShortCycles G t
  · exact ⟨G,0,le_rfl,hc,by simp,by simp⟩
  unfold ShortCycles at hc
  push Not at hc
  obtain ⟨u,p,hp,hl⟩ := hc
  let C := p.toSubgraph.spanningCoe
  let R := G \ C
  have hC : C ≤ G := p.toSubgraph.spanningCoe_le
  have hcost : q C ≤ 1 := part_cost p.toSubgraph
    ((Audit184.piece_iff_ambient_cycle_or_edge _).2 (Or.inl ⟨u,p,hp,rfl⟩))
  have hsize : R.edgeSet.ncard + p.length = G.edgeSet.ncard := by
    rw [← cycle_size p hp]
    change (G \ C).edgeSet.ncard + C.edgeSet.ncard = G.edgeSet.ncard
    rw [edgeSet_sdiff]
    exact Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hC)
  obtain ⟨J,c,hJR,hshort,hq,hct⟩ := peel R t
  refine ⟨J,c+1,hJR.trans sdiff_le,hshort,?_,?_⟩
  · have := q_split hC
    change q G ≤ q C + q R at this
    omega
  · rw [Nat.add_mul]
    omega
termination_by G.edgeSet.ncard
 decreasing_by
  change R.edgeSet.ncard < G.edgeSet.ncard
  change t < p.length at hl
  omega

end
end EG.Bags
