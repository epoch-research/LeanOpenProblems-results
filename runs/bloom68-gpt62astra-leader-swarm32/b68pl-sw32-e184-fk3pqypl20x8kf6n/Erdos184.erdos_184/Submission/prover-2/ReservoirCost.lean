import Submission.PathReservoir
import Submission.CycleSetDecomp
import Submission.Assembly

/-! # Edge accounting after applying an edge-disjoint reservoir routing -/

open SimpleGraph Erdos184.Partition
namespace Erdos184.PathTools

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Pay once per disjoint simple cycle, then pay for the edge remainder. -/
theorem cost_of_cycle_pack {I : Type*} [Fintype I] (C : I → Cycle G)
    (hd : Pairwise fun i j => Disjoint (C i).walk.edgeSet (C j).walk.edgeSet)
    {k : ℕ} (hk : CostLE (G.deleteEdges (⋃ i,(C i).walk.edgeSet)) k) :
    CostLE G (Fintype.card I + k) := by
  classical
  let E := ⋃ i, (C i).walk.edgeSet
  let H : SimpleGraph V := fromEdgeSet E
  have hEG : E ⊆ G.edgeSet := Set.iUnion_subset fun i => (C i).walk.edges_subset_edgeSet
  have hH : H.edgeSet = E := by
    change (fromEdgeSet _).edgeSet = E
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr (fun {_} he hd => G.not_isDiag_of_mem_edgeSet (hEG he) hd))
  have hle : H ≤ G := by rw [← edgeSet_subset_edgeSet,hH]; exact hEG
  apply CostLE.sdiff hle _ hk
  have hwalk (i : I) : ∀ e ∈ (C i).walk.edges, e ∈ H.edgeSet := by
    intro e he; rw [hH]; exact Set.mem_iUnion.mpr ⟨i,he⟩
  let K (i : I) : Cycle H := ⟨(C i).base,(C i).walk.transfer H (hwalk i),(C i).isCycle.transfer _⟩
  have hK i : (K i).walk.edgeSet = (C i).walk.edgeSet := Walk.edgeSet_transfer ..
  obtain ⟨D,hreg,hpart,hcard⟩ := Tools.decomposition_of_cycleFamily K (by simpa only [hK] using hd)
    (by simpa only [hK] using hH.symm)
  refine ⟨D,?_,hpart,hcard⟩
  intro S hS
  obtain ⟨hc,hr⟩ := hreg S hS
  refine Or.inl ⟨hc,?_⟩; convert! hr using 1

set_option maxHeartbeats 400000 in
/-- A graph supported on the edges incident to `U` costs one bipartite bound on the ambient
vertices, plus one general-graph bound on the reservoir vertices only. -/
theorem cost_of_touched {U : Finset V} (ht : ∀ x y, G.Adj x y → x ∈ U ∨ y ∈ U)
    {k l : ℕ} (hbip : ∀ B : SimpleGraph V, B.IsBipartite → CostLE B k)
    (hgen : ∀ H : SimpleGraph U, CostLE H l) : CostLE G (k+l) := by
  classical
  let S : Set V := U
  let B := G.between S Sᶜ
  apply CostLE.sdiff (show B ≤ G from between_le) (hbip _ (between_isBipartite disjoint_compl_right))
  refine CostLE.of_induce (G:=G \ B) (S:= S) ?_ ?_
  · intro x hx
    obtain ⟨y,ha⟩ := (G \ B).mem_support.mp hx
    have hpos := ha.1
    rcases ht x y hpos with h|h
    · exact h
    · by_contra hxn; exact ha.2 ⟨hpos,Or.inr ⟨hxn,h⟩⟩
  · convert! hgen ((G \ B).induce S) using 1

namespace OutsidePaths

/-- High-level CFS finish: a reservoir routing for the demands gives the advertised cost. -/
theorem cost_of_routings {U : Finset V} (A : OutsidePaths G U) (R : A.Routings)
    {k l : ℕ} (hbip : ∀ B : SimpleGraph V, B.IsBipartite → CostLE B k)
    (hgen : ∀ H : SimpleGraph U, CostLE H l) : CostLE G (A.N + k + l) := by
  have h := cost_of_touched (fun _ _ => A.leftover_touches R) hbip hgen
  simpa only [Fintype.card_fin,Nat.add_assoc] using cost_of_cycle_pack (A.cycle R) (A.cycle_disjoint R) h

end OutsidePaths
end Erdos184.PathTools
