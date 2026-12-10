import Submission.GraphAux.StartTour
import Submission.GraphAux.PackOrbit
import Submission.GraphAux.SingleEdgeBase
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Preorder.Finite

/-!
# A cycle-and-edge decomposition of a finite bipartite graph

Choose a maximal even spanning subgraph. Its complement inside the original graph is a
forest: otherwise a whole cycle could be added while keeping every degree even. Pack the
even part into cycles using `StartTour` and `PackOrbit`, and use a single edge per forest edge.
-/

namespace Erdos184

open SimpleGraph
open scoped Classical

variable {V : Type*}

section Finite

variable [Fintype V]

/-- Viewed on the whole vertex type, a simple cycle has degree two on its support and
zero elsewhere. -/
private theorem even_cycle_spanningCoe {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (v : V) : Even (p.toSubgraph.spanningCoe.degree v) := by
  rw [Subgraph.degree_spanningCoe]
  by_cases hv : v ∈ p.support
  · rw [Subgraph.degree, Set.fintypeCard_eq_ncard, hp.ncard_neighborSet_toSubgraph_eq_two hv]
    exact even_two
  · rw [Subgraph.degree_of_notMem_verts (fun h ↦ hv (p.mem_verts_toSubgraph.mp h))]
    exact ⟨0, rfl⟩

/-- A forest has at most `n - 1` edges, including the empty vertex type (with natural
subtraction). For nonempty `V`, extend the forest to a spanning tree in the complete graph. -/
private theorem forest_card_le {F : SimpleGraph V} [Fintype F.edgeSet] (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with h | h
  · simp [edgeFinset_card]
  · obtain ⟨T, hFT, _, hT⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
      (le_top : F ≤ ⊤) hF
    have hle : F.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card (edgeFinset_mono hFT)
    have hcard := hT.card_edgeFinset
    omega

/-- Eulerization: keep the edges of `E` and delete those of the forest `G \ E`. -/
private theorem exists_even_with_forest_complement (G : SimpleGraph V) :
    ∃ E : SimpleGraph V, E ≤ G ∧ (∀ v, Even (E.degree v)) ∧
      (G \ E).IsAcyclic ∧ (G \ E).edgeFinset.card ≤ Fintype.card V - 1 := by
  let S : Set (SimpleGraph V) := {E | E ≤ G ∧ ∀ v, Even (E.degree v)}
  have hbot : (⊥ : SimpleGraph V) ∈ S :=
    ⟨bot_le, fun v ↦ by simp [SimpleGraph.degree]⟩
  obtain ⟨E, hES, hmax⟩ := S.toFinite.exists_maximal ⟨⊥, hbot⟩
  obtain ⟨hEG, heven⟩ : E ≤ G ∧ ∀ v, Even (E.degree v) := hES
  have hF : (G \ E).IsAcyclic := by
    intro u p hp
    let C := p.toSubgraph.spanningCoe
    have hC : C ≤ G \ E := p.toSubgraph.spanningCoe_le
    have hdis : Disjoint E C := disjoint_sdiff_self_right.mono_right hC
    have hsup : E ⊔ C ∈ S := by
      refine ⟨sup_le hEG (hC.trans sdiff_le), fun v ↦ ?_⟩
      rw [SimpleGraph.degree, neighborFinset_sup_of_disjoint, Finset.card_disjUnion]
      · exact (heven v).add (even_cycle_spanningCoe hp v)
      · exact hdis
    have hCE : C ≤ E := le_sup_right.trans (hmax hsup le_sup_left)
    have ha : C.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
    exact (hC ha).2 (hCE ha)
  exact ⟨E, hEG, heven, hF, forest_card_le hF⟩

/-- A vertex order is needed only while constructing and splitting the tour. -/
private theorem pack_even_bipartite (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [Fintype G.edgeSet] (hbip : G.IsBipartite) (heven : ∀ v, Even (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card V := by
  let : LinearOrder V := LinearOrder.lift' _ (Fintype.equivFin V).injective
  obtain ⟨tail, σ, hend, hcost⟩ := StartTour.exists_low_descent_tour_le_card G heven
  obtain ⟨D, hcyc, hdec, hbound⟩ :=
    PackOrbit.exists_cycle_decomposition_of_bipartite_tour tail σ hend hbip
  exact ⟨D, hcyc, hdec, by omega⟩

end Finite

/-- Change only the ambient graph; in particular the vertex type and the graph `H.coe`
of a part are definitionally unchanged. -/
private abbrev liftPart {A G : SimpleGraph V} (h : A ≤ G) (H : A.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub ha := h (H.adj_sub ha)
  edge_vert := H.edge_vert
  symm := H.symm

private theorem lifted_decomposition {A G : SimpleGraph V} (h : A ≤ G)
    {D : Finset A.Subgraph} (hD : IsDecomposition A D) :
    (D.image (liftPart h) : Set G.Subgraph).PairwiseDisjoint (·.edgeSet) ∧
      (⋃ H ∈ (D.image (liftPart h) : Set G.Subgraph), H.edgeSet) = A.edgeSet := by
  rw [Finset.coe_image]
  constructor
  · rintro _ ⟨J, hJ, rfl⟩ _ ⟨K, hK, rfl⟩ hne
    exact hD.1 hJ hK (fun heq ↦ hne (congrArg (liftPart h) heq))
  · rw [Set.biUnion_image]
    exact hD.2

/-- Lift the two decompositions through inclusions and combine them across a partition
of the ambient edge set. -/
private theorem combine_decompositions {A B G : SimpleGraph V} (hA : A ≤ G) (hB : B ≤ G)
    (hdis : Disjoint A B) (hcov : A ⊔ B = G) {DA : Finset A.Subgraph} {DB : Finset B.Subgraph}
    (hdA : IsDecomposition A DA) (hdB : IsDecomposition B DB) :
    IsDecomposition G (DA.image (liftPart hA) ∪ DB.image (liftPart hB)) := by
  obtain ⟨hpA, huA⟩ := lifted_decomposition hA hdA
  obtain ⟨hpB, huB⟩ := lifted_decomposition hB hdB
  constructor
  · rw [Finset.coe_union]
    apply hpA.union hpB
    intro H hH K hK _
    obtain ⟨J, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hK
    exact (disjoint_edgeSet.mpr hdis).mono J.edgeSet_subset L.edgeSet_subset
  · change (⋃ H ∈ (↑(DA.image (liftPart hA) ∪ DB.image (liftPart hB)) : Set G.Subgraph),
      H.edgeSet) = G.edgeSet
    rw [Finset.coe_union, Set.biUnion_union, huA, huB, ← edgeSet_sup, hcov]

/-- The edges of a bipartite simple graph on `n` vertices can be partitioned into at most
`2 * n` parts, each a connected 2-regular graph or a single edge. -/
theorem exists_bipartite_decomposition [Fintype V] (G : SimpleGraph V) (hbip : G.IsBipartite) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ 2 * Fintype.card V := by
  obtain ⟨E, hE, heven, _, hforest⟩ := exists_even_with_forest_complement G
  obtain ⟨D, hcyc, hd, hcount⟩ := pack_even_bipartite E (Colorable.mono_left hE hbip) heven
  obtain ⟨S, hsingle, hs, hsize⟩ := exists_singleEdge_decomposition_card_eq (G \ E)
  have hF : G \ E ≤ G := sdiff_le
  let L := D.image (liftPart hE)
  let R := S.image (liftPart hF)
  refine ⟨L ∪ R, ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hl | hr
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hc, hr⟩ := hcyc J hJ
      refine Or.inl ⟨hc, fun v ↦ ?_⟩
      -- `Nat.card` makes the count independent of the chosen local `Fintype` instance.
      have hv := hr v
      rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hv ⊢
      exact hv
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hr
      right
      have hj := hsingle J hJ
      rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at hj ⊢
      exact hj
  · exact combine_decompositions hE hF disjoint_sdiff_self_right (sup_sdiff_cancel_right hE) hd hs
  · calc
      (L ∪ R).card ≤ L.card + R.card := Finset.card_union_le _ _
      _ ≤ D.card + S.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * Fintype.card V := by omega

#print axioms exists_even_with_forest_complement
#print axioms pack_even_bipartite
#print axioms exists_bipartite_decomposition

end Erdos184
