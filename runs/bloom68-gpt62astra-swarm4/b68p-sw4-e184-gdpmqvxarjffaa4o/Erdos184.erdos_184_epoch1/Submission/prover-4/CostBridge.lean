import Submission.CostDefs

/-! # Edge partitions and subgraph decompositions

The common edge type for all the members `H` of a subgraph decomposition is `Sym2 V`:
`H.spanningCoe.edgeFinset` is the finite set of those edges, with endpoints in `V`.
Connectedness and regularity, on the other hand, concern `H.coe`, with vertices in `H.verts`.
-/

namespace EG184

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private abbrev Good (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

/-- Passing to the ambient vertex type adds only isolated vertices. -/
private theorem card_spanning_edges (H : G.Subgraph) :
    H.spanningCoe.edgeFinset.card = H.coe.edgeFinset.card := by
  calc
    _ = H.edgeSet.ncard := (Set.ncard_eq_toFinset_card' H.spanningCoe.edgeSet).symm
    _ = H.coe.edgeSet.ncard := by
      rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
        (Sym2.map.injective Subtype.val_injective)]
    _ = _ := Set.ncard_eq_toFinset_card' _

private theorem regular_toSubgraph {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    p.toSubgraph.coe.IsRegularOfDegree 2 := by
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.2)

/-- Realize a piece whose edges belong to `G`, without adding any edges. -/
private theorem exists_subgraph_of_piece {s : Finset (Sym2 V)} (hs : Piece s)
    (hsub : s ⊆ G.edgeFinset) :
    ∃ H : G.Subgraph, H.spanningCoe.edgeFinset = s ∧ Good H := by
  rcases hs with hs | ⟨x, p, hp, rfl⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hs
    induction e using Sym2.ind with | h u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp (hsub (Finset.mem_singleton_self _))
    have he : (G.subgraphOfAdj huv).spanningCoe.edgeFinset = {s(u, v)} := by
      apply Finset.coe_injective
      simpa only [coe_edgeFinset, Subgraph.edgeSet_spanningCoe, Finset.coe_singleton] using
        edgeSet_subgraphOfAdj huv
    refine ⟨_, he, Or.inr ?_⟩
    rw [← card_spanning_edges, he, Finset.card_singleton]
  · have hedge : ∀ e, e ∈ p.edges → e ∈ G.edgeSet := fun _ he ↦
      mem_edgeFinset.mp (hsub (List.mem_toFinset.mpr he))
    let q := p.transfer G hedge
    have hq : q.IsCycle := hp.transfer hedge
    refine ⟨q.toSubgraph, ?_, Or.inl ⟨q.toSubgraph_connected.coe, regular_toSubgraph hq⟩⟩
    ext e
    rw [mem_edgeFinset, Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph,
      List.mem_toFinset, show q.edges = p.edges from p.edges_transfer hedge]

/-- Realize an edge partition by a decomposition into cycles and one-edge subgraphs,
without increasing the number of parts. -/
theorem Parts.exists_isDecomposition {D : Finset (Finset (Sym2 V))} (hD : Parts G D) :
    ∃ E : Finset G.Subgraph,
      (∀ H ∈ E, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G E ∧ E.card ≤ D.card := by
  have hsub (s : D) : s.val ⊆ G.edgeFinset := by
    rw [← hD.2.2]
    exact Finset.subset_biUnion_of_mem id s.prop
  choose f hfin hgood using fun s : D ↦ exists_subgraph_of_piece (hD.1 s.val s.prop) (hsub s)
  have hedge (s : D) : (f s).edgeSet = (s.val : Set (Sym2 V)) := by
    simpa only [coe_edgeFinset, Subgraph.edgeSet_spanningCoe] using
      congrArg (fun t : Finset (Sym2 V) ↦ (t : Set (Sym2 V))) (hfin s)
  refine ⟨D.attach.image f, ?_, ⟨?_, ?_⟩, (Finset.card_image_le.trans (by simp))⟩
  · intro H hH
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hH
    exact hgood s
  · intro H hH K hK hne
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (f s).edgeSet (f t).edgeSet
    rw [hedge, hedge, Finset.disjoint_coe]
    exact hD.2.1 s.prop t.prop (fun h ↦ hne (congrArg f (Subtype.ext h)))
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun H _ ↦ H.edgeSet_subset)
    intro e he
    have heD : e ∈ D.biUnion id := hD.2.2 ▸ mem_edgeFinset.mpr he
    obtain ⟨s, hs, hes⟩ := Finset.mem_biUnion.mp heD
    let i : D := ⟨s, hs⟩
    refine Set.mem_iUnion₂.mpr ⟨f i, Finset.mem_image_of_mem _ (D.mem_attach i), ?_⟩
    rw [hedge]
    exact hes

/-- A finite connected 2-regular graph is traversed in its entirety by one simple cycle.
The component lemma gives all its vertices; the `IsCycles` adjacency lemma gives all its edges. -/
private theorem exists_cycle_edgeSet_eq {W : Type*} [Finite W] {K : SimpleGraph W}
    [K.LocallyFinite] (hc : K.Connected) (hr : K.IsRegularOfDegree 2) :
    ∃ (x : W) (p : K.Walk x x), p.IsCycle ∧ p.edgeSet = K.edgeSet := by
  obtain ⟨x⟩ := hc.nonempty
  have hcycles : K.IsCycles := by
    intro v _
    rw [← Set.fintypeCard_eq_ncard, card_neighborSet_eq_degree, hr v]
  have hn : (K.neighborSet x).Nonempty := degree_pos_iff_nonempty.mp (by rw [hr x]; decide)
  obtain ⟨p, hp, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K.connectedComponentMk x) (v := x) rfl hn
  have hmem (v : W) : v ∈ p.toSubgraph.verts := by
    rw [hverts]
    exact ConnectedComponent.sound (hc v x)
  refine ⟨x, p, hp, ?_⟩
  rw [← p.edgeSet_toSubgraph]
  ext e
  induction e using Sym2.ind with | h v w =>
  exact hp.adj_toSubgraph_iff_of_isCycles hcycles (hmem v) w

private theorem piece_of_good {H : G.Subgraph} (hH : Good H) : Piece H.spanningCoe.edgeFinset := by
  rcases hH with ⟨hc, hr⟩ | he
  · obtain ⟨x, p, hp, he⟩ := exists_cycle_edgeSet_eq hc hr
    let q := (p.map H.hom).mapLe (le_top : G ≤ ⊤)
    have hq : q.IsCycle := (hp.map H.hom_injective).mapLe le_top
    have hedge : q.edgeSet = H.edgeSet := by
      dsimp only [q]
      rw [Walk.edgeSet_mapLe_eq_edgeSet, Walk.edgeSet_map, he]
      exact H.image_coe_edgeSet_coe
    refine Or.inr ⟨↑x, q, hq, ?_⟩
    ext e
    rw [List.mem_toFinset, mem_edgeFinset, Subgraph.edgeSet_spanningCoe]
    exact Set.ext_iff.mp hedge e
  · exact Or.inl ((card_spanning_edges H).trans he)

/-- Read a cycle/edge decomposition as a partition of the ambient edge finset,
without increasing the number of parts. -/
theorem exists_parts_of_isDecomposition {E : Finset G.Subgraph}
    (hgood : ∀ H ∈ E, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1)
    (hE : IsDecomposition G E) : ∃ D, Parts G D ∧ D.card ≤ E.card := by
  let edges := fun H : G.Subgraph ↦ H.spanningCoe.edgeFinset
  have hedge (H : G.Subgraph) : (edges H : Set (Sym2 V)) = H.edgeSet := coe_edgeFinset _
  refine ⟨E.image edges, ⟨?_, ?_, ?_⟩, Finset.card_image_le⟩
  · intro s hs
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hs
    exact piece_of_good (hgood H hH)
  · intro s hs t ht hne
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp ht
    change Disjoint (edges H) (edges K)
    rw [← Finset.disjoint_coe, hedge, hedge]
    exact hE.1 hH hK (fun h ↦ hne (congrArg edges h))
  · apply Finset.coe_injective
    simpa only [Finset.image_biUnion, id_eq, Finset.coe_biUnion, Finset.mem_coe, hedge,
      coe_edgeFinset] using hE.2

/-- The cycle/edge condition elaborated on an arbitrary graph, as in the bipartite bound.
In particular, this spelling does not select subgraph-specific neighborhood `Fintype` instances. -/
abbrev CostBridge.CycleOrEdge {W : Type*} [Fintype W] (K : SimpleGraph W) : Prop :=
  (K.Connected ∧ K.IsRegularOfDegree 2) ∨ K.edgeFinset.card = 1

/-- The same bound can be used in either presentation. The right side uses the generic graph
predicate so a cycle/edge decomposition theorem can be applied without changing instances. -/
theorem exists_parts_card_le_iff (G : SimpleGraph V) (n : ℕ) :
    (∃ D, Parts G D ∧ D.card ≤ n) ↔
      ∃ E : Finset G.Subgraph, (∀ H ∈ E, CostBridge.CycleOrEdge H.coe) ∧
        IsDecomposition G E ∧ E.card ≤ n := by
  have good_iff (H : G.Subgraph) : Good H ↔ CostBridge.CycleOrEdge H.coe := by
    unfold Good CostBridge.CycleOrEdge
    constructor <;> intro h <;> convert! h
  constructor
  · rintro ⟨D, hD, hn⟩
    obtain ⟨E, hgood, hE, hle⟩ := hD.exists_isDecomposition
    exact ⟨E, fun H hH ↦ (good_iff H).mp (hgood H hH), hE, hle.trans hn⟩
  · rintro ⟨E, hgood, hE, hn⟩
    obtain ⟨D, hD, hle⟩ :=
      exists_parts_of_isDecomposition (fun H hH ↦ (good_iff H).mpr (hgood H hH)) hE
    exact ⟨D, hD, hle.trans hn⟩

end EG184
