import FormalConjecturesUtil

/-! Exact edge decompositions into cycles and single edges, on a finite vertex type. -/

open SimpleGraph
open scoped Classical

namespace EG184Work

/-- The predicate of the problem statement, with no import of the problem file. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Use the graph on the piece's *own* vertices, not its spanning coercion. -/
def IsPiece (H : G.Subgraph) : Prop := IsCycleOrEdge H.coe

/-- `D` consists of allowed pieces, and their ambient edge sets partition `G.edgeSet`. -/
def Exact (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  (∀ H ∈ D, IsPiece H) ∧ IsDecomposition G D

omit [Fintype V] in
/-- Count the edges of a piece either on its own vertex type or in the ambient one. -/
theorem card_piece_edges (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,
    ← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
      (Sym2.map.injective Subtype.val_injective)]

omit [Fintype V] in
private theorem exists_subgraph_one_edge (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = {e} := by
  induction e using Sym2.ind with
  | h v w => exact ⟨G.subgraphOfAdj he, SimpleGraph.edgeSet_subgraphOfAdj he⟩

/-- One piece for each edge; this also works for the graph with no edges/vertices. -/
theorem exists_singleton_decomposition (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  choose A hA using fun e : G.edgeSet ↦ exists_subgraph_one_edge G e.val e.prop
  let f : G.edgeSet ↪ G.Subgraph := ⟨A, by
    intro e e' h
    apply Subtype.ext
    simpa only [hA, Set.singleton_eq_singleton_iff] using congrArg Subgraph.edgeSet h⟩
  let D := Finset.univ.map f
  have hedges (e : G.edgeSet) : (f e).edgeSet = {e.val} := hA e
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hH
    simp [card_piece_edges, hedges]
  · intro H hH K hK hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hH
    obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp hK
    have h : e.val ≠ e'.val := fun h ↦ hne (congrArg f (Subtype.ext h))
    change Disjoint (f e).edgeSet (f e').edgeSet
    rw [hedges, hedges]
    exact Set.disjoint_singleton.mpr h
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      let i : G.edgeSet := ⟨e, he⟩
      exact ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simp [hedges, i]⟩
  · simpa only [D, Finset.card_map, Finset.card_univ] using G.card_edgeSet

private theorem exists_card_exact (G : SimpleGraph V) :
    ∃ n : ℕ, ∃ D : Finset G.Subgraph, Exact G D ∧ D.card = n := by
  obtain ⟨D, hPieces, hD, _⟩ := exists_singleton_decomposition G
  exact ⟨_, D, ⟨fun H hH ↦ Or.inr (hPieces H hH), hD⟩, rfl⟩

/-- Minimum number of pieces in an exact decomposition. -/
noncomputable def cost (G : SimpleGraph V) : ℕ := Nat.find (exists_card_exact G)

/-- An optimal finite decomposition. -/
theorem exists_exact_cost (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, Exact G D ∧ D.card = cost G :=
  Nat.find_spec (exists_card_exact G)

/-- Optimality against *every* admissible exact decomposition. -/
theorem cost_le_card {D : Finset G.Subgraph} (hD : Exact G D) : cost G ≤ D.card :=
  Nat.find_min' (exists_card_exact G) ⟨D, hD, rfl⟩

/-- The cost can always be paid with single edges alone. -/
theorem cost_le_card_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet] :
    cost G ≤ G.edgeFinset.card := by
  obtain ⟨D, hs, hD, hc⟩ := exists_singleton_decomposition G
  exact hc ▸ cost_le_card (D := D) ⟨fun H hH ↦ Or.inr (hs H hH), hD⟩

section Transport

variable {W : Type*} [Fintype W] {F : SimpleGraph W}

/-- Isomorphisms preserve the allowed shapes, including the one-edge alternative. -/
theorem IsCycleOrEdge.of_iso (e : G ≃g F) (h : IsCycleOrEdge G) : IsCycleOrEdge F := by
  rcases h with ⟨hc, hr⟩ | hs
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    exact (e.degree_eq v).trans (hr v)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans hs)

/-- An injective graph homomorphism carries a piece isomorphically to its image. -/
theorem isPiece_map_iff (f : G.Copy F) (H : G.Subgraph) :
    IsPiece (H.map f.toHom) ↔ IsPiece H :=
  ⟨IsCycleOrEdge.of_iso (f.isoSubgraphMap H).symm, IsCycleOrEdge.of_iso (f.isoSubgraphMap H)⟩

@[simp] theorem isPiece_map_ofLE {G' : SimpleGraph V} (h : G' ≤ G) (H : G'.Subgraph) :
    IsPiece (H.map (Hom.ofLE h)) ↔ IsPiece H :=
  isPiece_map_iff (Copy.ofLE _ _ h) H

omit [Fintype V] in
@[simp] theorem edgeSet_map_ofLE {G' : SimpleGraph V} (h : G' ≤ G) (H : G'.Subgraph) :
    (H.map (Hom.ofLE h)).edgeSet = H.edgeSet := by
  rw [Subgraph.edgeSet_map, Hom.coe_ofLE, Sym2.map_id, Set.image_id]

omit [Fintype V] [Fintype W] in
/-- Pushing a partition through an injective homomorphism partitions the image edge set;
there is no claim here about edges of the target outside that image. -/
theorem map_decomposition (f : G.Copy F) {D : Finset G.Subgraph} (hD : IsDecomposition G D) :
    (↑(D.image (Subgraph.map f.toHom)) : Set F.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
    (⋃ K ∈ D.image (Subgraph.map f.toHom), K.edgeSet) = Sym2.map f.toHom '' G.edgeSet := by
  constructor
  · intro H hH K hK hne
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (X.map f.toHom).edgeSet (Y.map f.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective f.injective)
      (hD.1 hX hY (ne_of_apply_ne _ hne))
  · change (⋃ K ∈ (↑(D.image (Subgraph.map f.toHom)) : Set F.Subgraph), K.edgeSet) = _
    rw [Finset.coe_image, Set.biUnion_image, ← hD.2]
    simp only [Subgraph.edgeSet_map, Set.image_iUnion, Finset.mem_coe]

end Transport

/-- Add one removed piece to an arbitrary exact decomposition of the remainder. -/
theorem exact_insert_delete (P : G.Subgraph) (hP : IsPiece P)
    {D : Finset (G.deleteEdges P.edgeSet).Subgraph} (hD : Exact (G.deleteEdges P.edgeSet) D) :
    Exact G (insert P (D.image (Subgraph.map (Hom.ofLE (deleteEdges_le P.edgeSet))))) := by
  let f := Copy.ofLE (G.deleteEdges P.edgeSet) G (deleteEdges_le _)
  let T := D.image (Subgraph.map f.toHom)
  change Exact G (insert P T)
  obtain ⟨hpw, hcov⟩ := map_decomposition f hD.2
  have hu : (⋃ K ∈ T, K.edgeSet) = G.edgeSet \ P.edgeSet := by
    simpa only [T, f, Copy.coe_toHom, Copy.coe_ofLE, Sym2.map_id, Set.image_id,
      edgeSet_deleteEdges] using hcov
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact hP
    · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hK
      exact (isPiece_map_iff f R).mpr (hD.1 R hR)
  · rw [Finset.coe_insert]
    apply hpw.insert
    intro K hK _
    apply Set.disjoint_left.mpr
    intro e he he'
    have hm : e ∈ ⋃ Q ∈ T, Q.edgeSet := Set.mem_iUnion₂.mpr ⟨K, hK, he'⟩
    exact (hu ▸ hm : e ∈ G.edgeSet \ P.edgeSet).2 he
  · change (⋃ K ∈ (↑(insert P T) : Set G.Subgraph), K.edgeSet) = G.edgeSet
    rw [Finset.coe_insert, Set.biUnion_insert]
    simp only [Finset.mem_coe]
    rw [hu]
    exact sup_sdiff_cancel_right P.edgeSet_subset

/-- Packing one allowed piece costs at most one in addition to the residual cost. -/
theorem cost_le_one_add_delete (P : G.Subgraph) (hP : IsPiece P) :
    cost G ≤ 1 + cost (G.deleteEdges P.edgeSet) := by
  obtain ⟨D, hD, hc⟩ := exists_exact_cost (G.deleteEdges P.edgeSet)
  let liftP : (G.deleteEdges P.edgeSet).Subgraph → G.Subgraph :=
    Subgraph.map (Hom.ofLE (deleteEdges_le _))
  calc
    cost G ≤ (insert P (D.image liftP)).card := cost_le_card (exact_insert_delete P hP hD)
    _ ≤ (D.image liftP).card + 1 := Finset.card_insert_le ..
    _ ≤ D.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = _ := by rw [hc, Nat.add_comm]

omit [Fintype V] in
/-- Exact edge accounting for deleting *any* piece (even without the shape hypothesis). -/
theorem card_delete_edges (P : G.Subgraph) [Fintype G.edgeSet]
    [Fintype (G.deleteEdges P.edgeSet).edgeSet] :
    (G.deleteEdges P.edgeSet).edgeFinset.card + P.edgeSet.ncard = G.edgeFinset.card := by
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard, edgeSet_deleteEdges]
  exact Set.ncard_sdiff_add_ncard_of_subset P.edgeSet_subset

/-- The trace of a simple cycle is connected and 2-regular on its visited vertices. -/
theorem isPiece_cycle {a : V} (p : G.Walk a a) (hp : p.IsCycle) : IsPiece p.toSubgraph := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.2)

omit [Fintype V] in
/-- Trails do not repeat edges, so their trace contains exactly their length in edges. -/
theorem ncard_edges_toSubgraph_of_trail {a b : V} (p : G.Walk a b) (hp : p.IsTrail) :
    p.toSubgraph.edgeSet.ncard = p.length := by
  have h : p.toSubgraph.edgeSet = (↑p.edges.toFinset : Set (Sym2 V)) := by
    ext e
    simp only [p.mem_edges_toSubgraph, Finset.mem_coe, List.mem_toFinset]
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

/-- The concrete residual deletes precisely the cycle edges, leaving the vertex type unchanged. -/
theorem delete_cycle {a : V} (p : G.Walk a a) [Fintype G.edgeSet]
    [Fintype (G.deleteEdges p.toSubgraph.edgeSet).edgeSet] (hp : p.IsCycle) :
    (G.deleteEdges p.toSubgraph.edgeSet).edgeFinset.card + p.length = G.edgeFinset.card ∧
    cost G ≤ 1 + cost (G.deleteEdges p.toSubgraph.edgeSet) :=
  ⟨ncard_edges_toSubgraph_of_trail p hp.isTrail ▸ card_delete_edges p.toSubgraph,
    cost_le_one_add_delete p.toSubgraph (isPiece_cycle p hp)⟩

/-- Recurrence in a form convenient for induction on the number of edges. -/
theorem exists_cycle_residual {a : V} (p : G.Walk a a) [Fintype G.edgeSet] (hp : p.IsCycle) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ G'.edgeFinset.card + p.length = G.edgeFinset.card ∧
      cost G ≤ 1 + cost G' :=
  ⟨G.deleteEdges p.toSubgraph.edgeSet, deleteEdges_le _, by
    simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using delete_cycle p hp⟩

section Invariance

variable {W : Type*} [Fintype W] {F : SimpleGraph W}

/-- Push forward any witness along an injective homomorphism covering all target edges. -/
theorem Exact.map_of_edgeSet {D : Finset G.Subgraph} (hD : Exact G D) (f : G.Copy F)
    (hE : Sym2.map f.toHom '' G.edgeSet = F.edgeSet) :
    Exact F (D.image (Subgraph.map f.toHom)) := by
  obtain ⟨hpw, hcov⟩ := map_decomposition f hD.2
  refine ⟨?_, hpw, hcov.trans hE⟩
  intro K hK
  obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
  exact (isPiece_map_iff f H).mpr (hD.1 H hH)

/-- Pushing forward a witness does not increase cost if all target edges are covered. -/
theorem cost_le_of_copy (f : G.Copy F) (hE : Sym2.map f.toHom '' G.edgeSet = F.edgeSet) :
    cost F ≤ cost G := by
  obtain ⟨D, hD, hc⟩ := exists_exact_cost G
  exact (cost_le_card (hD.map_of_edgeSet f hE)).trans (Finset.card_image_le.trans_eq hc)

omit [Fintype V] [Fintype W] in
/-- Pulling a subgraph back through an induced embedding pulls back its edge set. -/
theorem edgeSet_comap_embedding (f : G ↪g F) (K : F.Subgraph) :
    (K.comap f.toHom).edgeSet = Sym2.map f ⁻¹' K.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    change G.Adj u v ∧ K.Adj (f u) (f v) ↔ K.Adj (f u) (f v)
    exact ⟨And.right, fun h ↦ ⟨f.map_adj_iff.mp (K.adj_sub h), h⟩⟩

omit [Fintype V] [Fintype W] in
theorem comap_decomposition (f : G ↪g F) {D : Finset F.Subgraph} (hD : IsDecomposition F D) :
    IsDecomposition G (D.image (Subgraph.comap f.toHom)) := by
  constructor
  · intro H hH K hK hne
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (X.comap f.toHom).edgeSet (Y.comap f.toHom).edgeSet
    rw [edgeSet_comap_embedding, edgeSet_comap_embedding]
    exact (hD.1 hX hY (ne_of_apply_ne _ hne)).preimage _
  · change (⋃ K ∈ (↑(D.image (Subgraph.comap f.toHom)) : Set G.Subgraph), K.edgeSet) = G.edgeSet
    rw [Finset.coe_image, Set.biUnion_image, ← f.preimage_edgeSet, ← hD.2]
    simp only [edgeSet_comap_embedding, Set.preimage_iUnion, Finset.mem_coe]

omit [Fintype V] [Fintype W] in
private theorem edges_in_range (f : G ↪g F) (hs : F.support ⊆ Set.range f) :
    F.edgeSet ⊆ Set.range (Sym2.map f) := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    change F.Adj u v at he
    obtain ⟨a, rfl⟩ := hs he.mem_support_left
    obtain ⟨b, rfl⟩ := hs he.mem_support_right
    exact ⟨s(a, b), rfl⟩

/-- An embedding missing only isolated vertices pulls back pieces. A one-edge piece may
lose isolated vertices of its own; its edge count is nevertheless preserved exactly. -/
theorem isPiece_comap_of_support (f : G ↪g F) (hs : F.support ⊆ Set.range f)
    {K : F.Subgraph} (hK : IsPiece K) : IsPiece (K.comap f.toHom) := by
  have he : Sym2.map f '' (K.comap f.toHom).edgeSet = K.edgeSet := by
    rw [edgeSet_comap_embedding, Set.image_preimage_eq_iff]
    exact K.edgeSet_subset.trans (edges_in_range f hs)
  rcases hK with ⟨hconn, hreg⟩ | hone
  · have hv : K.verts ⊆ Set.range f := by
      intro v hv
      let x : K.verts := ⟨v, hv⟩
      have hx := hreg x
      rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hx
      obtain ⟨y, hxy⟩ := (K.coe.degree_pos_iff_exists_adj x).mp (by
        rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hx]; decide)
      exact hs (K.coe_adj_sub x y hxy).mem_support_left
    have hm : ((K.comap f.toHom).map f.toHom).edgeSet = K.edgeSet :=
      (Subgraph.edgeSet_map ..).trans he
    have hback : (K.comap f.toHom).map f.toHom = K := by
      refine Subgraph.ext (Set.image_preimage_eq_iff.mpr hv) ?_
      exact funext₂ fun u v ↦ propext (Set.ext_iff.mp hm s(u, v))
    apply (isPiece_map_iff f.toCopy _).mp
    change IsPiece ((K.comap f.toHom).map f.toHom)
    rw [hback]
    exact Or.inl ⟨hconn, hreg⟩
  · apply Or.inr
    rw [card_piece_edges, ← Set.ncard_image_of_injective _ (Sym2.map.injective f.injective), he]
    rwa [card_piece_edges] at hone

/-- Pull back an exact witness through an embedding whose image contains all nonisolated vertices. -/
theorem Exact.comap_of_support {D : Finset F.Subgraph} (hD : Exact F D) (f : G ↪g F)
    (hs : F.support ⊆ Set.range f) : Exact G (D.image (Subgraph.comap f.toHom)) := by
  refine ⟨?_, comap_decomposition f hD.2⟩
  intro K hK
  obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
  exact isPiece_comap_of_support f hs (hD.1 H hH)

/-- Relabeling together with the addition or deletion of isolated vertices leaves cost unchanged. -/
theorem cost_eq_of_embedding (f : G ↪g F) (hs : F.support ⊆ Set.range f) : cost F = cost G := by
  apply le_antisymm
  · apply cost_le_of_copy f.toCopy
    change Sym2.map f '' G.edgeSet = F.edgeSet
    rw [← f.preimage_edgeSet, Set.image_preimage_eq_iff]
    exact edges_in_range f hs
  · obtain ⟨D, hD, hc⟩ := exists_exact_cost F
    exact (cost_le_card (hD.comap_of_support f hs)).trans (Finset.card_image_le.trans_eq hc)

theorem cost_iso (e : G ≃g F) : cost G = cost F :=
  (cost_eq_of_embedding e.toEmbedding fun w _ ↦ e.surjective w).symm

theorem cost_map (f : V ↪ W) (G : SimpleGraph V) : cost (G.map f) = cost G := by
  apply cost_eq_of_embedding (SimpleGraph.Embedding.map f G)
  rw [support_map]
  rintro _ ⟨u, _, rfl⟩
  exact ⟨u, rfl⟩

theorem cost_induce_of_support_subset {s : Set V} [Fintype s] (hs : G.support ⊆ s) :
    cost (G.induce s) = cost G :=
  (cost_eq_of_embedding (SimpleGraph.Embedding.induce s) fun v hv ↦ ⟨⟨v, hs hv⟩, rfl⟩).symm

end Invariance

/- Kernel-dependency audit of the public API. -/

end EG184Work
