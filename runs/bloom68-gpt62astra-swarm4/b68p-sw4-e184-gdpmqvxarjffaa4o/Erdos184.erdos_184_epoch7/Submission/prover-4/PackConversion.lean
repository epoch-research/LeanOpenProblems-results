import Submission.Packet

/-!
# Converting and transporting edge packings

This file uses the packet representation of `Submission.Packet`. The predicate
`EG.IsCycleOrEdge` is stated here so that the conversion does not depend on Spec.
-/

open SimpleGraph
open scoped Classical

namespace EG

universe u v

variable {V : Type u} {U : Type v}

/-- Membership in the union of the packets, with the packet witness exposed. -/
@[simp] theorem mem_packed {P : Finset (Finset (Sym2 V))} {e : Sym2 V} :
    e ∈ packed P ↔ ∃ E ∈ P, e ∈ E := by
  simp [packed]

theorem subset_packed {P : Finset (Finset (Sym2 V))} {E : Finset (Sym2 V)} (hE : E ∈ P) :
    E ⊆ packed P := fun _ he ↦ mem_packed.mpr ⟨E, hE, he⟩

theorem IsPacking.packed_subset {G : SimpleGraph V} {P : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) : (packed P : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  obtain ⟨E, hE, heE⟩ := mem_packed.mp he
  exact (hP.1 E hE).2 heE

/-- Definitionally the cycle-or-single-edge predicate of the specification. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- Passing from a subgraph's ambient edges to its edges on its own vertex subtype
preserves their number. -/
theorem card_edgeFinset_coe {G : SimpleGraph V} (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective)]
  exact (Set.ncard_eq_toFinset_card' H.coe.edgeSet).symm

/-- A good packet in `G` has a subgraph realization, with exactly its ambient edges.
For a cycle we use just the vertices of its walk (not a spanning edge subgraph). -/
theorem GoodPacket.exists_subgraph [Fintype V] {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (hE : GoodPacket E) (hsub : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = (E : Set (Sym2 V)) ∧ IsCycleOrEdge H.coe := by
  rcases hE with hOne | ⟨v, p, hp, hEdges⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hOne
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : G.Adj x y := hsub (Finset.mem_singleton_self _)
      refine ⟨G.subgraphOfAdj hxy, by simp, Or.inr ?_⟩
      simp [card_edgeFinset_coe]
  · have hIn : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
      intro e he
      apply hsub
      simpa [← hEdges] using he
    let q := p.transfer G hIn
    have hq : q.IsCycle := hp.transfer hIn
    refine ⟨q.toSubgraph, ?_, Or.inl ⟨q.toSubgraph_connected.coe, ?_⟩⟩
    · ext e
      rw [q.mem_edges_toSubgraph]
      simp [q, ← hEdges]
    · intro x
      rw [Subgraph.coe_degree, Subgraph.degree, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']
      exact hq.ncard_neighborSet_toSubgraph_eq_two (q.mem_verts_toSubgraph.mp x.property)

/-- Realize an arbitrary packing, preserving both its covered edges and its exact count. -/
theorem IsPacking.exists_subgraphs [Fintype V] {G : SimpleGraph V} {P : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
      (⋃ H ∈ D, H.edgeSet) = (packed P : Set (Sym2 V)) ∧ D.card = P.card := by
  have hex (E : P) := (hP.1 E E.property).1.exists_subgraph (hP.1 E E.property).2
  choose H hEdges hGood using hex
  have hinj : Function.Injective H := by
    intro a b hab
    apply Subtype.ext
    apply Finset.coe_injective
    rw [← hEdges a, ← hEdges b, hab]
  let D := P.attach.image H
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hK
    exact hGood a
  · intro K hK L hL hKL
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hL
    change Disjoint (H a).edgeSet (H b).edgeSet
    rw [hEdges a, hEdges b, Finset.disjoint_coe]
    exact hP.2 a.property b.property fun he ↦ hKL (congrArg H (Subtype.ext he))
  · ext e
    constructor
    · intro he
      obtain ⟨K, hK, heK⟩ := Set.mem_iUnion₂.mp he
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hK
      rw [hEdges a] at heK
      exact mem_packed.mpr ⟨a, a.property, heK⟩
    · intro he
      obtain ⟨E, hE, heE⟩ := mem_packed.mp he
      let a : P := ⟨E, hE⟩
      refine Set.mem_iUnion₂.mpr ⟨H a, Finset.mem_image_of_mem H (Finset.mem_attach _ a), ?_⟩
      rw [hEdges a]
      exact heE
  · simp [D, Finset.card_image_of_injective _ hinj]

/-- A complete packing gives the finite subgraph decomposition in the specification. -/
theorem IsPacking.exists_decomposition [Fintype V] {G : SimpleGraph V}
    {P : Finset (Finset (Sym2 V))} (hP : IsPacking G P)
    (hfull : (packed P : Set (Sym2 V)) = G.edgeSet) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧ D.card ≤ P.card := by
  obtain ⟨D, hGood, hDisj, hUnion, hCard⟩ := hP.exists_subgraphs
  exact ⟨D, hGood, ⟨hDisj, hUnion.trans hfull⟩, hCard.le⟩

/- ## Transport along a vertex embedding -/

/-- Apply the induced edge embedding to each packet. Both maps are embeddings of finsets,
so transporting a family does not identify any of its packets or edges. -/
def mapPacking (f : V ↪ U) (P : Finset (Finset (Sym2 V))) : Finset (Finset (Sym2 U)) :=
  P.map (Finset.mapEmbedding f.sym2Map).toEmbedding

theorem mem_mapPacking {f : V ↪ U} {P : Finset (Finset (Sym2 V))} {A : Finset (Sym2 U)} :
    A ∈ mapPacking f P ↔ ∃ E ∈ P, E.map f.sym2Map = A := Finset.mem_map

@[simp] theorem card_mapPacking (f : V ↪ U) (P : Finset (Finset (Sym2 V))) :
    (mapPacking f P).card = P.card := Finset.card_map _

@[simp] theorem packed_mapPacking (f : V ↪ U) (P : Finset (Finset (Sym2 V))) :
    packed (mapPacking f P) = (packed P).map f.sym2Map := by
  ext e
  constructor
  · intro he
    obtain ⟨A, hA, he⟩ := mem_packed.mp he
    obtain ⟨E, hE, rfl⟩ := mem_mapPacking.mp hA
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_map_of_mem _ (subset_packed hE hd)
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨E, hE, hdE⟩ := mem_packed.mp hd
    exact mem_packed.mpr ⟨_, mem_mapPacking.mpr ⟨E, hE, rfl⟩, Finset.mem_map_of_mem _ hdE⟩

/-- Simple cycles stay simple under injection of vertices; singletons stay singletons. -/
theorem GoodPacket.map {E : Finset (Sym2 V)} (hE : GoodPacket E) (f : V ↪ U) :
    GoodPacket (E.map f.sym2Map) := by
  rcases hE with hOne | ⟨v, p, hp, hEdges⟩
  · exact Or.inl ((Finset.card_map _).trans hOne)
  · let φ : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph U) := (Embedding.completeGraph f).toHom
    refine Or.inr ⟨φ v, p.map φ, Walk.IsCycle.map (f := φ) f.injective hp, ?_⟩
    rw [← hEdges, Walk.edges_map]
    ext e
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_map]
    rfl

/-- Transport a packing along an injective vertex map preserving adjacency.
Reflection of adjacency is not required. -/
theorem IsPacking.map {G : SimpleGraph V} {G' : SimpleGraph U} {P : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) (f : V ↪ U) (hf : ∀ ⦃x y⦄, G.Adj x y → G'.Adj (f x) (f y)) :
    IsPacking G' (mapPacking f P) := by
  constructor
  · intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_mapPacking.mp hA
    refine ⟨(hP.1 E hE).1.map f, ?_⟩
    intro e he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp he
    exact (show G →g G' from ⟨f, @hf⟩).map_mem_edgeSet ((hP.1 E hE).2 hd)
  · intro A hA B hB hne
    obtain ⟨E, hE, rfl⟩ := mem_mapPacking.mp hA
    obtain ⟨F, hF, rfl⟩ := mem_mapPacking.mp hB
    exact (Finset.disjoint_map _).mpr (hP.2 hE hF fun he ↦ hne (congrArg _ he))

/- ## Packings on induced vertex sets -/

/-- Lift a family on `W` to one on `V` by forgetting vertex membership proofs. -/
def liftPacking (W : Set V) (P : Finset (Finset (Sym2 W))) : Finset (Finset (Sym2 V)) :=
  mapPacking (Function.Embedding.subtype (· ∈ W)) P

theorem IsPacking.liftInduce {G : SimpleGraph V} {W : Set V} {P : Finset (Finset (Sym2 W))}
    (hP : IsPacking (G.induce W) P) : IsPacking G (liftPacking W P) :=
  hP.map (.subtype _) (fun {_ _} h ↦ h)

@[simp] theorem card_liftPacking (W : Set V) (P : Finset (Finset (Sym2 W))) :
    (liftPacking W P).card = P.card := card_mapPacking _ _

@[simp] theorem packed_liftPacking (W : Set V) (P : Finset (Finset (Sym2 W))) :
    packed (liftPacking W P) = (packed P).map (Function.Embedding.subtype (· ∈ W)).sym2Map :=
  packed_mapPacking _ _

theorem mem_packed_liftPacking_iff {W : Set V} {P : Finset (Finset (Sym2 W))} {e : Sym2 V} :
    e ∈ packed (liftPacking W P) ↔ ∃ d ∈ packed P, Sym2.map ((↑) : W → V) d = e := by
  rw [packed_liftPacking]
  exact Finset.mem_map

theorem mk_mem_packed_liftPacking_iff {W : Set V} {P : Finset (Finset (Sym2 W))} (x y : W) :
    s((x : V), (y : V)) ∈ packed (liftPacking W P) ↔ s(x, y) ∈ packed P := by
  rw [packed_liftPacking]
  exact Finset.mem_map' (a := s(x, y)) (s := packed P) (Function.Embedding.subtype (· ∈ W)).sym2Map

/-- No lifted edge has an endpoint outside `W`. -/
theorem packed_liftPacking_subset_sym2 (W : Set V) (P : Finset (Finset (Sym2 W))) :
    (packed (liftPacking W P) : Set (Sym2 V)) ⊆ W.sym2 := by
  intro e he
  obtain ⟨d, _, rfl⟩ := mem_packed_liftPacking_iff.mp he
  induction d using Sym2.inductionOn with
  | _ x y => exact Set.mk_mem_sym2_iff.mpr ⟨x.property, y.property⟩

/-- A complete packing of an induced graph covers exactly the ambient edges internal to `W`. -/
theorem packed_liftPacking_of_complete {G : SimpleGraph V} {W : Set V}
    {P : Finset (Finset (Sym2 W))} (hfull : (packed P : Set (Sym2 W)) = (G.induce W).edgeSet) :
    (packed (liftPacking W P) : Set (Sym2 V)) = G.edgeSet ∩ W.sym2 := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    constructor
    · intro he
      refine ⟨?_, packed_liftPacking_subset_sym2 W P he⟩
      obtain ⟨d, hd, hxy⟩ := mem_packed_liftPacking_iff.mp he
      rw [← hxy]
      exact (Embedding.induce (G := G) W).toHom.map_mem_edgeSet ((Set.ext_iff.mp hfull d).mp hd)
    · rintro ⟨hxy, hW⟩
      obtain ⟨hx, hy⟩ := Set.mk_mem_sym2_iff.mp hW
      apply (mk_mem_packed_liftPacking_iff (P := P) ⟨x, hx⟩ ⟨y, hy⟩).mpr
      exact (Set.ext_iff.mp hfull _).mpr hxy

/-- Restricting away only isolated vertices does not lose any edges on lifting back. -/
theorem packed_liftPacking_of_support_subset {G : SimpleGraph V} {W : Set V}
    {P : Finset (Finset (Sym2 W))} (hfull : (packed P : Set (Sym2 W)) = (G.induce W).edgeSet)
    (hW : G.support ⊆ W) : (packed (liftPacking W P) : Set (Sym2 V)) = G.edgeSet := by
  rw [packed_liftPacking_of_complete hfull, Set.inter_eq_left.mpr (edgeSet_subset_sym2_iff.mpr hW)]

/-- Transport the local incident-edge coverage conclusion, for neighbors in `W`. -/
theorem liftPacking_incident {G : SimpleGraph V} {W : Set V} {S : Finset W}
    {P : Finset (Finset (Sym2 W))}
    (hcover : ∀ x ∈ S, ∀ y, (G.induce W).Adj x y → s(x, y) ∈ packed P) :
    ∀ x ∈ S.map (Function.Embedding.subtype (· ∈ W)), ∀ y ∈ W, G.Adj x y →
      s(x, y) ∈ packed (liftPacking W P) := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  exact (mk_mem_packed_liftPacking_iff a ⟨y, hy⟩).mpr (hcover a ha ⟨y, hy⟩ hxy)

/-- If the selected vertices have no neighbors outside `W`, local incident coverage gives
ambient incident coverage with no restriction on the other endpoint. -/
theorem liftPacking_incident_of_closed {G : SimpleGraph V} {W : Set V} {S : Finset W}
    {P : Finset (Finset (Sym2 W))}
    (hcover : ∀ x ∈ S, ∀ y, (G.induce W).Adj x y → s(x, y) ∈ packed P)
    (hclosed : ∀ x ∈ S, G.neighborSet x ⊆ W) :
    ∀ x ∈ S.map (Function.Embedding.subtype (· ∈ W)), ∀ y, G.Adj x y →
      s(x, y) ∈ packed (liftPacking W P) := by
  intro x hx y hxy
  apply liftPacking_incident hcover x hx y _ hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  exact hclosed a ha hxy

/-- Apply `LocalElim` on the finite vertex set `W`. The input `F` and both outputs are
in the ambient types; degrees and coverage refer to the graph internal to `W`. -/
theorem LocalElim.onInduce {C threshold : ℕ} (hLocal : LocalElim.{u} C threshold)
    (G : SimpleGraph V) [DecidableRel G.Adj] (W F : Finset V) (hFW : F ⊆ W)
    (hlarge : threshold ≤ W.card) (hfrac : W.card ≤ 4 * F.card)
    (hdeg : ∀ x : W, (x : V) ∈ F → (W.card : ℝ) ^ (995 / 1000 : ℝ) ≤
      (G.induce (W : Set V)).degree x) :
    ∃ (S : Finset V) (P : Finset (Finset (Sym2 V))),
      S ⊆ F ∧ W.card ≤ C * S.card ∧ P.card ≤ C * W.card ∧
      IsPacking G P ∧ ∀ x ∈ S, ∀ y ∈ W, G.Adj x y → s(x, y) ∈ packed P := by
  let F' := F.subtype (· ∈ W)
  have hmap : F'.map (.subtype (· ∈ W)) = F := Finset.subtype_map_of_mem (fun _ hx ↦ hFW hx)
  have hcard : F'.card = F.card := (Finset.card_map _).symm.trans (congrArg Finset.card hmap)
  have hWcard : Fintype.card (W : Set V) = W.card := Fintype.card_coe W
  obtain ⟨T, Q, hTF, hT, hQ, hPack, hcov⟩ := hLocal (G.induce (W : Set V)) F'
    (by simpa only [hWcard] using hlarge) (by simpa only [hWcard, hcard] using hfrac)
    (by
      intro x hx
      simpa only [hWcard, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
        using hdeg x (Finset.mem_subtype.mp hx))
  refine ⟨T.map (.subtype _), liftPacking _ Q, ?_, ?_, ?_, hPack.liftInduce, liftPacking_incident hcov⟩
  · rw [← hmap]
    exact Finset.map_subset_map.mpr hTF
  · simpa only [Finset.card_map, hWcard] using hT
  · simpa only [card_liftPacking, hWcard] using hQ

/-- Version of `LocalElim.onInduce` using ambient degrees and covering *all* incident
edges when `W` contains every neighbor of every vertex in `F`. -/
theorem LocalElim.onInduce_of_closed [Fintype V] {C threshold : ℕ}
    (hLocal : LocalElim.{u} C threshold) (G : SimpleGraph V) [DecidableRel G.Adj]
    (W F : Finset V) (hFW : F ⊆ W)
    (hlarge : threshold ≤ W.card) (hfrac : W.card ≤ 4 * F.card)
    (hclosed : ∀ x ∈ F, G.neighborSet x ⊆ (W : Set V))
    (hdeg : ∀ x ∈ F, (W.card : ℝ) ^ (995 / 1000 : ℝ) ≤ G.degree x) :
    ∃ (S : Finset V) (P : Finset (Finset (Sym2 V))),
      S ⊆ F ∧ W.card ≤ C * S.card ∧ P.card ≤ C * W.card ∧
      IsPacking G P ∧ ∀ x ∈ S, ∀ y, G.Adj x y → s(x, y) ∈ packed P := by
  obtain ⟨S, P, hSF, hS, hP, hPack, hcov⟩ := hLocal.onInduce G W F hFW hlarge hfrac (by
    intro x hx
    have hEq := degree_induce_of_neighborSet_subset (hclosed x hx)
    simp only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hEq ⊢
    simpa only [hEq, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] using hdeg x hx)
  exact ⟨S, P, hSF, hS, hP, hPack, fun x hx y hxy ↦ hcov x hx y (hclosed x (hSF hx) hxy) hxy⟩

/- ## Combining a packing with one in its residual graph -/

theorem GoodPacket.nonempty {E : Finset (Sym2 V)} (hE : GoodPacket E) : E.Nonempty := by
  rcases hE with hOne | ⟨v, p, hp, rfl⟩
  · exact Finset.card_pos.mp (by omega)
  · exact (List.toFinset_nonempty_iff _).mpr (Walk.edges_eq_nil.not.mpr hp.not_nil)

theorem IsPacking.mono {G G' : SimpleGraph V} {P : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) (h : G ≤ G') : IsPacking G' P :=
  ⟨fun E hE ↦ ⟨(hP.1 E hE).1, (hP.1 E hE).2.trans (edgeSet_mono h)⟩, hP.2⟩

/-- The unions of the two families' edge sets are disjoint already from the residual hypothesis. -/
theorem IsPacking.disjoint_packed_deleteEdges {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking (G.deleteEdges (packed P)) Q) : Disjoint (packed P) (packed Q) := by
  refine Finset.disjoint_left.mpr fun {_} heP heQ ↦ ?_
  have he := hQ.packed_subset heQ
  rw [edgeSet_deleteEdges] at he
  exact he.2 heP

/-- Even the families themselves are disjoint: every good packet contains at least one edge. -/
theorem IsPacking.disjoint_deleteEdges {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking (G.deleteEdges (packed P)) Q) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun {E} hEP hEQ ↦ ?_
  obtain ⟨e, he⟩ := (hQ.1 E hEQ).1.nonempty
  exact Finset.disjoint_left.mp hQ.disjoint_packed_deleteEdges (subset_packed hEP he)
    (subset_packed hEQ he)

section Union

variable [DecidableEq V]

@[simp] theorem packed_union (P Q : Finset (Finset (Sym2 V))) :
    packed (P ∪ Q) = packed P ∪ packed Q := by
  ext e
  simp only [mem_packed, Finset.mem_union, or_and_right, exists_or]

theorem IsPacking.union_of_disjoint_packed {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) (hQ : IsPacking G Q) (hd : Disjoint (packed P) (packed Q)) :
    IsPacking G (P ∪ Q) := by
  constructor
  · intro E hE
    exact (Finset.mem_union.mp hE).elim (hP.1 E) (hQ.1 E)
  · rw [Finset.coe_union]
    exact hP.2.union hQ.2 fun {_} hE {_} hF _ ↦ hd.mono (subset_packed hE) (subset_packed hF)

/-- Append the packing of the remaining edges. No completeness hypothesis is needed. -/
theorem IsPacking.union_deleteEdges {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) (hQ : IsPacking (G.deleteEdges (packed P)) Q) : IsPacking G (P ∪ Q) :=
  hP.union_of_disjoint_packed (hQ.mono (deleteEdges_le _)) hQ.disjoint_packed_deleteEdges

theorem IsPacking.card_union_deleteEdges {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking (G.deleteEdges (packed P)) Q) : (P ∪ Q).card = P.card + Q.card :=
  Finset.card_union_of_disjoint hQ.disjoint_deleteEdges

/-- Deleting the combined packing gives exactly the residual after two successive deletions. -/
theorem deleteEdges_packed_union (G : SimpleGraph V) (P Q : Finset (Finset (Sym2 V))) :
    G.deleteEdges (packed (P ∪ Q)) = (G.deleteEdges (packed P)).deleteEdges (packed Q) := by
  rw [packed_union, Finset.coe_union, deleteEdges_deleteEdges]

/-- Completeness on the residual graph implies completeness of the union on `G`. -/
theorem IsPacking.packed_union_of_complete_deleteEdges {G : SimpleGraph V}
    {P Q : Finset (Finset (Sym2 V))} (hP : IsPacking G P)
    (hfull : (packed Q : Set (Sym2 V)) = (G.deleteEdges (packed P)).edgeSet) :
    (packed (P ∪ Q) : Set (Sym2 V)) = G.edgeSet := by
  rw [packed_union, Finset.coe_union, hfull, edgeSet_deleteEdges, Set.union_comm,
    Set.sdiff_union_of_subset hP.packed_subset]

/-- Bundled form for an induction that returns a complete packing and a count bound. -/
theorem IsPacking.append_complete_deleteEdges {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) (hQ : IsPacking (G.deleteEdges (packed P)) Q)
    (hfull : (packed Q : Set (Sym2 V)) = (G.deleteEdges (packed P)).edgeSet) :
    ∃ R : Finset (Finset (Sym2 V)), IsPacking G R ∧ (packed R : Set (Sym2 V)) = G.edgeSet ∧
      R.card ≤ P.card + Q.card :=
  ⟨P ∪ Q, hP.union_deleteEdges hQ, hP.packed_union_of_complete_deleteEdges hfull,
    hQ.card_union_deleteEdges.le⟩

end Union

/-- Proof-carrying disjoint-union variant, requiring no decidable equality on vertices. -/
theorem IsPacking.disjUnion_deleteEdges {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hP : IsPacking G P) (hQ : IsPacking (G.deleteEdges (packed P)) Q) :
    IsPacking G (P.disjUnion Q hQ.disjoint_deleteEdges) := by
  rw [Finset.disjUnion_eq_union]
  exact hP.union_deleteEdges hQ

theorem IsPacking.packed_disjUnion_deleteEdges {G : SimpleGraph V} {P Q : Finset (Finset (Sym2 V))}
    (hQ : IsPacking (G.deleteEdges (packed P)) Q) :
    packed (P.disjUnion Q hQ.disjoint_deleteEdges) =
      (packed P).disjUnion (packed Q) hQ.disjoint_packed_deleteEdges := by
  simp only [Finset.disjUnion_eq_union, packed_union]

end EG
