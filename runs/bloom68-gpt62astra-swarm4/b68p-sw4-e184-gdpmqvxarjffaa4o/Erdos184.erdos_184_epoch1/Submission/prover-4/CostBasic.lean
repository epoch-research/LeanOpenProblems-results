import Submission.CostDefs

/-! # Elementary bounds on the minimum cycle/edge partition size

`exists_parts_cost` realizes the minimum; `cost_le` bounds it by any partition.
`Parts.union` glues edge-disjoint partitions, giving `cost_sup_le` and `cost_le_add_cost_sdiff`.
`cost_map` shows that injective relabeling, including padding by isolated vertices, preserves
the cost. The final section applies this to graphs supported on a vertex subset.
-/

namespace EG184

open SimpleGraph
open scoped Classical

variable {V W : Type*}

theorem Piece.singleton (e : Sym2 V) : Piece {e} :=
  Or.inl (Finset.card_singleton e)

/-- The edge set of a cycle in any ambient simple graph is a piece. -/
theorem Piece.of_isCycle [DecidableEq (Sym2 V)] {G : SimpleGraph V} {x : V} {p : G.Walk x x}
    (hp : p.IsCycle) : Piece p.edges.toFinset := by
  refine Or.inr ⟨x, p.mapLe le_top, hp.mapLe le_top, ?_⟩
  rw [Walk.edges_mapLe_eq_edges]
  congr!

theorem Piece.nonempty {s : Finset (Sym2 V)} (h : Piece s) : s.Nonempty := by
  rcases h with h | ⟨x, p, hp, rfl⟩
  · exact Finset.card_pos.mp (by omega)
  · exact (List.toFinset_nonempty_iff _).2 (fun he => hp.not_nil (Walk.edges_eq_nil.mp he))

section Minimum

variable [Fintype V]

/-- Construct a partition using the caller's choice of finite edge set and decidable equality. -/
theorem Parts.of_biUnion {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq (Sym2 V)]
    {D : Finset (Finset (Sym2 V))} (hp : ∀ s ∈ D, Piece s)
    (hd : (D : Set (Finset (Sym2 V))).PairwiseDisjoint id) (hu : D.biUnion id = G.edgeFinset) :
    Parts G D := ⟨hp, hd, by convert! hu⟩

theorem Parts.biUnion_eq_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq (Sym2 V)]
    {D : Finset (Finset (Sym2 V))} (hD : Parts G D) : D.biUnion id = G.edgeFinset := by
  convert! hD.2.2

@[simp] theorem parts_empty_iff {G : SimpleGraph V} : Parts G ∅ ↔ G = ⊥ := by
  simp [Parts, eq_comm (a := (∅ : Finset (Sym2 V)))]

/-- The partition consisting of one singleton for each edge of `G`. -/
noncomputable def singleEdgeParts (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.image singleton

theorem parts_singleEdgeParts (G : SimpleGraph V) : Parts G (singleEdgeParts G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    exact Piece.singleton e
  · intro s hs t ht hst
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.disjoint_singleton.2 (fun h => hst (congrArg singleton h))
  · simp [singleEdgeParts, Finset.image_biUnion]

@[simp] theorem card_singleEdgeParts (G : SimpleGraph V) [Fintype G.edgeSet] :
    (singleEdgeParts G).card = G.edgeFinset.card := by
  unfold singleEdgeParts
  convert! Finset.card_image_of_injective G.edgeFinset Finset.singleton_injective

/-- Every partition gives an upper bound for the minimum. -/
theorem cost_le {G : SimpleGraph V} {D : Finset (Finset (Sym2 V))} (hD : Parts G D) :
    cost G ≤ D.card :=
  Nat.sInf_le (s := {n | ∃ D, Parts G D ∧ D.card = n}) ⟨D, hD, rfl⟩

/-- The minimum is attained, even when the graph has no edges. -/
theorem exists_parts_cost (G : SimpleGraph V) : ∃ D, Parts G D ∧ D.card = cost G :=
  Nat.sInf_mem (s := {n | ∃ D, Parts G D ∧ D.card = n})
    ⟨_, singleEdgeParts G, parts_singleEdgeParts G, rfl⟩

theorem cost_le_edgeFinset_card (G : SimpleGraph V) [Fintype G.edgeSet] :
    cost G ≤ G.edgeFinset.card :=
  (cost_le (parts_singleEdgeParts G)).trans_eq (card_singleEdgeParts G)

@[simp] theorem cost_eq_zero_iff {G : SimpleGraph V} : cost G = 0 ↔ G = ⊥ := by
  constructor
  · intro h
    obtain ⟨D, hD, hc⟩ := exists_parts_cost G
    obtain rfl : D = ∅ := Finset.card_eq_zero.mp (hc.trans h)
    exact parts_empty_iff.1 hD
  · intro h
    exact Nat.eq_zero_of_le_zero (cost_le (parts_empty_iff.2 h))

@[simp] theorem cost_bot : cost (⊥ : SimpleGraph V) = 0 := cost_eq_zero_iff.2 rfl

end Minimum

section Union

variable [Fintype V] {G H J : SimpleGraph V} {D E : Finset (Finset (Sym2 V))}

theorem Parts.subset_edgeFinset [Fintype H.edgeSet] (hD : Parts H D) {s : Finset (Sym2 V)}
    (hs : s ∈ D) : s ⊆ H.edgeFinset := by
  rw [← hD.biUnion_eq_edgeFinset]
  exact Finset.subset_biUnion_of_mem id hs

theorem Parts.disjoint_pieces (hD : Parts H D) (hE : Parts J E) (hd : Disjoint H J)
    {s t : Finset (Sym2 V)} (hs : s ∈ D) (ht : t ∈ E) : Disjoint s t :=
  (disjoint_edgeFinset.2 hd).mono (hD.subset_edgeFinset hs) (hE.subset_edgeFinset ht)

/-- Disjoint graphs have disjoint partition families: every piece contains an edge. -/
theorem Parts.disjoint (hD : Parts H D) (hE : Parts J E) (hd : Disjoint H J) : Disjoint D E := by
  apply Finset.disjoint_left.2
  intro s hs ht
  exact (hD.1 _ hs).nonempty.ne_empty (Finset.disjoint_self_iff_empty _ |>.1
    (hD.disjoint_pieces hE hd hs ht))

/-- Glue partitions of two graphs without common edges. The graphs may share vertices. -/
theorem Parts.union [DecidableEq (Finset (Sym2 V))] (hD : Parts H D) (hE : Parts J E)
    (hd : Disjoint H J) : Parts (H ⊔ J) (D ∪ E) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_union.mp hs).elim (hD.1 s) (hE.1 s)
  · rw [Finset.coe_union]
    apply hD.2.1.union hE.2.1
    intro s hs t ht _
    exact hD.disjoint_pieces hE hd hs ht
  · rw [Finset.union_biUnion, hD.2.2, hE.2.2]
    convert! (edgeFinset_sup (G₁ := H) (G₂ := J)).symm

theorem cost_sup_le (hd : Disjoint H J) : cost (H ⊔ J) ≤ cost H + cost J := by
  obtain ⟨D, hD, cD⟩ := exists_parts_cost H
  obtain ⟨E, hE, cE⟩ := exists_parts_cost J
  calc
    cost (H ⊔ J) ≤ (D ∪ E).card := cost_le (hD.union hE hd)
    _ = cost H + cost J := by rw [Finset.card_union_of_disjoint (hD.disjoint hE hd), cD, cE]

theorem cost_le_add_cost_sdiff (h : H ≤ G) : cost G ≤ cost H + cost (G \ H) := by
  simpa only [sup_sdiff_cancel_right h] using
    cost_sup_le (H := H) (J := G \ H) disjoint_sdiff_self_right

end Union

section Map

/-- Map the edges of a piece along an injective relabeling of vertices. In the cycle case
this is the walk mapped along the corresponding embedding of complete graphs. -/
theorem Piece.map {s : Finset (Sym2 V)} (hs : Piece s) (e : V ↪ W) :
    Piece (s.map e.sym2Map) := by
  rcases hs with hs | ⟨x, p, hp, rfl⟩
  · exact Or.inl (by simpa only [Finset.card_map] using hs)
  · let f : (⊤ : SimpleGraph V) →g (⊤ : SimpleGraph W) :=
      (SimpleGraph.Embedding.completeGraph e).toHom
    refine Or.inr ⟨f x, p.map f, hp.map (f := f) e.injective, ?_⟩
    ext a
    simp only [Walk.edges_map, List.mem_toFinset, List.mem_map, Finset.mem_map]
    rfl

/-- A cycle using only edges of a subtype stays a cycle on that subtype. In particular,
there is no choice of a vertex outside the subtype in the empty-subtype case. -/
private theorem piece_of_map_subtype {S : Set V} {s : Finset (Sym2 S)}
    (h : Piece (s.map (Function.Embedding.subtype (· ∈ S)).sym2Map)) : Piece s := by
  rcases h with h | ⟨x, p, hp, he⟩
  · exact Or.inl (by simpa only [Finset.card_map] using h)
  · let i := Function.Embedding.subtype (· ∈ S)
    have hs : ∀ v ∈ p.support, v ∈ S := by
      intro v hv
      obtain ⟨a, ha, hva⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).1 hv
      have ha' : a ∈ s.map i.sym2Map := he ▸ List.mem_toFinset.mpr ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.1 ha'
      obtain ⟨u, _, rfl⟩ := Sym2.mem_map.1 hva
      exact u.prop
    let q := p.induce S hs
    let j := (SimpleGraph.Embedding.induce (G := (⊤ : SimpleGraph V)) S).toHom
    have hj : q.map j = p := Walk.map_induce p hs
    have hq : q.IsCycle := Walk.IsCycle.of_map (f := j) (hj.symm ▸ hp)
    let hle : (⊤ : SimpleGraph V).induce S ≤ (⊤ : SimpleGraph S) := le_top
    refine Or.inr ⟨_, q.mapLe hle, hq.mapLe hle, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    apply Finset.map_injective i.sym2Map
    calc
      _ = (q.map j).edges.toFinset := by
        ext a
        simp only [Walk.edges_map, List.mem_toFinset, List.mem_map, Finset.mem_map]
        rfl
      _ = p.edges.toFinset :=
        congrArg (fun w : (⊤ : SimpleGraph V).Walk x x => w.edges.toFinset) hj
      _ = _ := he

private theorem map_sym2Map_map {X : Type*} (s : Finset (Sym2 V)) (e : V ↪ W) (f : W ↪ X) :
    (s.map e.sym2Map).map f.sym2Map = s.map (e.trans f).sym2Map := by
  rw [Finset.map_map]
  congr 1
  exact Function.Embedding.ext (fun a => Sym2.map_map a)

@[simp] theorem piece_map_iff (e : V ↪ W) (s : Finset (Sym2 V)) :
    Piece (s.map e.sym2Map) ↔ Piece s := by
  refine ⟨?_, fun h => h.map e⟩
  intro h
  let f := Equiv.ofInjective e e.injective
  let i := Function.Embedding.subtype (· ∈ Set.range e)
  have ht : Piece ((s.map f.toEmbedding.sym2Map).map i.sym2Map) := by
    rw [map_sym2Map_map]
    exact h
  have hu := (piece_of_map_subtype ht).map f.symm.toEmbedding
  rw [map_sym2Map_map] at hu
  have hid : (f.toEmbedding.trans f.symm.toEmbedding).sym2Map = Function.Embedding.refl _ := by
    apply Function.Embedding.ext
    intro a
    induction a using Sym2.inductionOn with
    | _ a b => simp [Function.Embedding.sym2Map_apply]
  simpa only [hid, Finset.map_refl] using hu

/-- Transport all the edge sets in a partition family along a vertex embedding. -/
abbrev mapParts (e : V ↪ W) (D : Finset (Finset (Sym2 V))) : Finset (Finset (Sym2 W)) :=
  D.map (Finset.mapEmbedding e.sym2Map).toEmbedding

@[simp] theorem card_mapParts (e : V ↪ W) (D : Finset (Finset (Sym2 V))) :
    (mapParts e D).card = D.card := Finset.card_map _

theorem biUnion_mapParts [DecidableEq (Sym2 V)] [DecidableEq (Sym2 W)]
    (e : V ↪ W) (D : Finset (Finset (Sym2 V))) :
    (mapParts e D).biUnion id = (D.biUnion id).map e.sym2Map := by
  simp [mapParts, Finset.map_eq_image, Finset.image_biUnion, Finset.biUnion_image]

variable [Fintype V] [Fintype W]

theorem Parts.map {G : SimpleGraph V} {D : Finset (Finset (Sym2 V))} (hD : Parts G D)
    (e : V ↪ W) : Parts (G.map e) (mapParts e D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
    exact (hD.1 s' hs').map e
  · intro s hs t ht hst
    obtain ⟨s', hs', rfl⟩ := Finset.mem_map.mp hs
    obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp ht
    exact (Finset.disjoint_map _).2 (hD.2.1 hs' ht' (ne_of_apply_ne _ hst))
  · rw [biUnion_mapParts, hD.2.2]
    convert! (edgeFinset_map e G).symm

@[simp] theorem parts_map_iff (e : V ↪ W) {G : SimpleGraph V} {D : Finset (Finset (Sym2 V))} :
    Parts (G.map e) (mapParts e D) ↔ Parts G D := by
  refine ⟨?_, fun h => h.map e⟩
  intro h
  have hm {s} (hs : s ∈ D) : s.map e.sym2Map ∈ mapParts e D :=
    Finset.mem_map_of_mem (Finset.mapEmbedding e.sym2Map).toEmbedding hs
  refine ⟨fun s hs => (piece_map_iff e s).1 (h.1 _ (hm hs)), ?_, ?_⟩
  · intro s hs t ht hst
    exact (Finset.disjoint_map _).1 (h.2.1 (hm hs) (hm ht) ((Finset.map_injective _).ne hst))
  · apply Finset.map_injective e.sym2Map
    rw [← biUnion_mapParts, h.2.2]
    convert! edgeFinset_map e G

/-- Every partition of a mapped graph comes from a partition before the map. -/
theorem Parts.exists_mapParts (e : V ↪ W) {G : SimpleGraph V} {E : Finset (Finset (Sym2 W))}
    (hE : Parts (G.map e) E) : ∃ D, Parts G D ∧ mapParts e D = E := by
  have hsub : E ⊆ mapParts e G.edgeFinset.powerset := by
    intro t ht
    have htG : t ⊆ G.edgeFinset.map e.sym2Map := by
      rw [← edgeFinset_map]
      convert! hE.subset_edgeFinset ht
    obtain ⟨s, hs, rfl⟩ := Finset.subset_map_iff.1 htG
    exact Finset.mem_map_of_mem (Finset.mapEmbedding e.sym2Map).toEmbedding
      (Finset.mem_powerset.2 hs)
  obtain ⟨D, _, rfl⟩ := Finset.subset_map_iff.1 hsub
  exact ⟨D, (parts_map_iff e).1 hE, rfl⟩

theorem cost_map_le (e : V ↪ W) (G : SimpleGraph V) : cost (G.map e) ≤ cost G := by
  obtain ⟨D, hD, cD⟩ := exists_parts_cost G
  simpa only [card_mapParts, cD] using cost_le (hD.map e)

/-- Injective relabeling and adjoining isolated vertices leave the optimum unchanged. -/
@[simp] theorem cost_map (e : V ↪ W) (G : SimpleGraph V) : cost (G.map e) = cost G := by
  apply (cost_map_le e G).antisymm
  obtain ⟨E, hE, cE⟩ := exists_parts_cost (G.map e)
  obtain ⟨D, hD, rfl⟩ := hE.exists_mapParts e
  exact (cost_le hD).trans_eq ((card_mapParts e D).symm.trans cE)

end Map

section Induce

/-- Adjacency in the induced graph, put back on the ambient type with isolated vertices
outside `S`. `spanningCoe` is `SimpleGraph.map` along the subtype inclusion. -/
theorem spanningCoe_induce_adj (G : SimpleGraph V) (S : Set V) (u v : V) :
    (G.induce S).spanningCoe.Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  rw [spanningCoe, map_adj]
  constructor
  · rintro ⟨x, y, hadj, rfl, rfl⟩
    exact ⟨hadj, x.prop, y.prop⟩
  · rintro ⟨hadj, hu, hv⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, hadj, rfl, rfl⟩

/-- Identify an ambient edge piece given by keeping precisely the edges inside `S`. -/
theorem map_induce_eq_of_adj_iff {G H : SimpleGraph V} {S : Set V}
    (h : ∀ u v, H.Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S) :
    (G.induce S).spanningCoe = H := by
  ext u v
  exact (spanningCoe_induce_adj G S u v).trans (h u v).symm

theorem fromEdgeSet_inter_sym2_eq_map_induce (G : SimpleGraph V) (S : Set V) :
    fromEdgeSet (G.edgeSet ∩ S.sym2) = (G.induce S).spanningCoe := by
  symm
  apply map_induce_eq_of_adj_iff
  intro u v
  rw [fromEdgeSet_adj, Set.mem_inter_iff, mem_edgeSet, Set.mk_mem_sym2_iff]
  exact ⟨And.left, fun h => ⟨h, h.1.ne⟩⟩

/-- If all edges of `G` are supported on `S`, it is the image of a graph on the subtype `S`. -/
theorem map_induce_eq_of_support_subset (G : SimpleGraph V) {S : Set V} (h : G.support ⊆ S) :
    (G.induce S).map (Function.Embedding.subtype (· ∈ S)) = G :=
  (G.spanningCoe_induce_eq_self S).2 h

/-- A supported subgraph comes from a subgraph of the subtype restriction. -/
theorem exists_le_induce_spanningCoe {G H : SimpleGraph V} {S : Set V}
    (hHG : H ≤ G) (hS : H.support ⊆ S) :
    ∃ K : SimpleGraph S, K ≤ G.induce S ∧ K.spanningCoe = H :=
  ⟨H.induce S, comap_monotone _ hHG, map_induce_eq_of_support_subset H hS⟩

/-- Edge-set form: `E` need not consist of *all* the edges internal to `S`. -/
theorem exists_le_induce_of_edgeSet_subset {G : SimpleGraph V} {E : Set (Sym2 V)} {S : Set V}
    (hG : E ⊆ G.edgeSet) (hS : E ⊆ S.sym2) :
    ∃ K : SimpleGraph S, K ≤ G.induce S ∧ K.spanningCoe = fromEdgeSet E := by
  apply exists_le_induce_spanningCoe ((fromEdgeSet_le G).2 (Set.sdiff_subset.trans hG))
  rw [← edgeSet_subset_sym2_iff, edgeSet_fromEdgeSet]
  exact Set.sdiff_subset.trans hS

variable [Fintype V] {S : Set V} [Fintype S]

theorem cost_spanningCoe (H : SimpleGraph S) : cost H.spanningCoe = cost H := cost_map _ H

theorem cost_spanningCoe_le (H : SimpleGraph S) : cost H.spanningCoe ≤ cost H :=
  (cost_spanningCoe H).le

theorem cost_eq_induce_of_support_subset (G : SimpleGraph V) (h : G.support ⊆ S) :
    cost G = cost (G.induce S) := by
  simpa only [(G.spanningCoe_induce_eq_self S).2 h] using cost_spanningCoe (G.induce S)

theorem cost_le_induce_of_support_subset (G : SimpleGraph V) (h : G.support ⊆ S) :
    cost G ≤ cost (G.induce S) := (cost_eq_induce_of_support_subset G h).le

theorem cost_fromEdgeSet_inter_sym2 (G : SimpleGraph V) :
    cost (fromEdgeSet (G.edgeSet ∩ S.sym2)) = cost (G.induce S) := by
  rw [fromEdgeSet_inter_sym2_eq_map_induce, cost_spanningCoe]

theorem cost_fromEdgeSet_inter_sym2_le (G : SimpleGraph V) :
    cost (fromEdgeSet (G.edgeSet ∩ S.sym2)) ≤ cost (G.induce S) :=
  (cost_fromEdgeSet_inter_sym2 G).le

theorem cost_le_induce_add_sdiff (G : SimpleGraph V) :
    cost G ≤ cost (G.induce S) + cost (G \ (G.induce S).spanningCoe) := by
  simpa only [cost_spanningCoe] using cost_le_add_cost_sdiff (G.spanningCoe_induce_le S)

end Induce

end EG184
