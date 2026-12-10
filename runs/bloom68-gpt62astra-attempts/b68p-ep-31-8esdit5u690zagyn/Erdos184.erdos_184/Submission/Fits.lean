import Submission.Defs

/-! # Bookkeeping for cycle and single-edge decompositions

`Fits` counts pieces on their own vertex sets. In particular, a cycle piece stays
connected even when represented inside a graph with additional isolated vertices.
-/

open SimpleGraph
open scoped Classical

namespace EG184

variable {V W : Type*} [Fintype V] [Fintype W]
variable {G H : SimpleGraph V} {b c : ℝ}

/-- Increase the budget without changing the decomposition. -/
theorem fits_mono (h : Fits G b) (hle : b ≤ c) : Fits G c := by
  obtain ⟨D, hg, hd, hb⟩ := h
  exact ⟨D, hg, hd, hb.trans hle⟩

theorem fits_bot : Fits (⊥ : SimpleGraph V) 0 := by
  exact ⟨∅, by simp, ⟨by simp, by simp⟩, by simp⟩

/-- Make a decomposition from a finite labelled edge partition. The indexing map
need not be injective: taking its image can only decrease the budget. -/
theorem fits_of_family {I : Type*} [Fintype I] (P : I → G.Subgraph)
    (hg : ∀ i, Good (P i).coe)
    (hd : Pairwise fun i j => Disjoint (P i).edgeSet (P j).edgeSet)
    (hc : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (P i).edgeSet) : Fits G (Fintype.card I) := by
  classical
  refine ⟨Finset.univ.image P, ?_, ⟨?_, ?_⟩, ?_⟩
  · simpa using hg
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact hd (ne_of_apply_ne P hne)
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨A, _, he⟩; exact A.edgeSet_subset he
    · intro he
      obtain ⟨i, hi⟩ := hc e he
      exact ⟨P i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  · exact_mod_cast (Finset.card_image_le (s := Finset.univ) (f := P)).trans_eq Finset.card_univ

omit [Fintype V] in
/-- Access the coverage part of a decomposition using the subtype of its pieces. -/
theorem exists_piece_of_mem_edgeSet {D : Finset G.Subgraph} (hd : IsDecomposition G D)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ i : D, e ∈ i.val.edgeSet := by
  rw [← hd.2] at he
  obtain ⟨K, hK, heK⟩ := Set.mem_iUnion₂.mp he
  exact ⟨⟨K, hK⟩, heK⟩

/-- Keep the same vertices and edges but change the ambient graph. -/
private def reambient {J K : SimpleGraph V} (A : J.Subgraph) (h : A.spanningCoe ≤ K) :
    K.Subgraph := { A with adj_sub := fun ha => h ha }

/-- Edge-disjoint graphs may share vertices. Their budgets add. -/
theorem fits_sup (h : Disjoint G H) (hG : Fits G b) (hH : Fits H c) :
    Fits (G ⊔ H) (b + c) := by
  classical
  obtain ⟨D, gd, hd, bd⟩ := hG
  obtain ⟨E, ge, he, be⟩ := hH
  let P (i : D) : (G ⊔ H).Subgraph := reambient i.val (i.val.spanningCoe_le.trans le_sup_left)
  let Q (j : E) : (G ⊔ H).Subgraph := reambient j.val (j.val.spanningCoe_le.trans le_sup_right)
  have hcross (i : D) (j : E) : Disjoint (P i).edgeSet (Q j).edgeSet :=
    (disjoint_edgeSet.mpr h).mono i.val.edgeSet_subset j.val.edgeSet_subset
  apply fits_mono (fits_of_family (Sum.elim P Q) ?_ ?_ ?_)
  · simpa only [Fintype.card_sum, Fintype.card_coe, Nat.cast_add] using add_le_add bd be
  · rintro (i | j)
    · exact gd i.val i.prop
    · exact ge j.val j.prop
  · rintro (i | j) (k | l) hne
    · exact hd.1 i.prop k.prop (fun heq => hne (congrArg Sum.inl (Subtype.ext heq)))
    · exact hcross i l
    · exact (hcross k j).symm
    · exact he.1 j.prop l.prop (fun heq => hne (congrArg Sum.inr (Subtype.ext heq)))
  · intro e hed
    rw [edgeSet_sup] at hed
    rcases hed with hG | hH
    · obtain ⟨i, hi⟩ := exists_piece_of_mem_edgeSet hd hG
      exact ⟨Sum.inl i, hi⟩
    · obtain ⟨j, hj⟩ := exists_piece_of_mem_edgeSet he hH
      exact ⟨Sum.inr j, hj⟩

/-- Combine decompositions over a finite set of pairwise edge-disjoint graphs. -/
theorem fits_finset_sup {I : Type*} (s : Finset I) (J : I → SimpleGraph V) (B : I → ℝ)
    (hd : (s : Set I).PairwiseDisjoint J) (h : ∀ i ∈ s, Fits (J i) (B i)) :
    Fits (s.sup J) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (fits_bot (V := V))
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    apply fits_sup _ (h i (Finset.mem_insert_self ..))
    · exact ih (fun _ hj _ hk hne =>
        hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hne)
        (fun j hj => h j (Finset.mem_insert_of_mem hj))
    · exact Finset.disjoint_sup_right.mpr fun j hj =>
        hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))

/-- Sum the budgets of a pairwise edge-disjoint family on a finite index type. -/
theorem fits_iSup {I : Type*} [Fintype I] (J : I → SimpleGraph V) (B : I → ℝ)
    (hd : Pairwise fun i j => Disjoint (J i) (J j)) (h : ∀ i, Fits (J i) (B i)) :
    Fits (⨆ i, J i) (∑ i, B i) := by
  simpa [Finset.sup_eq_iSup] using fits_finset_sup Finset.univ J B
    (fun _ _ _ _ hne => hd hne) (fun i _ => h i)

/-- A single good subgraph accounts for all edges of its spanning coercion;
we do not ask that this coercion itself be connected. -/
theorem fits_spanningCoe_of_good (K : G.Subgraph) (hK : Good K.coe) : Fits K.spanningCoe 1 := by
  let A : K.spanningCoe.Subgraph := reambient K le_rfl
  refine ⟨{A}, ?_, ⟨by simp, ?_⟩, by simp⟩
  · intro L hL
    obtain rfl := Finset.mem_singleton.mp hL
    exact hK
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact K.edgeSet_spanningCoe.symm

/-- A simple cycle needs just one piece, even when it is not spanning. -/
theorem fits_cycle {v : V} {p : G.Walk v v} (hp : p.IsCycle) : Fits p.toSubgraph.spanningCoe 1 := by
  apply fits_spanningCoe_of_good
  refine Or.inl ⟨p.toSubgraph_connected.coe, ?_⟩
  intro x
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.2)

omit [Fintype V] in
/-- Count the edges of a piece in the ambient vertex type instead of its own subtype. -/
theorem card_coe_edgeFinset (K : G.Subgraph) [Fintype K.coe.edgeSet] :
    K.coe.edgeFinset.card = K.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← K.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- One piece per edge works for every graph, including the empty graph. -/
theorem fits_singles (G : SimpleGraph V) [Fintype G.edgeSet] : Fits G G.edgeFinset.card := by
  classical
  have single {e : Sym2 V} (he : e ∈ G.edgeSet) : ∃ K : G.Subgraph, K.edgeSet = {e} := by
    induction e using Sym2.ind with
    | h a b => exact ⟨G.subgraphOfAdj he, edgeSet_subgraphOfAdj he⟩
  choose P hP using fun e : G.edgeFinset => single (mem_edgeFinset.mp e.prop)
  simpa only [Fintype.card_coe] using fits_of_family P
    (fun i => Or.inr (by rw [card_coe_edgeFinset, hP, Set.ncard_singleton]))
    (fun i j hne => by
      change Disjoint (P i).edgeSet (P j).edgeSet
      rw [hP, hP, Set.disjoint_singleton]
      exact fun h => hne (Subtype.ext h))
    (fun e he => ⟨⟨e, mem_edgeFinset.mpr he⟩, by simp [hP]⟩)

/-- Goodness is a property of the isomorphism type of the piece. -/
theorem good_of_iso {J : SimpleGraph W} (e : G ≃g J) (h : Good G) : Good J := by
  rcases h with ⟨hc, hr⟩ | he
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    intro w
    obtain ⟨v, rfl⟩ := e.toEquiv.surjective w
    exact (e.degree_eq v).trans (hr v)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans he)

/-- Push a decomposition along an embedding, without including any of the new
isolated vertices in its pieces. The vertex types may live in different universes. -/
theorem fits_map (f : V ↪ W) (h : Fits G b) : Fits (G.map f) b := by
  classical
  obtain ⟨D, hg, hd, hb⟩ := h
  let g := (SimpleGraph.Embedding.map f G).toCopy
  let P (i : D) := i.val.map g.toHom
  have edges (i : D) : (P i).edgeSet = f.sym2Map '' i.val.edgeSet :=
    Subgraph.edgeSet_map _ _
  apply fits_mono (fits_of_family P ?_ ?_ ?_)
  · simpa only [Fintype.card_coe] using hb
  · exact fun i => good_of_iso (g.isoSubgraphMap i.val) (hg i.val i.prop)
  · intro i j hne
    rw [edges, edges]
    exact Set.disjoint_image_of_injective f.sym2Map.injective
      (hd.1 i.prop j.prop (fun hij => hne (Subtype.ext hij)))
  · intro e he
    rw [edgeSet_map] at he
    obtain ⟨d, hdG, rfl⟩ := he
    obtain ⟨i, hi⟩ := exists_piece_of_mem_edgeSet hd hdG
    exact ⟨i, (edges i).symm ▸ Set.mem_image_of_mem _ hi⟩

/-- Reintroduce the isolated vertices outside `s` after working in `G.induce s`. -/
theorem fits_of_induce {s : Set V} [Fintype s] (hs : G.support ⊆ s)
    (h : Fits (G.induce s) b) : Fits G b := by
  have hmap : Fits (G.induce s).spanningCoe b := fits_map (Function.Embedding.subtype _) h
  rwa [(G.spanningCoe_induce_eq_self s).mpr hs] at hmap

omit [Fintype V] [Fintype W] in
/-- Restricting along an embedding just pulls back each piece's ambient edge set. -/
private theorem pullback_edges {J : SimpleGraph W} (f : V ↪ W) (K : J.Subgraph) :
    (K.comap (Hom.comap f J)).edgeSet = f.sym2Map ⁻¹' K.edgeSet := by
  ext e
  induction e using Sym2.ind with | h x y =>
    change (J.Adj (f x) (f y) ∧ K.Adj (f x) (f y)) ↔ K.Adj (f x) (f y)
    exact ⟨And.right, fun h => ⟨K.adj_sub h, h⟩⟩

private theorem good_pullback {J : SimpleGraph W} (f : V ↪ W) (hs : J.support ⊆ Set.range f)
    (K : J.Subgraph) (hK : Good K.coe) : Good (K.comap (Hom.comap f J)).coe := by
  rcases hK with ⟨hc, hr⟩ | he
  · -- Every vertex of a 2-regular piece is incident to an edge, hence is in range.
    let L := K.comap (Hom.comap f J)
    let g : L.verts → K.verts := fun v => ⟨f v.val, v.prop⟩
    have hg : Function.Bijective g := by
      refine ⟨fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h)), fun v => ?_⟩
      have hv := hr v
      rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hv
      obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (s := K.coe.neighborSet v) (by omega)
      obtain ⟨u, hu⟩ := hs (K.adj_sub hw).left_mem_support
      exact ⟨⟨u, (show f u ∈ K.verts from hu ▸ v.prop)⟩, Subtype.ext hu⟩
    let e : L.coe ≃g K.coe := {
      toEquiv := Equiv.ofBijective g hg
      map_rel_iff' := by
        intro x y
        exact ⟨fun h => ⟨K.adj_sub h, h⟩, And.right⟩ }
    exact good_of_iso e.symm (Or.inl ⟨hc, hr⟩)
  · -- A single-edge piece might also contain isolates outside the range: it is
    -- the edge count, not necessarily the number of vertices, that is preserved.
    have hedges : K.edgeSet ⊆ Set.range f.sym2Map := by
      intro e h
      induction e using Sym2.ind with | h x y =>
        obtain ⟨a, rfl⟩ := hs (K.adj_sub h).left_mem_support
        obtain ⟨b, rfl⟩ := hs (K.adj_sub h).right_mem_support
        exact ⟨s(a,b), rfl⟩
    right
    rw [card_coe_edgeFinset, pullback_edges, ← Set.ncard_image_of_injective _ f.sym2Map.injective,
      Set.image_preimage_eq_of_subset hedges, ← card_coe_edgeFinset K]
    exact he

/-- A restriction by embedding loses no budget when only isolated vertices are
omitted. This includes the case of an empty domain and an edgeless codomain. -/
theorem fits_comap_of_support_subset_range {J : SimpleGraph W} (f : V ↪ W)
    (hs : J.support ⊆ Set.range f) (h : Fits J b) : Fits (J.comap f) b := by
  classical
  obtain ⟨D, hg, hd, hb⟩ := h
  let P (i : D) := i.val.comap (Hom.comap f J)
  apply fits_mono (fits_of_family P ?_ ?_ ?_)
  · simpa only [Fintype.card_coe] using hb
  · exact fun i => good_pullback f hs i.val (hg i.val i.prop)
  · intro i j hne
    dsimp only [P]
    rw [pullback_edges, pullback_edges]
    exact Disjoint.preimage _ (hd.1 i.prop j.prop (fun hij => hne (Subtype.ext hij)))
  · intro e he
    obtain ⟨i, hi⟩ := exists_piece_of_mem_edgeSet hd ((Hom.comap f J).map_mem_edgeSet he)
    exact ⟨i, (pullback_edges f i.val).symm ▸ hi⟩

/-- Adding isolated vertices and relabelling preserves the budget in both directions. -/
theorem fits_map_iff (f : V ↪ W) : Fits (G.map f) b ↔ Fits G b := by
  refine ⟨fun h => ?_, fits_map f⟩
  have hs : (G.map f).support ⊆ Set.range f := by rw [support_map]; exact Set.image_subset_range ..
  simpa only [comap_map_eq] using fits_comap_of_support_subset_range f hs h

/-- Delete or reintroduce any set of isolated vertices without changing the budget. -/
theorem fits_induce_iff_of_support_subset {s : Set V} [Fintype s] (hs : G.support ⊆ s) :
    Fits (G.induce s) b ↔ Fits G b := by
  refine ⟨fits_of_induce hs, fits_comap_of_support_subset_range (Function.Embedding.subtype _) ?_⟩
  exact fun v hv => ⟨⟨v, hs hv⟩, rfl⟩

/-- Specialization to the graph with *all* isolated vertices removed. -/
theorem fits_induce_support_iff [Fintype G.support] : Fits (G.induce G.support) b ↔ Fits G b :=
  fits_induce_iff_of_support_subset (Set.Subset.rfl)

/-- Specialization for deleting one isolated vertex. -/
theorem fits_delete_isolated_iff {v : V} [Fintype ({v}ᶜ : Set V)] (hv : G.IsIsolated v) :
    Fits (G.induce ({v}ᶜ : Set V)) b ↔ Fits G b := by
  apply fits_induce_iff_of_support_subset
  intro w hw h
  exact G.notMem_support_iff_isIsolated.mpr hv ((Set.mem_singleton_iff.mp h) ▸ hw)

end EG184
