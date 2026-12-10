import Submission.Model

/-! # From paid edge sets to graph decompositions

We interpret a certificate inside a fixed ambient graph. In particular the subgraph for a
cycle has precisely the vertices of its closed walk, not all the ambient vertices. -/

namespace EG184

open SimpleGraph

variable {V : Type*}

private lemma pathEdges_step [DecidableEq V] (a b : V) (l : List V) :
    pathEdges (a :: b :: l) = insert s(a,b) (pathEdges (b :: l)) := by
  simp [pathEdges]

private lemma chain_of_edges [DecidableEq V] {G : SimpleGraph V} (l : List V)
    (hs : (pathEdges l : Set (Sym2 V)) ⊆ G.edgeSet) : l.IsChain G.Adj := by
  induction l using List.twoStepInduction with
  | nil => exact .nil
  | singleton x => exact .singleton x
  | cons_cons a b l _ ih =>
    rw [pathEdges_step] at hs
    exact List.isChain_cons_cons.mpr ⟨hs (Finset.mem_insert_self ..),
      ih b (fun _ he => hs (Finset.mem_insert_of_mem he))⟩

/-- Trace the certificate's list in `G`, including its closing step. -/
private lemma walk_of_circ [DecidableEq V] {G : SimpleGraph V} {C : Edges V} (hc : Circ C)
    (hs : (C : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.toSubgraph.edgeSet = (C : Set (Sym2 V)) := by
  obtain ⟨x, xs, hn, hl, rfl⟩ := hc
  let l := x :: (xs ++ [x])
  have hchain : l.IsChain G.Adj := chain_of_edges l hs
  let q := Walk.ofSupport l (by simp [l]) hchain
  let p : G.Walk x x := q.copy rfl (List.getLast_concat (l := x :: xs))
  have hp : p.support = l :=
    (q.support_copy rfl (List.getLast_concat (l := x :: xs))).trans (Walk.support_ofSupport _ hchain)
  have hlen : 3 ≤ p.length := by
    have h := p.length_support
    rw [hp] at h
    simp [l] at h
    omega
  refine ⟨x, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, ?_⟩
  · rw [Walk.isPath_def, p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hp]
    change (xs ++ [x]).Nodup
    exact List.nodup_append_comm.mpr (by simpa only [List.singleton_append] using hn)
  · ext e
    rw [p.mem_edges_toSubgraph, Walk.edges_eq_zipWith_support, hp]
    simp [l, circEdges, pathEdges]

open scoped Classical in
private abbrev Piece {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
private lemma cycle_piece [Fintype V] {G : SimpleGraph V} {x : V} {p : G.Walk x x}
    (hp : p.IsCycle) : Piece p.toSubgraph.coe := by
  refine Or.inl ⟨p.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.property)

open scoped Classical in
private lemma edge_piece [Fintype V] {G : SimpleGraph V} {H : G.Subgraph} {e : Sym2 V}
    (he : H.edgeSet = {e}) : Piece H.coe := by
  right
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  calc H.coe.edgeSet.ncard = H.edgeSet.ncard := by
         rw [← H.image_coe_edgeSet_coe,
           Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
       _ = 1 := by rw [he, Set.ncard_singleton]

/-- A partial decomposition: the union is exactly `E`, and the number of pieces is at most `k`. -/
private def Realizable [Fintype V] (G : SimpleGraph V) (E : Edges V) (k : ℕ) : Prop :=
  open scoped Classical in
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, Piece H.coe) ∧
    (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
    (⋃ H ∈ D, H.edgeSet) = (E : Set (Sym2 V)) ∧ D.card ≤ k

open scoped Classical in
private lemma realize_one [Fintype V] {G : SimpleGraph V} (H : G.Subgraph) {E : Edges V}
    (h : Piece H.coe) (he : H.edgeSet = (E : Set (Sym2 V))) : Realizable G E 1 := by
  exact ⟨{H}, by simpa using h, by simp, by simpa using he, by simp⟩

private lemma realize_union [DecidableEq V] [Fintype V] {G : SimpleGraph V} {E F : Edges V}
    {k j : ℕ} (hE : Realizable G E k) (hF : Realizable G F j) (hd : Disjoint E F) :
    Realizable G (E ∪ F) (k + j) := by
  classical
  obtain ⟨D, hD, hdD, huD, hnD⟩ := hE
  obtain ⟨T, hT, hdT, huT, hnT⟩ := hF
  refine ⟨D ∪ T, ?_, ?_, ?_, (Finset.card_union_le ..).trans (add_le_add hnD hnT)⟩
  · intro H hH
    exact (Finset.mem_union.mp hH).elim (hD H) (hT H)
  · rw [Finset.coe_union]
    apply hdD.union hdT
    intro H hH J hJ _
    apply Set.disjoint_left.mpr
    intro e heH heJ
    exact Finset.disjoint_left.mp hd (huD ▸ Set.mem_iUnion₂_of_mem hH heH)
      (huT ▸ Set.mem_iUnion₂_of_mem hJ heJ)
  · change (⋃ H ∈ (↑(D ∪ T) : Set G.Subgraph), H.edgeSet) = _
    simp only [Finset.coe_union, Set.biUnion_union, Finset.mem_coe, huD, huT]

private lemma decode_pay [DecidableEq V] [Fintype V] {G : SimpleGraph V} {E : Edges V}
    {k : ℕ} (hp : Pay E k) (hs : (E : Set (Sym2 V)) ⊆ G.edgeSet) : Realizable G E k := by
  classical
  induction hp with
  | zero => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | single e =>
    induction e using Sym2.ind with
    | h a b =>
      have ha : G.Adj a b := hs (Finset.mem_singleton_self _)
      have he := edgeSet_subgraphOfAdj ha
      exact realize_one _ (edge_piece he) (by simp)
  | circ hc =>
    obtain ⟨x, p, hpc, hep⟩ := walk_of_circ hc hs
    exact realize_one p.toSubgraph (cycle_piece hpc) hep
  | add _ _ hd ihE ihF =>
    exact realize_union (ihE (fun _ he => hs (Finset.mem_union_left _ he)))
      (ihF (fun _ he => hs (Finset.mem_union_right _ he))) hd
  | mono _ hkj ih =>
    obtain ⟨D, hD, hd, hu, hn⟩ := ih hs
    exact ⟨D, hD, hd, hu, hn.trans hkj⟩

/- Pull certificates back along an embedding. The range condition is hereditary in the
edge set, and is needed for a cycle: none of its vertices may be lost under preimage. -/

variable {W : Type*}

private lemma map_pathEdges [DecidableEq V] [DecidableEq W] (f : V ↪ W) (l : List V) :
    (pathEdges l).map f.sym2Map = pathEdges (l.map f) := by
  simp only [pathEdges, List.toFinset, Finset.map_toFinset, Multiset.map_coe, List.map_zipWith,
    Function.Embedding.sym2Map_apply, Sym2.map_mk, ← List.map_tail, List.zipWith_map]

private lemma map_circEdges [DecidableEq V] [DecidableEq W] (f : V ↪ W) (a : V) (xs : List V) :
    (circEdges a xs).map f.sym2Map = circEdges (f a) (xs.map f) := by
  simpa only [circEdges, List.map_cons, List.map_append, List.map_nil] using
    map_pathEdges f (a :: (xs ++ [a]))

private lemma verts_in_range [DecidableEq W] (f : V ↪ W) {E : Edges W}
    (hr : (E : Set (Sym2 W)) ⊆ Set.range f.sym2Map) : (verts E : Set W) ⊆ Set.range f := by
  intro w hw
  obtain ⟨e, he, hwe⟩ := mem_verts.mp hw
  obtain ⟨d, rfl⟩ := hr he
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hwe
  exact ⟨v, hv⟩

/-- Every list entry before the last vertex is incident to the next edge. -/
private lemma mem_verts_before_last [DecidableEq V] (z : V) (l : List V) {v : V} (hv : v ∈ l) :
    v ∈ verts (pathEdges (l ++ [z])) := by
  induction l using List.twoStepInduction with
  | nil => simp at hv
  | singleton a =>
    obtain rfl := List.mem_singleton.mp hv
    exact mem_verts.mpr ⟨s(v,z), by simp [pathEdges], Sym2.mem_mk_left ..⟩
  | cons_cons a b l _ ih =>
    rw [List.cons_append, List.cons_append, pathEdges_step]
    rcases List.mem_cons.mp hv with rfl | hv
    · exact mem_verts.mpr ⟨_, Finset.mem_insert_self .., Sym2.mem_mk_left ..⟩
    · exact verts_mono (Finset.subset_insert ..) (ih b hv)

private lemma circ_preimage [DecidableEq V] [DecidableEq W] (f : V ↪ W) {C : Edges W}
    (hc : Circ C) (hr : (C : Set (Sym2 W)) ⊆ Set.range f.sym2Map) :
    Circ (C.preimage f.sym2Map f.sym2Map.injective.injOn) := by
  obtain ⟨x, xs, hn, hl, rfl⟩ := hc
  have hv : ∀ y ∈ x :: xs, y ∈ Set.range f :=
    fun _ hy => verts_in_range f hr (mem_verts_before_last x (x :: xs) hy)
  obtain ⟨a, rfl⟩ := hv x List.mem_cons_self
  have ht : xs ∈ Set.range (List.map f) := by
    rw [Set.range_list_map]
    exact fun _ hy => hv _ (List.mem_cons_of_mem _ hy)
  obtain ⟨ys, rfl⟩ := ht
  refine ⟨a, ys, List.Nodup.of_map f (l := a :: ys) hn, by simpa using hl, ?_⟩
  rw [← map_circEdges, Finset.preimage_map]

private lemma pay_preimage [DecidableEq V] [DecidableEq W] (f : V ↪ W) {E : Edges W} {k : ℕ}
    (hp : Pay E k) (hr : (E : Set (Sym2 W)) ⊆ Set.range f.sym2Map) :
    Pay (E.preimage f.sym2Map f.sym2Map.injective.injOn) k := by
  induction hp with
  | zero => rw [Finset.preimage_empty]; exact .zero
  | single e =>
    obtain ⟨a, rfl⟩ := hr (Finset.mem_singleton_self e)
    rw [← Finset.map_singleton f.sym2Map a, Finset.preimage_map]
    exact .single a
  | circ hc => exact .circ (circ_preimage f hc hr)
  | add _ _ hd ihE ihF =>
    rw [Finset.preimage_union]
    exact (ihE (fun _ he => hr (Finset.mem_union_left _ he))).add
      (ihF (fun _ he => hr (Finset.mem_union_right _ he))) (Finset.disjoint_preimage hd)
  | mono _ hkj ih => exact (ih hr).mono hkj

private lemma finite_pay [Fintype V] [DecidableEq V] {K : ℕ}
    (hK : ∀ E : Edges ℕ, Simple E → Pay E (K * (verts E).card)) (E : Edges V) (hE : Simple E) :
    Pay E (K * Fintype.card V) := by
  let f : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  let F := E.map f.sym2Map
  have hs : Simple F := by
    intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hz
    exact fun hd => hE e he ((Sym2.isDiag_map f.injective).mp hd)
  have hr : (F : Set (Sym2 ℕ)) ⊆ Set.range f.sym2Map := Finset.coe_map_subset_range ..
  have hv : verts F ⊆ Finset.univ.map f := by
    intro n hn
    obtain ⟨v, rfl⟩ := verts_in_range f hr hn
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hcard : (verts F).card ≤ Fintype.card V := by simpa using Finset.card_le_card hv
  have hp : Pay E (K * (verts F).card) := by
    simpa only [F, Finset.preimage_map] using pay_preimage f (hK F hs) hr
  exact hp.mono (Nat.mul_le_mul_left K hcard)

open Filter

open scoped Classical in
/-- A uniform linear `Pay` bound on natural-number edge sets gives finite simple graphs
an edge decomposition into cycles and single edges with the same linear bound. -/
theorem bridge.{u} (h : ∃ K : ℕ, ∀ E : Edges ℕ, Simple E → Pay E (K * (verts E).card)) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ H ∈ D, (fun A : SimpleGraph _ =>
            (A.Connected ∧ A.IsRegularOfDegree 2) ∨ A.edgeFinset.card = 1) H.coe) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨fun n => (K : ℝ) * (n : ℝ),
    (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).const_mul_left (K : ℝ), ?_⟩
  intro V _ _ G
  have hs : Simple G.edgeFinset := fun _ he => G.not_isDiag_of_mem_edgeFinset he
  obtain ⟨D, hD, hd, hu, hk⟩ := decode_pay (G := G) (finite_pay hK G.edgeFinset hs) (by simp)
  refine ⟨D, hD, ⟨hd, hu.trans G.coe_edgeFinset⟩, ?_⟩
  change (D.card : ℝ) ≤ (K : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hk

end EG184
