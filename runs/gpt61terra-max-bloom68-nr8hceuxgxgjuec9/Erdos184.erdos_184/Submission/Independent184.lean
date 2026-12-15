import Submission.Spec

/-! Independent checks of the exact Erdős 184 formulation. -/

open Filter SimpleGraph
open scoped Classical

namespace Erdos184.Independent

universe u

/-- Connectedness is not needed for the handshaking argument. -/
theorem two_regular_edge_count {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hr : G.IsRegularOfDegree 2) : G.edgeFinset.card = Fintype.card V := by
  have hh := G.sum_degrees_eq_twice_card_edges
  have hs : (∑ v : V, G.degree v) = Fintype.card V * 2 := by
    calc
      _ = ∑ _v : V, (2 : ℕ) := Finset.sum_congr rfl (fun v _ ↦ hr v)
      _ = Fintype.card V * 2 := by simp
  rw [hs] at hh
  omega

/-- An ordinary simple cycle walk gives an admissible piece. -/
theorem cycle_walk_is_admissible {V : Type u} [Fintype V] (G : SimpleGraph V)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    IsCycleOrEdge p.toSubgraph.coe := by
  left
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  intro w
  rw [Subgraph.coe_degree, Subgraph.degree]
  have h : (p.toSubgraph.neighborSet w.val).ncard = 2 :=
    hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using h

/-- Conversely, every finite connected 2-regular graph is the edge set of an
ordinary simple cycle walk. -/
theorem connected_two_regular_is_cycle {V : Type u} [Fintype V] (G : SimpleGraph V)
    [hl : G.LocallyFinite] (hc : G.Connected) (hr : @IsRegularOfDegree _ G hl 2) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph.edgeSet = G.edgeSet := by
  obtain ⟨v⟩ := hc.nonempty
  have hcycles : G.IsCycles := by
    intro x hx
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]
    exact hr x
  have hn : (G.neighborSet v).Nonempty := by
    have hpos : 0 < G.degree v := by rw [hr v]; omega
    obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp hpos
    exact ⟨w, hw⟩
  obtain ⟨p, hp, hv⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (ConnectedComponent.connectedComponentMk_mem (G := G) (v := v)) hn
  have hall : p.toSubgraph.verts = Set.univ := by
    rw [hv]
    ext x
    simp only [Set.mem_univ, iff_true, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hc x v)
  refine ⟨v, p, hp, ?_⟩
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [Subgraph.mem_edgeSet, mem_edgeSet]
    exact hp.adj_toSubgraph_iff_of_isCycles hcycles (by rw [hall]; trivial) y

/-- A cycle piece is precisely an ambient simple cycle at the level of edges. -/
theorem cycle_piece_is_ambient_cycle {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) [hl : H.coe.LocallyFinite] (hc : H.coe.Connected)
    (hr : @IsRegularOfDegree _ H.coe hl 2) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph.edgeSet = H.edgeSet := by
  obtain ⟨v, p, hp, he⟩ := connected_two_regular_is_cycle H.coe hc hr
  refine ⟨H.hom v, p.map H.hom, hp.map H.hom_injective, ?_⟩
  rw [Walk.toSubgraph_map, Subgraph.edgeSet_map, he]
  exact H.image_coe_edgeSet_coe



/-- Inclusion of a vertex subtype induces an injection on unordered edges, and
it preserves the edge set of a subgraph. -/
theorem subgraph_edge_count {V : Type u} (G : SimpleGraph V)
    (H : G.Subgraph) : H.edgeSet.ncard = H.coe.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]


/-- Standard pieces contain exactly the vertices and edges of a cycle walk or
of an individual edge; no extra isolated vertices are present. -/
def IsStandardPiece {V : Type u} (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph = H) ∨
  (∃ (v w : V) (h : G.Adj v w), G.subgraphOfAdj h = H)

/-- Every standard piece is allowed by the specification. -/
theorem standard_piece_is_admissible {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) (hs : IsStandardPiece G H) : IsCycleOrEdge H.coe := by
  rcases hs with ⟨v, p, hp, rfl⟩ | ⟨v, w, hadj, rfl⟩
  · exact cycle_walk_is_admissible G p hp
  · right
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ← subgraph_edge_count G]
    rw [edgeSet_subgraphOfAdj]
    simp

/-- Each formally allowed piece has the same edges as a standard piece. -/
theorem exists_standard_piece {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) (hg : IsCycleOrEdge H.coe) :
    ∃ K : G.Subgraph, IsStandardPiece G K ∧ K.edgeSet = H.edgeSet := by
  rcases hg with ⟨hc, hr⟩ | he
  · let hl : H.coe.LocallyFinite := fun x ↦
      @Subtype.fintype H.verts (fun w ↦ w ∈ H.coe.neighborSet x)
        (fun _ ↦ Classical.propDecidable _) inferInstance
    obtain ⟨v, p, hp, hE⟩ := @cycle_piece_is_ambient_cycle V _ G H hl hc hr
    exact ⟨p.toSubgraph, Or.inl ⟨v, p, hp, rfl⟩, hE⟩
  · have hcnt : H.edgeSet.ncard = 1 := by
      rw [subgraph_edge_count]
      rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
      exact he
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hcnt
    induction e using Sym2.ind with
    | h v w =>
      have hvw : G.Adj v w := by
        apply G.mem_edgeSet.mp
        apply H.edgeSet_subset
        rw [he]
        simp
      refine ⟨G.subgraphOfAdj hvw, Or.inr ⟨v, w, hvw, rfl⟩, ?_⟩
      rw [edgeSet_subgraphOfAdj, he]

private noncomputable def standardizePiece {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) : G.Subgraph :=
  if h : IsCycleOrEdge H.coe then Classical.choose (exists_standard_piece G H h) else ⊥

private theorem standardizePiece_props {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) (hg : IsCycleOrEdge H.coe) :
    IsStandardPiece G (standardizePiece G H) ∧ (standardizePiece G H).edgeSet = H.edgeSet := by
  dsimp only [standardizePiece]
  rw [dif_pos hg]
  exact Classical.choose_spec (exists_standard_piece G H hg)

/-- Any formal decomposition can be replaced by an ordinary decomposition,
without increasing the number of pieces. -/
theorem normalize_decomposition {V : Type u} [Fintype V] (G : SimpleGraph V)
    (D : Finset G.Subgraph) (hd : IsDecomposition G D)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) :
    ∃ D' : Finset G.Subgraph, (∀ H ∈ D', IsStandardPiece G H) ∧
      IsDecomposition G D' ∧ D'.card ≤ D.card := by
  refine ⟨D.image (standardizePiece G), ?_, ?_, Finset.card_image_le⟩
  · intro K hK
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
    exact (standardizePiece_props G H (hg H hH)).1
  · constructor
    · intro K hK L hL hKL
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hL
      have hne : H ≠ J := fun h ↦ hKL (congrArg (standardizePiece G) h)
      change Disjoint (standardizePiece G H).edgeSet (standardizePiece G J).edgeSet
      rw [(standardizePiece_props G H (hg H hH)).2,
        (standardizePiece_props G J (hg J hJ)).2]
      exact hd.1 hH hJ hne
    · ext e
      simp only [Set.mem_iUnion, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨H, hH, rfl⟩, he⟩
        rw [(standardizePiece_props G H (hg H hH)).2] at he
        exact H.edgeSet_subset he
      · intro he
        have hc : e ∈ ⋃ H ∈ D, H.edgeSet := hd.2.symm ▸ he
        simp only [Set.mem_iUnion] at hc
        obtain ⟨H, hH, heH⟩ := hc
        refine ⟨standardizePiece G H, ⟨H, hH, rfl⟩, ?_⟩
        rw [(standardizePiece_props G H (hg H hH)).2]
        exact heH


/-- Every allowed piece contains at most as many edges as the ambient number of
vertices: a cycle of length k contains k edges, a single-edge piece only one. -/
theorem piece_edge_budget {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) (h : IsCycleOrEdge H.coe) :
    H.edgeSet.ncard ≤ Fintype.card V := by
  have hv : Fintype.card H.verts ≤ Fintype.card V :=
    Fintype.card_le_of_injective (fun x : H.verts ↦ x.val) Subtype.val_injective
  rw [subgraph_edge_count G H]
  rcases h with ⟨_, hr⟩ | he
  · have hc := two_regular_edge_count H.coe hr
    rw [← Set.ncard_coe_finset, coe_edgeFinset] at hc
    rw [hc]
    exact hv
  · rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
    have hn : Nonempty H.verts := by
      obtain ⟨e, _⟩ := Set.nonempty_of_ncard_ne_zero (by omega : H.coe.edgeSet.ncard ≠ 0)
      induction e using Sym2.ind with
      | h x y => exact ⟨x⟩
    have hpos : 0 < Fintype.card H.verts := Fintype.card_pos_iff.mpr hn
    rw [he]
    omega

/-- A valid decomposition into q pieces covers at most n*q edges. -/
theorem decomposition_edge_budget {V : Type u} [Fintype V] (G : SimpleGraph V)
    (D : Finset G.Subgraph) (hgood : ∀ H ∈ D, IsCycleOrEdge H.coe)
    (hd : IsDecomposition G D) :
    G.edgeFinset.card ≤ D.card * Fintype.card V := by
  have hsum : G.edgeSet.ncard ≤ ∑ H ∈ D, H.edgeSet.ncard := by
    rw [← hd.2]
    exact D.set_ncard_biUnion_le (fun H ↦ H.edgeSet)
  have hsum' : (∑ H ∈ D, H.edgeSet.ncard) ≤ D.card * Fintype.card V := by
    calc
      _ ≤ ∑ _H ∈ D, Fintype.card V :=
        Finset.sum_le_sum (fun H hH ↦ piece_edge_budget G H (hgood H hH))
      _ = D.card * Fintype.card V := by simp
  have hc : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  exact hc ▸ hsum.trans hsum'


/-- Degrees add over the pieces of an edge partition. -/
theorem degree_sum_decomposition {V : Type u} [Fintype V] (G : SimpleGraph V)
    (D : Finset G.Subgraph) (hd : IsDecomposition G D) (v : V) :
    G.degree v = ∑ H ∈ D, (H.incidenceSet v).ncard := by
  have hi : G.degree v = (G.incidenceSet v).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_incidenceSet_eq_degree]
  have hcover : (⋃ H ∈ D, H.incidenceSet v) = G.incidenceSet v := by
    ext e
    simp only [Set.mem_iUnion, Subgraph.incidenceSet, incidenceSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨H, hH, he, hv⟩
      exact ⟨H.edgeSet_subset he, hv⟩
    · rintro ⟨he, hv⟩
      rw [← hd.2] at he
      simp only [Set.mem_iUnion] at he
      obtain ⟨H, hH, he⟩ := he
      exact ⟨H, hH, he, hv⟩
  have hdisj : (D : Set G.Subgraph).PairwiseDisjoint (fun H ↦ H.incidenceSet v) := by
    intro H hH K hK hne
    exact (hd.1 hH hK hne).mono (H.incidenceSet_subset v) (K.incidenceSet_subset v)
  have h := D.finite_toSet.ncard_biUnion (s := fun H ↦ H.incidenceSet v)
    (fun _ _ ↦ Set.toFinite _) hdisj
  rw [finsum_mem_eq_finite_toFinset_sum _ D.finite_toSet] at h
  have h' : (⋃ H ∈ D, H.incidenceSet v).ncard = ∑ H ∈ D, (H.incidenceSet v).ncard := by
    simpa only [Finset.mem_coe, Finset.finite_toSet_toFinset] using h
  rw [hcover] at h'
  exact hi.trans h'

/-- At every ambient vertex, a cycle piece contributes either zero or two
incident edges, including when the vertex is not in the piece. -/
theorem cycle_piece_even_incidence {V : Type u} [Fintype V] (G : SimpleGraph V)
    (H : G.Subgraph) [hl : H.coe.LocallyFinite]
    (hr : @IsRegularOfDegree _ H.coe hl 2) (v : V) :
    Even ((H.incidenceSet v).ncard) := by
  have hi : (H.incidenceSet v).ncard = H.spanningCoe.degree v := by
    have hset : H.incidenceSet v = H.spanningCoe.incidenceSet v := rfl
    rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_card, card_incidenceSet_eq_degree]
  rw [hi, Subgraph.degree_spanningCoe]
  by_cases hv : v ∈ H.verts
  · rw [← @Subgraph.coe_degree _ _ H ⟨v, hv⟩ (hl ⟨v, hv⟩) _, hr]
    norm_num
  · rw [Subgraph.degree_of_notMem_verts hv]
    norm_num

/-- Every odd-degree vertex must be incident to an individual-edge piece. -/
theorem odd_vertex_has_single_piece {V : Type u} [Fintype V] (G : SimpleGraph V)
    (D : Finset G.Subgraph) (hd : IsDecomposition G D)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) (v : V) (hv : Odd (G.degree v)) :
    ∃ H ∈ D, H.edgeSet.ncard = 1 ∧ (H.incidenceSet v).Nonempty := by
  by_contra! hnone
  have heven : ∀ H ∈ D, Even ((H.incidenceSet v).ncard) := by
    intro H hH
    rcases hg H hH with ⟨_, hr⟩ | he
    · let hl : H.coe.LocallyFinite := fun x ↦
        @Subtype.fintype H.verts (fun w ↦ w ∈ H.coe.neighborSet x)
          (fun _ ↦ Classical.propDecidable _) inferInstance
      exact @cycle_piece_even_incidence V _ G H hl hr v
    · have hcnt : H.edgeSet.ncard = 1 := by
        rw [subgraph_edge_count]
        rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
        exact he
      have hempty : H.incidenceSet v = ∅ := hnone H hH hcnt
      rw [hempty]
      norm_num
  have hs : Even (G.degree v) := by
    rw [degree_sum_decomposition G D hd v]
    exact Finset.even_sum _ heven
  exact (Nat.not_even_iff_odd.mpr hv) hs

/-- Every odd-degree vertex in an independent set forces a distinct edge piece. -/
theorem independent_odd_vertices_force_singles {V : Type u} [Fintype V]
    (G : SimpleGraph V) (D : Finset G.Subgraph) (hd : IsDecomposition G D)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) (S : Finset V)
    (hind : (S : Set V).Pairwise fun v w ↦ ¬ G.Adj v w)
    (hodd : ∀ v ∈ S, Odd (G.degree v)) :
    S.card ≤ (D.filter fun H ↦ H.edgeSet.ncard = 1).card := by
  let f : V → G.Subgraph := fun v ↦
    if hv : v ∈ S then Classical.choose (odd_vertex_has_single_piece G D hd hg v (hodd v hv))
    else ⊥
  have hf : ∀ v ∈ S, f v ∈ D ∧ (f v).edgeSet.ncard = 1 ∧
      ((f v).incidenceSet v).Nonempty := by
    intro v hv
    dsimp only [f]
    rw [dif_pos hv]
    exact Classical.choose_spec (odd_vertex_has_single_piece G D hd hg v (hodd v hv))
  apply Finset.card_le_card_of_injOn f
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter]
    exact ⟨(hf v hv).1, (hf v hv).2.1⟩
  · intro a ha b hb hab
    by_contra hne
    obtain ⟨_, hc, hia⟩ := hf a ha
    obtain ⟨_, _, hib⟩ := hf b hb
    rw [← hab] at hib
    obtain ⟨ea, hea⟩ := hia
    obtain ⟨eb, heb⟩ := hib
    obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hc
    have hea' : ea = e := by
      have h := hea.1
      rw [he] at h
      simpa using h
    have heb' : eb = e := by
      have h := heb.1
      rw [he] at h
      simpa using h
    subst ea
    subst eb
    have hia' : e ∈ G.incidenceSet a := (f a).incidenceSet_subset_incidenceSet a hea
    have hib' : e ∈ G.incidenceSet b := (f a).incidenceSet_subset_incidenceSet b heb
    exact (hind ha hb hne) (G.adj_of_mem_incidenceSet hne hia' hib')

/-- In a bipartite graph, a cycle piece uses at most twice the number of
vertices on either side. -/
theorem bipartite_cycle_piece_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) (hbip : G.IsBipartiteWith A B) (H : G.Subgraph)
    [hl : H.coe.LocallyFinite] (hr : @IsRegularOfDegree _ H.coe hl 2) :
    H.edgeSet.ncard ≤ 2 * A.card := by
  have hb : H.spanningCoe.IsBipartiteWith A B := by
    refine ⟨hbip.disjoint, ?_⟩
    intro v w hadj
    exact hbip.mem_of_adj (H.adj_sub hadj)
  have hdeg : ∀ v : V, H.spanningCoe.degree v ≤ 2 := by
    intro v
    rw [Subgraph.degree_spanningCoe]
    by_cases hv : v ∈ H.verts
    · rw [← @Subgraph.coe_degree _ _ H ⟨v, hv⟩ (hl ⟨v, hv⟩) _, hr]
    · rw [Subgraph.degree_of_notMem_verts hv]
      omega
  have hc : H.edgeSet.ncard = H.spanningCoe.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe]
  calc
    H.edgeSet.ncard = H.spanningCoe.edgeFinset.card := hc
    _ = ∑ v ∈ A, H.spanningCoe.degree v :=
      (isBipartiteWith_sum_degrees_eq_card_edges hb).symm
    _ ≤ ∑ _v ∈ A, (2 : ℕ) := Finset.sum_le_sum (fun v _ ↦ hdeg v)
    _ = 2 * A.card := by simp [Nat.mul_comm]

/-- Count a bipartite decomposition by separating the singleton-edge pieces
from the cycle pieces. -/
theorem bipartite_edge_budget {V : Type u} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) (hbip : G.IsBipartiteWith A B) (D : Finset G.Subgraph)
    (hd : IsDecomposition G D) (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) :
    G.edgeSet.ncard ≤
      (D.filter fun H ↦ H.edgeSet.ncard = 1).card +
        (2 * A.card) * (D.filter fun H ↦ H.edgeSet.ncard ≠ 1).card := by
  let p : G.Subgraph → Prop := fun H ↦ H.edgeSet.ncard = 1
  have hs : (∑ H ∈ D.filter p, H.edgeSet.ncard) = (D.filter p).card := by
    calc
      _ = ∑ _H ∈ D.filter p, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro H hH
        exact (Finset.mem_filter.mp hH).2
      _ = (D.filter p).card := by simp
  have hc : (∑ H ∈ D.filter (fun H ↦ ¬ p H), H.edgeSet.ncard) ≤
      (2 * A.card) * (D.filter (fun H ↦ ¬ p H)).card := by
    calc
      _ ≤ ∑ _H ∈ D.filter (fun H ↦ ¬ p H), (2 * A.card) := by
        apply Finset.sum_le_sum
        intro H hH
        obtain ⟨hHD, hHn⟩ := Finset.mem_filter.mp hH
        rcases hg H hHD with ⟨_, hr⟩ | he
        · let hl : H.coe.LocallyFinite := fun x ↦
            @Subtype.fintype H.verts (fun w ↦ w ∈ H.coe.neighborSet x)
              (fun _ ↦ Classical.propDecidable _) inferInstance
          exact @bipartite_cycle_piece_bound V _ G A B hbip H hl hr
        · have he' : H.edgeSet.ncard = 1 := by
            rw [subgraph_edge_count]
            rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
            exact he
          exact (hHn he').elim
      _ = (2 * A.card) * (D.filter (fun H ↦ ¬ p H)).card := by simp [Nat.mul_comm]
  have hsum : G.edgeSet.ncard ≤ ∑ H ∈ D, H.edgeSet.ncard := by
    rw [← hd.2]
    exact D.set_ncard_biUnion_le (fun H ↦ H.edgeSet)
  rw [← Finset.sum_filter_add_sum_filter_not D p (fun H ↦ H.edgeSet.ncard), hs] at hsum
  exact hsum.trans (Nat.add_le_add_left hc _)

/-- A bipartite graph with all possible edges and an odd-degree right side
needs at least `(3ab-b)/(2a)` pieces. -/
theorem bipartite_decomposition_lower_bound {V : Type u} [Fintype V]
    (G : SimpleGraph V) (A B : Finset V) (hbip : G.IsBipartiteWith A B)
    (ha : 1 ≤ A.card) (hodd : ∀ v ∈ B, Odd (G.degree v))
    (heq : G.edgeSet.ncard = A.card * B.card)
    (D : Finset G.Subgraph) (hd : IsDecomposition G D)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) :
    3 * A.card * B.card ≤ 2 * A.card * D.card + B.card := by
  have hind : (B : Set V).Pairwise fun v w ↦ ¬ G.Adj v w := by
    intro v hv w hw _ hadj
    rcases hbip.mem_of_adj hadj with ⟨hvA, _⟩ | ⟨_, hwA⟩
    · exact (Set.disjoint_left.mp hbip.disjoint hvA) hv
    · exact (Set.disjoint_left.mp hbip.disjoint hwA) hw
  have hsing := independent_odd_vertices_force_singles G D hd hg B hind hodd
  have hbudget := bipartite_edge_budget G A B hbip D hd hg
  rw [heq] at hbudget
  have hparts := Finset.card_filter_add_card_filter_not (s := D)
    (fun H : G.Subgraph ↦ H.edgeSet.ncard = 1)
  have hrA : (1 : ℝ) ≤ A.card := by exact_mod_cast ha
  have hrS : (B.card : ℝ) ≤ (D.filter fun H ↦ H.edgeSet.ncard = 1).card := by
    exact_mod_cast hsing
  have hrE : (A.card : ℝ) * B.card ≤
      (D.filter fun H ↦ H.edgeSet.ncard = 1).card +
      (2 * (A.card : ℝ)) * (D.filter fun H ↦ H.edgeSet.ncard ≠ 1).card := by
    exact_mod_cast hbudget
  have hrQ : ((D.filter fun H ↦ H.edgeSet.ncard = 1).card : ℝ) +
      ((D.filter fun H ↦ H.edgeSet.ncard ≠ 1).card : ℝ) = D.card := by
    exact_mod_cast hparts
  have hscaled := mul_le_mul_of_nonneg_left hrS (show (0 : ℝ) ≤ 2 * A.card - 1 by linarith)
  have hout : (3 : ℝ) * A.card * B.card ≤ 2 * A.card * D.card + B.card := by
    nlinarith
  exact_mod_cast hout

private def leftPart (X Y : Type u) [Fintype X] : Finset (X ⊕ Y) :=
  Finset.univ.map Function.Embedding.inl

private def rightPart (X Y : Type u) [Fintype Y] : Finset (X ⊕ Y) :=
  Finset.univ.map Function.Embedding.inr

private theorem leftPart_card (X Y : Type u) [Fintype X] :
    (leftPart X Y).card = Fintype.card X := by simp [leftPart]

private theorem rightPart_card (X Y : Type u) [Fintype Y] :
    (rightPart X Y).card = Fintype.card Y := by simp [rightPart]

private theorem complete_bipartite_parts (X Y : Type u) [Fintype X] [Fintype Y] :
    (completeBipartiteGraph X Y).IsBipartiteWith (leftPart X Y) (rightPart X Y) := by
  constructor
  · rw [Set.disjoint_left]
    intro v hv hw
    simp [leftPart, rightPart] at hv hw
    obtain ⟨x, rfl⟩ := hv
    cases hw with
    | intro y h => cases h
  · intro v w hadj
    cases v <;> cases w <;>
      simp_all [completeBipartiteGraph_adj, leftPart, rightPart]

private theorem complete_bipartite_right_degree (X Y : Type u) [Fintype X] [Fintype Y]
    (y : Y) : (completeBipartiteGraph X Y).degree (Sum.inr y) = Fintype.card X := by
  let G := completeBipartiteGraph X Y
  have hn : G.neighborSet (Sum.inr y) = Set.range (Sum.inl : X → X ⊕ Y) := by
    ext z
    cases z <;> simp [G, neighborSet, completeBipartiteGraph_adj]
  have he : (G.neighborSet (Sum.inr y)).ncard = Fintype.card X := by
    rw [hn, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree] at he
  exact he

private theorem complete_bipartite_edge_count (X Y : Type u) [Fintype X] [Fintype Y] :
    (completeBipartiteGraph X Y).edgeSet.ncard = Fintype.card X * Fintype.card Y := by
  rw [edgeSet_completeBipartiteGraph, Set.ncard_range_of_injective]
  · simp [Nat.card_eq_fintype_card]
  · intro p q he
    rcases p with ⟨x, y⟩
    rcases q with ⟨x', y'⟩
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at he
    rcases he with h | h
    · simp_all
    · cases h.1

/-- Complete bipartite graphs with an odd left part give the explicit lower
bound used in the classical `3n/2` construction. -/
theorem complete_bipartite_lower_bound {X Y : Type u} [Fintype X] [Fintype Y]
    (hodd : Odd (Fintype.card X)) (D : Finset (completeBipartiteGraph X Y).Subgraph)
    (hd : IsDecomposition (completeBipartiteGraph X Y) D)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) :
    3 * Fintype.card X * Fintype.card Y ≤
      2 * Fintype.card X * D.card + Fintype.card Y := by
  have hpos : 1 ≤ (leftPart X Y).card := by
    rw [leftPart_card]
    exact hodd.pos
  have hodd' : ∀ v ∈ rightPart X Y, Odd ((completeBipartiteGraph X Y).degree v) := by
    intro v hv
    simp [rightPart] at hv
    obtain ⟨y, rfl⟩ := hv
    rw [complete_bipartite_right_degree]
    exact hodd
  have heq : (completeBipartiteGraph X Y).edgeSet.ncard =
      (leftPart X Y).card * (rightPart X Y).card := by
    rw [leftPart_card, rightPart_card, complete_bipartite_edge_count]
  have hbound := bipartite_decomposition_lower_bound (completeBipartiteGraph X Y)
    (leftPart X Y) (rightPart X Y) (complete_bipartite_parts X Y) hpos hodd' heq D hd hg
  simpa [leftPart_card, rightPart_card] using hbound

/-- A concrete finite graph on 30 vertices requires at least 35 pieces. -/
theorem K5_25_requires_35
    (D : Finset (completeBipartiteGraph (Fin 5) (Fin 25)).Subgraph)
    (hd : IsDecomposition (completeBipartiteGraph (Fin 5) (Fin 25)) D)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) : 35 ≤ D.card := by
  have ho : Odd (Fintype.card (Fin 5)) := by norm_num
  have hb := complete_bipartite_lower_bound ho D hd hg
  norm_num at hb
  omega










/-- A cycle piece cannot lie inside a forest: a connected acyclic graph has
one fewer edge than vertices, whereas a 2-regular one has the same number. -/
theorem acyclic_good_piece_one_edge {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ha : G.IsAcyclic) (H : G.Subgraph) (hg : IsCycleOrEdge H.coe) :
    H.edgeSet.ncard = 1 := by
  rcases hg with ⟨hc, hr⟩ | he
  · have ht : H.coe.IsTree := ⟨hc, ha.subgraph H⟩
    have htcard := ht.card_edgeFinset
    have hrcard := two_regular_edge_count H.coe hr
    rw [← Set.ncard_coe_finset, coe_edgeFinset] at htcard hrcard
    omega
  · rw [subgraph_edge_count]
    rw [← Set.ncard_coe_finset, coe_edgeFinset] at he
    exact he

/-- Every edge of a forest must appear as a separate piece in any decomposition. -/
theorem acyclic_decomposition_lower_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    (ha : G.IsAcyclic) (D : Finset G.Subgraph)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) (hd : IsDecomposition G D) :
    G.edgeFinset.card ≤ D.card := by
  have hsum : G.edgeSet.ncard ≤ ∑ H ∈ D, H.edgeSet.ncard := by
    rw [← hd.2]
    exact D.set_ncard_biUnion_le (fun H ↦ H.edgeSet)
  have hsum' : (∑ H ∈ D, H.edgeSet.ncard) = D.card := by
    calc
      _ = ∑ _H ∈ D, (1 : ℕ) :=
        Finset.sum_congr rfl (fun H hH ↦ acyclic_good_piece_one_edge G ha H (hg H hH))
      _ = D.card := by simp
  have hc : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  rw [hc]
  exact hsum.trans_eq hsum'


/-- A complete graph on n+1 vertices forces at least n/2 pieces; so the
requested order cannot be improved to o(n), even for complete graphs. -/
theorem complete_graph_lower_bound_of_card {V : Type u} [Fintype V] (n : ℕ)
    (hv : Fintype.card V = n + 1)
    (D : Finset (⊤ : SimpleGraph V).Subgraph)
    (hgood : ∀ H ∈ D, IsCycleOrEdge H.coe)
    (hd : IsDecomposition (⊤ : SimpleGraph V) D) : n ≤ 2 * D.card := by
  have hbudget := decomposition_edge_budget (⊤ : SimpleGraph V) D hgood hd
  have htop := card_edgeFinset_top_eq_card_choose_two (V := V)
  rw [hv] at hbudget htop
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at hbudget htop
  rw [htop] at hbudget
  have hchoose : (n + 1).choose 2 * 2 = (n + 1) * n := by
    rw [Nat.choose_two_right,
      Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self (n + 1))]
    simp
  have htwo := Nat.mul_le_mul_right 2 hbudget
  rw [hchoose] at htwo
  have hmul : (n + 1) * n ≤ (n + 1) * (2 * D.card) := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using htwo
  exact Nat.le_of_mul_le_mul_left hmul (by omega)



/-- A formulation with an everywhere-linear bound and positive real constant. -/
def UniformLinearBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)

/-- Any global linear constant must be at least one half. -/
theorem uniform_constant_ge_half {C : ℝ}
    (hg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)) :
    (1 : ℝ) / 2 ≤ C := by
  by_contra hC
  have hpos : (0 : ℝ) < 1 - 2 * C := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - 2 * C))
  have hn' : (1 : ℝ) < (n : ℝ) * (1 - 2 * C) := (div_lt_iff₀ hpos).mp hn
  let V := ULift.{u} (Fin (n + 1))
  have hcard : Fintype.card V = n + 1 := by simp [V]
  obtain ⟨D, hgood, hdecomp, hbound⟩ := hg (⊤ : SimpleGraph V)
  have hlow : (n : ℝ) ≤ 2 * (D.card : ℝ) := by
    exact_mod_cast complete_graph_lower_bound_of_card n hcard D hgood hdecomp
  rw [hcard] at hbound
  simp only [Nat.cast_add, Nat.cast_one] at hbound
  nlinarith

/-- Star graphs force any uniform linear constant to be at least one. -/
theorem uniform_constant_ge_one {C : ℝ}
    (hg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)) :
    (1 : ℝ) ≤ C := by
  by_contra hC
  have hpos : (0 : ℝ) < 1 - C := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - C))
  have hn' : (1 : ℝ) < (n : ℝ) * (1 - C) := (div_lt_iff₀ hpos).mp hn
  let V := ULift.{u} (Fin (n + 1))
  have hcard : Fintype.card V = n + 1 := by simp [V]
  let r : V := ULift.up (0 : Fin (n + 1))
  let G : SimpleGraph V := starGraph r
  have ht : G.IsTree := isTree_starGraph r
  obtain ⟨D, hgood, hdecomp, hbound⟩ := hg G
  have hlow := acyclic_decomposition_lower_bound G ht.isAcyclic D hgood hdecomp
  have htree := ht.card_edgeFinset
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at hlow htree
  rw [hcard] at htree hbound
  have hnat : n ≤ D.card := by omega
  have hreal : (n : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hnat
  simp only [Nat.cast_add, Nat.cast_one] at hbound
  nlinarith

/-- The `K_{a,a²}` family (with odd `a`) forces any uniform linear constant
to be at least `3/2`.  This is still linear, so it is not a counterexample to
the specification's big-O bound. -/
theorem uniform_constant_ge_three_halves {C : ℝ}
    (hg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)) :
    (3 : ℝ) / 2 ≤ C := by
  by_contra hC
  have hgap : (0 : ℝ) < (3 : ℝ) / 2 - C := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ((3 : ℝ) / 2 - C))
  have hk' : (2 : ℝ) < (k : ℝ) * ((3 : ℝ) / 2 - C) := (div_lt_iff₀ hgap).mp hk
  let a : ℕ := 2 * k + 1
  have ha : (0 : ℝ) < a := by dsimp [a]; positivity
  have hak : (k : ℝ) ≤ (a : ℝ) + 1 := by dsimp [a]; push_cast; linarith
  have hlarge : (2 : ℝ) < ((a : ℝ) + 1) * ((3 : ℝ) / 2 - C) :=
    hk'.trans_le (mul_le_mul_of_nonneg_right hak hgap.le)
  let X := ULift.{u} (Fin a)
  let Y := ULift.{u} (Fin (a * a))
  have hX : Fintype.card X = a := by simp [X]
  have hY : Fintype.card Y = a * a := by simp [Y]
  have hodd : Odd (Fintype.card X) := by
    rw [hX]
    dsimp [a]
    exact ⟨k, by omega⟩
  obtain ⟨D, hgood, hdecomp, hbound⟩ := hg (completeBipartiteGraph X Y)
  have hlow := complete_bipartite_lower_bound hodd D hdecomp hgood
  rw [hX, hY] at hlow
  have hlowR : (3 : ℝ) * a * (a * a : ℕ) ≤
      2 * (a : ℝ) * D.card + (a * a : ℕ) := by
    exact_mod_cast hlow
  have hXY : Fintype.card (X ⊕ Y) = a + a * a := by simp [hX, hY]
  rw [hXY] at hbound
  push_cast at hlowR hbound
  have hfirst : (a : ℝ) * ((3 * (a : ℝ) - 1) * a) ≤ (a : ℝ) * (2 * D.card) := by
    nlinarith [hlowR]
  have hfirst' : (3 * (a : ℝ) - 1) * a ≤ 2 * D.card := le_of_mul_le_mul_left hfirst ha
  have hsecond : (a : ℝ) * (3 * (a : ℝ) - 1) ≤
      (a : ℝ) * (2 * C * ((a : ℝ) + 1)) := by
    nlinarith [hfirst', hbound]
  have hsecond' : 3 * (a : ℝ) - 1 ≤ 2 * C * ((a : ℝ) + 1) :=
    le_of_mul_le_mul_left hsecond ha
  nlinarith [hlarge]

/-- Any bound that works for all graphs must satisfy `f 30 ≥ 35`. -/
theorem any_bound_at_thirty {f : ℕ → ℝ}
    (hg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V)) :
    (35 : ℝ) ≤ f 30 := by
  let X := ULift.{u} (Fin 5)
  let Y := ULift.{u} (Fin 25)
  have hX : Fintype.card X = 5 := by simp [X]
  have hY : Fintype.card Y = 25 := by simp [Y]
  have hodd : Odd (Fintype.card X) := by rw [hX]; norm_num
  obtain ⟨D, hgood, hdecomp, hbound⟩ := hg (completeBipartiteGraph X Y)
  have hlow := complete_bipartite_lower_bound hodd D hdecomp hgood
  rw [hX, hY] at hlow
  have hsize : 35 ≤ D.card := by omega
  have hreal : (35 : ℝ) ≤ D.card := by exact_mod_cast hsize
  have hcard : Fintype.card (X ⊕ Y) = 30 := by simp [hX, hY]
  rw [hcard] at hbound
  exact hreal.trans hbound

/-- The big-O formulation is equivalent to one fixed, global linear constant.
The empty vertex type can always use the empty decomposition. -/
theorem iff_uniform_linear_bound :
    (type_of% @Erdos184.erdos_184.{u}) ↔ UniformLinearBound.{u} := by
  constructor
  · rintro ⟨f, hf, hg⟩
    obtain ⟨C, hC, hbound⟩ := Asymptotics.bound_of_isBigO_nat_atTop hf
    refine ⟨C, hC, ?_⟩
    intro V hV hd G
    by_cases h : Nonempty V
    · have hn : (Fintype.card V : ℝ) ≠ 0 := by
        exact_mod_cast (@Fintype.card_ne_zero V hV h)
      obtain ⟨D, hgood, hdecomp, hD⟩ := hg G
      refine ⟨D, hgood, hdecomp, hD.trans ?_⟩
      calc
        f (Fintype.card V) ≤ ‖f (Fintype.card V)‖ := le_abs_self _
        _ ≤ C * ‖(Fintype.card V : ℝ)‖ := hbound hn
        _ = C * (Fintype.card V : ℝ) := by simp
    · have he : G.edgeSet = ∅ := by
        ext e
        induction e using Sym2.ind with
        | h v w => exact (h ⟨v⟩).elim
      refine ⟨∅, by simp, ?_, ?_⟩
      · simp [IsDecomposition, he]
      · simp only [Finset.card_empty, Nat.cast_zero]
        positivity
  · rintro ⟨C, hC, hg⟩
    refine ⟨fun n : ℕ ↦ C * (n : ℝ), ?_, ?_⟩
    · apply Asymptotics.IsBigO.of_bound C
      filter_upwards [] with n
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hC,
        abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · exact hg

/-- The ordinary formulation: a uniform linear bound using only simple cycle
walks and individual edges as canonical subgraphs. -/
def StandardLinearBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsStandardPiece G H) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)

/-- The exact specification has the same content as the classical linear
cycle-and-edge decomposition conjecture. -/
theorem iff_standard_linear_bound :
    (type_of% @Erdos184.erdos_184.{u}) ↔ StandardLinearBound.{u} := by
  rw [iff_uniform_linear_bound]
  constructor
  · rintro ⟨C, hC, hg⟩
    refine ⟨C, hC, ?_⟩
    intro V _ _ G
    obtain ⟨D, hgood, hd, hbound⟩ := hg G
    obtain ⟨D', hgood', hd', hsize⟩ := normalize_decomposition G D hd hgood
    refine ⟨D', hgood', hd', ?_⟩
    have hsize' : (D'.card : ℝ) ≤ D.card := by exact_mod_cast hsize
    exact hsize'.trans hbound
  · rintro ⟨C, hC, hg⟩
    refine ⟨C, hC, ?_⟩
    intro V _ _ G
    obtain ⟨D, hgood, hd, hbound⟩ := hg G
    refine ⟨D, ?_, hd, hbound⟩
    intro H hH
    exact standard_piece_is_admissible G H (hgood H hH)

/-- For each odd a, the universal bound is at least the exact number required
by the K_{a,a²} example, at order a+a². -/
theorem quadratic_order_bound {f : ℕ → ℝ}
    (hg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V))
    (a : ℕ) (ha : Odd a) :
    ((3 : ℝ) * (a : ℝ)^2 - a) / 2 ≤ f (a + a * a) := by
  let X := ULift.{u} (Fin a)
  let Y := ULift.{u} (Fin (a * a))
  have hX : Fintype.card X = a := by simp [X]
  have hY : Fintype.card Y = a * a := by simp [Y]
  have hodd : Odd (Fintype.card X) := by rw [hX]; exact ha
  obtain ⟨D, hgood, hdecomp, hbound⟩ := hg (completeBipartiteGraph X Y)
  have hlow := complete_bipartite_lower_bound hodd D hdecomp hgood
  rw [hX, hY] at hlow
  have hlowR : (3 : ℝ) * a * (a * a : ℕ) ≤
      2 * (a : ℝ) * D.card + (a * a : ℕ) := by
    exact_mod_cast hlow
  have hXY : Fintype.card (X ⊕ Y) = a + a * a := by simp [hX, hY]
  rw [hXY] at hbound
  push_cast at hlowR
  have hap : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hfirst : (a : ℝ) * ((3 * (a : ℝ) - 1) * a) ≤ (a : ℝ) * (2 * D.card) := by
    nlinarith [hlowR]
  have hfirst' : (3 * (a : ℝ) - 1) * a ≤ 2 * D.card :=
    le_of_mul_le_mul_left hfirst hap
  nlinarith [hfirst', hbound]

/-- Every viable f exceeds Cn at arbitrarily large orders whenever C < 3/2.
Thus the constant lower bound is genuinely asymptotic. -/
theorem witness_exceeds_smaller_slope_arbitrarily_late {f : ℕ → ℝ}
    (hg : ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ f (Fintype.card V))
    (C : ℝ) (hC : C < (3 : ℝ) / 2) (N : ℕ) :
    ∃ n ≥ N, C * (n : ℝ) < f n := by
  have hgap : (0 : ℝ) < (3 : ℝ) / 2 - C := by linarith
  obtain ⟨k0, hk0⟩ := exists_nat_gt (2 / ((3 : ℝ) / 2 - C))
  have hk0' : (2 : ℝ) < (k0 : ℝ) * ((3 : ℝ) / 2 - C) :=
    (div_lt_iff₀ hgap).mp hk0
  let k := k0 + N
  have hk : (2 : ℝ) < (k : ℝ) * ((3 : ℝ) / 2 - C) := by
    dsimp [k]
    push_cast
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by positivity) hgap.le]
  let a : ℕ := 2 * k + 1
  have ha : (0 : ℝ) < a := by dsimp [a]; positivity
  have hodd : Odd a := by dsimp [a]; exact ⟨k, by omega⟩
  have hak : (k : ℝ) ≤ (a : ℝ) + 1 := by dsimp [a]; push_cast; linarith
  have hlarge : (2 : ℝ) < ((a : ℝ) + 1) * ((3 : ℝ) / 2 - C) :=
    hk.trans_le (mul_le_mul_of_nonneg_right hak hgap.le)
  have hmult := mul_pos ha (show (0 : ℝ) < ((a : ℝ) + 1) * ((3 : ℝ) / 2 - C) - 2 by linarith)
  have hslope : C * ((a : ℝ) + (a : ℝ)^2) < ((3 : ℝ) * (a : ℝ)^2 - a) / 2 := by
    nlinarith [hmult]
  have hbound := quadratic_order_bound hg a hodd
  refine ⟨a + a * a, ?_, ?_⟩
  · dsimp [a, k]
    nlinarith
  · push_cast
    nlinarith [hslope, hbound]

#print axioms two_regular_edge_count
#print axioms cycle_walk_is_admissible
#print axioms connected_two_regular_is_cycle
#print axioms cycle_piece_is_ambient_cycle
#print axioms subgraph_edge_count
#print axioms standard_piece_is_admissible
#print axioms exists_standard_piece
#print axioms normalize_decomposition
#print axioms degree_sum_decomposition
#print axioms independent_odd_vertices_force_singles
#print axioms bipartite_cycle_piece_bound
#print axioms bipartite_edge_budget
#print axioms bipartite_decomposition_lower_bound
#print axioms complete_bipartite_lower_bound
#print axioms K5_25_requires_35
#print axioms uniform_constant_ge_three_halves
#print axioms any_bound_at_thirty
#print axioms quadratic_order_bound
#print axioms witness_exceeds_smaller_slope_arbitrarily_late
#print axioms iff_uniform_linear_bound
#print axioms iff_standard_linear_bound

end Erdos184.Independent
