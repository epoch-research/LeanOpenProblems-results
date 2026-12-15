import Submission.Spec

/-!
Sanity checks for the formulation of Erdős problem 184.

None of the proofs below use either of the `sorry` declarations in `Submission.Spec`.
In particular, an all-single-edge decomposition exists for every finite graph, so
isolated vertices do not obstruct the decomposition property.
-/

open SimpleGraph

namespace Erdos184.CounterexampleAnalysis

-- Match the classical finite-subtype instances used in the specification.
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- The zero-piece decomposition exists exactly for an edgeless graph, irrespective
of how many (possibly isolated) vertices the graph has. -/
theorem empty_decomposition_iff : IsDecomposition G ∅ ↔ G = ⊥ := by
  simp [IsDecomposition, Set.PairwiseDisjoint, Set.Pairwise]
  exact eq_comm.trans edgeSet_eq_empty

/-- Coercing a subgraph to its own vertex type preserves the number of edges. -/
theorem coe_edge_count (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset,
    ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- Edge cardinality does not depend on the chosen `Fintype` instance. -/
theorem edge_count (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

/-- Each edge of a graph is the entire edge set of a suitable subgraph. -/
theorem exists_single_edge_subgraph (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = {e} ∧ H.verts = H.support := by
  induction e using Sym2.ind with
  | h u v =>
    have hadj : G.Adj u v := (G.mem_edgeSet).mp he
    refine ⟨G.subgraphOfAdj hadj, edgeSet_subgraphOfAdj hadj, ?_⟩
    rw [subgraphOfAdj_verts, support_subgraphOfAdj]

/-- A chosen subgraph consisting of exactly the specified edge. -/
noncomputable def edgePiece (e : G.edgeSet) : G.Subgraph :=
  Classical.choose (exists_single_edge_subgraph G e e.property)

@[simp]
theorem edgePiece_edgeSet (e : G.edgeSet) : (edgePiece G e).edgeSet = {e.val} :=
  (Classical.choose_spec (exists_single_edge_subgraph G e e.property)).1

/-- No vertex outside the endpoints of the chosen edge is included. -/
theorem edgePiece_no_isolated (e : G.edgeSet) :
    (edgePiece G e).verts = (edgePiece G e).support :=
  (Classical.choose_spec (exists_single_edge_subgraph G e e.property)).2

theorem edgePiece_injective : Function.Injective (edgePiece G) := by
  intro e e' heq
  apply Subtype.ext
  have hset : ({e.val} : Set (Sym2 V)) = {e'.val} :=
    (edgePiece_edgeSet G e).symm.trans
      ((congrArg Subgraph.edgeSet heq).trans (edgePiece_edgeSet G e'))
  exact Set.singleton_injective hset

/-- The family of one-edge pieces. -/
noncomputable def edgePieces [Fintype V] : Finset G.Subgraph :=
  Finset.univ.image (edgePiece G)

/-- Every finite graph has an edge decomposition, without requiring isolated
vertices to occur in any piece. -/
theorem edgePieces_isDecomposition [Fintype V] : IsDecomposition G (edgePieces G) := by
  constructor
  · intro H hH K hK hHK
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (edgePiece G e).edgeSet (edgePiece G e').edgeSet
    rw [edgePiece_edgeSet, edgePiece_edgeSet, Set.disjoint_singleton]
    intro heq
    apply hHK
    exact congrArg (edgePiece G) (Subtype.ext heq)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, hH, he⟩
      exact H.edgeSet_subset he
    · intro he
      let ee : G.edgeSet := ⟨e, he⟩
      refine ⟨edgePiece G ee, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨ee, Finset.mem_univ _, rfl⟩
      · simp [ee]

theorem edgePieces_are_edges [Fintype V] :
    ∀ H ∈ edgePieces G, IsCycleOrEdge H.coe := by
  intro H hH
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hH
  right
  rw [coe_edge_count G, edgePiece_edgeSet]
  simp

/-- Every chosen edge piece contains exactly its edge endpoints, with no
isolated vertices. -/
theorem edgePieces_no_isolated [Fintype V] :
    ∀ H ∈ edgePieces G, H.verts = H.support := by
  intro H hH
  obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hH
  exact edgePiece_no_isolated G e

/-- An isolated vertex of the ambient graph need not appear in any piece. -/
theorem edgePieces_omit_globally_isolated [Fintype V] (v : V)
    (hv : ∀ w, ¬ G.Adj v w) : ∀ H ∈ edgePieces G, v ∉ H.verts := by
  intro H hH hvH
  rw [edgePieces_no_isolated G H hH] at hvH
  obtain ⟨w, hw⟩ := (Subgraph.mem_support H).mp hvH
  exact hv w (H.adj_sub hw)

theorem edgePieces_card [Fintype V] : (edgePieces G).card = G.edgeFinset.card := by
  calc
    (edgePieces G).card = (Finset.univ : Finset G.edgeSet).card :=
      Finset.card_image_of_injective _ (edgePiece_injective G)
    _ = G.edgeFinset.card := G.edgeSet_univ_card

/-- Thus a uniform *quadratic* bound follows for the specification.  This does
not prove the requested linear bound. -/
theorem all_graphs_have_quadratic_decomposition [Fintype V] :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (Fintype.card V).choose 2 := by
  refine ⟨edgePieces G, edgePieces_are_edges G, edgePieces_isDecomposition G, ?_⟩
  rw [edgePieces_card G]
  exact card_edgeFinset_le_card_choose_two

/-- No edgeless graph is a cycle or an edge.  In particular, connectedness does
not hold vacuously on the empty vertex type. -/
theorem empty_graph_not_cycle_or_edge [Fintype V] :
    ¬ IsCycleOrEdge (⊥ : SimpleGraph V) := by
  rintro (⟨hc, hr⟩ | he)
  · obtain ⟨v⟩ := hc.nonempty
    have hv := hr v
    simp [SimpleGraph.degree] at hv
  · rw [edge_count, edgeSet_bot] at he
    simp at he

/-- Every admissible subgraph contains at least one actual edge. -/
theorem qualifying_subgraph_has_edge [Fintype V] (H : G.Subgraph)
    (h : IsCycleOrEdge H.coe) : H.edgeSet.Nonempty := by
  by_contra hn
  have hempty : H.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  have hcoe_empty : H.coe.edgeSet = ∅ := by
    rw [Subgraph.edgeSet_coe, hempty]
    simp
  have hcoe_bot : H.coe = ⊥ := edgeSet_eq_empty.mp hcoe_empty
  rw [hcoe_bot] at h
  exact empty_graph_not_cycle_or_edge h

/-- A connected 2-regular simple graph has at least three vertices, excluding
empty, singleton, and two-vertex "cycles". -/
theorem connected_two_regular_card [Fintype V] (hc : G.Connected)
    (hr : G.IsRegularOfDegree 2) : 3 ≤ Fintype.card V := by
  obtain ⟨v⟩ := hc.nonempty
  have hv := G.degree_lt_card_verts v
  rw [hr v] at hv
  omega

/-- For every finite cutoff, a single big-O-linear function bounds all graphs
up to that order.  Thus no isolated example, or finite set of graph orders, can
by itself refute the existence of the asymptotic bound. -/
theorem bounded_order_admits_linear_bound (N : ℕ) :
    ∃ f : ℕ → ℝ,
      (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {W : Type*} [Fintype W] [DecidableEq W] (K : SimpleGraph W),
        Fintype.card W ≤ N →
        ∃ D : Finset K.Subgraph,
          (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition K D ∧
          (D.card : ℝ) ≤ f (Fintype.card W) := by
  refine ⟨fun _ ↦ ((N.choose 2 : ℕ) : ℝ), ?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound ((N.choose 2 : ℕ) : ℝ)
    apply Filter.eventually_atTop.mpr
    refine ⟨1, fun n hn ↦ ?_⟩
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hN : (0 : ℝ) ≤ (N.choose 2 : ℕ) := Nat.cast_nonneg _
    simpa [Real.norm_eq_abs, abs_of_nonneg hN,
      abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] using
        mul_le_mul_of_nonneg_left hn' hN
  · intro W _ _ K hW
    obtain ⟨D, hgood, hdecomp, hcard⟩ := all_graphs_have_quadratic_decomposition K
    refine ⟨D, hgood, hdecomp, ?_⟩
    change (D.card : ℝ) ≤ ((N.choose 2 : ℕ) : ℝ)
    exact_mod_cast hcard.trans (Nat.choose_le_choose 2 hW)

/-- A graph with one edge and one isolated vertex satisfies `IsCycleOrEdge`
even though it is not connected.  This permissiveness cannot invalidate the
existence theorem. -/
def edgeWithIsolate : SimpleGraph (Fin 3) := edge 0 1

theorem disconnected_one_edge_qualifies :
    IsCycleOrEdge edgeWithIsolate ∧ ¬ edgeWithIsolate.Connected := by
  constructor
  · right
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard, edgeWithIsolate,
      edgeSet_edge_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    simp
  · intro hconnected
    have hs : (2 : Fin 3) ∈ edgeWithIsolate.support :=
      mem_support_of_reachable (by decide : (2 : Fin 3) ≠ 0)
        (hconnected (2 : Fin 3) (0 : Fin 3))
    obtain ⟨v, hv⟩ := (mem_support edgeWithIsolate).mp hs
    simp [edgeWithIsolate, edge_adj] at hv

/-- The same example as an actual subgraph, using `Subgraph.coe` as in Spec. -/
theorem disconnected_one_edge_subgraph_qualifies :
    IsCycleOrEdge (⊤ : edgeWithIsolate.Subgraph).coe ∧
      ¬ (⊤ : edgeWithIsolate.Subgraph).coe.Connected := by
  constructor
  · right
    rw [coe_edge_count edgeWithIsolate, Subgraph.edgeSet_top, edgeWithIsolate,
      edgeSet_edge_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    simp
  · intro hc
    apply disconnected_one_edge_qualifies.2
    exact (Subgraph.topIso (G := edgeWithIsolate)).connected_iff.mp hc

/-- A graph on an empty type is not connected in this formalization. -/
theorem empty_vertex_type_not_connected [IsEmpty V] : ¬ G.Connected := by
  intro hc
  exact isEmptyElim (Classical.choice hc.nonempty)

/-- A one-edge subgraph with no isolated vertices is exactly a canonical
one-edge subgraph. -/
theorem one_edge_no_isolated_is_subgraphOfAdj (H : G.Subgraph)
    (he : H.edgeSet.ncard = 1) (hs : H.verts = H.support) :
    ∃ (u v : V) (h : G.Adj u v), H = G.subgraphOfAdj h := by
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp he
  induction e using Sym2.ind with
  | h u v =>
    have huv : H.Adj u v := by
      rw [← Subgraph.mem_edgeSet, he]
      simp
    let hg : G.Adj u v := H.adj_sub huv
    have hadj : H.Adj = (G.subgraphOfAdj hg).Adj := by
      funext a b
      apply propext
      rw [← Subgraph.mem_edgeSet, he]
      simp [subgraphOfAdj_adj, eq_comm]
    refine ⟨u, v, hg, Subgraph.ext ?_ hadj⟩
    calc
      H.verts = H.support := hs
      _ = (G.subgraphOfAdj hg).support := by
        ext x
        simp only [Subgraph.mem_support]
        rw [hadj]
      _ = (G.subgraphOfAdj hg).verts := by
        rw [support_subgraphOfAdj, subgraphOfAdj_verts]

/-- Removing isolated vertices while keeping all edges of a subgraph. -/
def supportTrim (H : G.Subgraph) : G.Subgraph where
  verts := H.support
  Adj := H.Adj
  adj_sub := H.adj_sub
  edge_vert := fun {_v w} h ↦ ⟨w, h⟩
  symm := H.symm

@[simp] theorem supportTrim_edgeSet (H : G.Subgraph) :
    (supportTrim G H).edgeSet = H.edgeSet := rfl

@[simp] theorem supportTrim_verts (H : G.Subgraph) :
    (supportTrim G H).verts = (supportTrim G H).support := rfl

/-- A 2-regular subgraph has no isolated vertices, so trimming it does
nothing. -/
theorem supportTrim_eq_of_regular (H : G.Subgraph) [hf : H.coe.LocallyFinite]
    (hr : @SimpleGraph.IsRegularOfDegree _ H.coe hf 2) : supportTrim G H = H := by
  apply Subgraph.ext
  · change H.support = H.verts
    apply Set.Subset.antisymm H.support_subset_verts
    intro v hv
    let x : H.verts := ⟨v, hv⟩
    have hp : 0 < @SimpleGraph.degree _ H.coe x (hf x) := by rw [hr x]; omega
    obtain ⟨y, hy⟩ := (@degree_pos_iff_exists_adj _ H.coe x (hf x)).mp hp
    exact (Subgraph.mem_support H).mpr ⟨y.val, hy⟩
  · rfl

/-- The formal cycle-or-edge property survives removal of isolated vertices. -/
theorem supportTrim_cycle_or_edge [Fintype V] (H : G.Subgraph)
    (h : IsCycleOrEdge H.coe) : IsCycleOrEdge (supportTrim G H).coe := by
  rcases h with ⟨hc, hr⟩ | he
  · let hv : Fintype H.verts :=
      @Subtype.fintype V (fun v ↦ v ∈ H.verts) (fun _ ↦ Classical.propDecidable _) ‹Fintype V›
    let hl : H.coe.LocallyFinite := fun v ↦
      @Subtype.fintype H.verts (fun w ↦ w ∈ H.coe.neighborSet v)
        (@SimpleGraph.neighborSet.memDecidable _ H.coe v
          (fun _ _ ↦ Classical.propDecidable _)) hv
    have htrim : supportTrim G H = H := @supportTrim_eq_of_regular _ G H hl hr
    rw [htrim]
    exact Or.inl ⟨hc, hr⟩
  · right
    rw [coe_edge_count G, supportTrim_edgeSet]
    rw [coe_edge_count G] at he
    exact he

/-- Trimming each piece preserves an arbitrary edge decomposition. -/
theorem supportTrim_isDecomposition (D : Finset G.Subgraph)
    (h : IsDecomposition G D) : IsDecomposition G (D.image (supportTrim G)) := by
  rcases h with ⟨hdisj, hcover⟩
  constructor
  · intro H hH K hK hne
    obtain ⟨H₀, hH₀, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
    have hk : H₀ ≠ K₀ := fun eq ↦ hne (congrArg (supportTrim G) eq)
    change Disjoint (supportTrim G H₀).edgeSet (supportTrim G K₀).edgeSet
    simpa only [supportTrim_edgeSet] using hdisj hH₀ hK₀ hk
  · ext e
    rw [← hcover]
    simp only [Set.mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨H, hH, rfl⟩, he⟩
      exact ⟨H, hH, he⟩
    · rintro ⟨H, hH, he⟩
      exact ⟨supportTrim G H, ⟨H, hH, rfl⟩, he⟩

/-- In a valid decomposition, trimming does not merge distinct pieces: each
piece has a nonempty edge set, and distinct pieces are edge-disjoint. -/
theorem supportTrim_card_eq [Fintype V] (D : Finset G.Subgraph)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) (hd : IsDecomposition G D) :
    (D.image (supportTrim G)).card = D.card := by
  apply Finset.card_image_iff.mpr
  intro H hH K hK htrim
  by_contra hne
  have hdisj : Disjoint H.edgeSet K.edgeSet := hd.1 hH hK hne
  have hsets : H.edgeSet = K.edgeSet := by
    have ht := congrArg Subgraph.edgeSet htrim
    simpa only [supportTrim_edgeSet] using ht
  obtain ⟨e, he⟩ := qualifying_subgraph_has_edge G H (hg H hH)
  have heK : e ∈ K.edgeSet := hsets ▸ he
  exact Set.disjoint_left.mp hdisj he heK

/-- Any formally valid decomposition can be replaced, preserving its size, by
one in which no piece contains an isolated vertex. -/
theorem decomposition_can_remove_isolated [Fintype V] (D : Finset G.Subgraph)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) (hd : IsDecomposition G D) :
    ∃ D' : Finset G.Subgraph,
      (∀ H ∈ D', IsCycleOrEdge H.coe ∧ H.verts = H.support) ∧
      IsDecomposition G D' ∧ D'.card = D.card := by
  refine ⟨D.image (supportTrim G), ?_, supportTrim_isDecomposition G D hd, ?_⟩
  · intro H hH
    obtain ⟨H₀, hH₀, rfl⟩ := Finset.mem_image.mp hH
    exact ⟨supportTrim_cycle_or_edge G H₀ (hg H₀ hH₀), supportTrim_verts G H₀⟩
  · exact supportTrim_card_eq G D hg hd

/-- Strengthening the definition by requiring every edge piece to be
connected would give the same decomposition size. -/
theorem decomposition_can_use_connected_pieces [Fintype V] (D : Finset G.Subgraph)
    (hg : ∀ H ∈ D, IsCycleOrEdge H.coe) (hd : IsDecomposition G D) :
    ∃ D' : Finset G.Subgraph,
      (∀ H ∈ D', IsCycleOrEdge H.coe ∧ H.coe.Connected) ∧
      IsDecomposition G D' ∧ D'.card = D.card := by
  obtain ⟨D', hg', hd', hcard⟩ := decomposition_can_remove_isolated G D hg hd
  refine ⟨D', ?_, hd', hcard⟩
  intro H hH
  obtain ⟨hgood, hs⟩ := hg' H hH
  refine ⟨hgood, ?_⟩
  rcases hgood with ⟨hc, _⟩ | he
  · exact hc
  · have he' : H.edgeSet.ncard = 1 := by
      rw [coe_edge_count G] at he
      exact he
    obtain ⟨u, v, huv, hH⟩ := one_edge_no_isolated_is_subgraphOfAdj G H he' hs
    rw [hH]
    exact (Subgraph.subgraphOfAdj_connected huv).coe

universe u

/-- The same conjecture with connectedness required of *all* pieces. -/
def ConnectedPiecesConjecture : Prop :=
  ∃ f : ℕ → ℝ,
    (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ {W : Type u} [Fintype W] [DecidableEq W] (K : SimpleGraph W),
      ∃ D : Finset K.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe ∧ H.coe.Connected) ∧
        IsDecomposition K D ∧ (D.card : ℝ) ≤ f (Fintype.card W)

/-- The extra connectedness requirement does not change the conjecture.  The
original constant is referenced only for its type, not as a proof. -/
theorem conjecture_iff_connected_pieces :
    (type_of% @Erdos184.erdos_184.{u}) ↔ ConnectedPiecesConjecture.{u} := by
  constructor
  · rintro ⟨f, hf, hg⟩
    refine ⟨f, hf, ?_⟩
    intro W _ _ K
    obtain ⟨D, hgood, hd, hc⟩ := hg K
    obtain ⟨D', hgood', hd', hcard⟩ :=
      decomposition_can_use_connected_pieces K D hgood hd
    refine ⟨D', hgood', hd', ?_⟩
    rwa [hcard]
  · rintro ⟨f, hf, hg⟩
    refine ⟨f, hf, ?_⟩
    intro W _ _ K
    obtain ⟨D, hgood, hd, hc⟩ := hg K
    refine ⟨D, ?_, hd, hc⟩
    intro H hH
    exact (hgood H hH).1

#print axioms conjecture_iff_connected_pieces
#print axioms decomposition_can_use_connected_pieces
#print axioms decomposition_can_remove_isolated
#print axioms empty_decomposition_iff
#print axioms coe_edge_count
#print axioms edgePieces_omit_globally_isolated
#print axioms all_graphs_have_quadratic_decomposition
#print axioms bounded_order_admits_linear_bound
#print axioms empty_graph_not_cycle_or_edge
#print axioms connected_two_regular_card
#print axioms disconnected_one_edge_subgraph_qualifies
#print axioms empty_vertex_type_not_connected

end Erdos184.CounterexampleAnalysis
