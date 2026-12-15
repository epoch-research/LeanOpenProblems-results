import Submission.Spec

/-!
# Small edge-case checks for Erdős 583

The counterexamples below are to tempting *stronger interpretations* of the
specification, not to the connected-graph statement itself.  All statements
are proved from the definitions; neither theorem placeholder in `Spec` is used.
-/

open SimpleGraph

namespace SmallCounter583

/-- The definition is an exact partition of edges, not of vertices. -/
theorem decomposition_iff_unique_edge {V : Type*} (G : SimpleGraph V)
    (D : Finset G.Subgraph) :
    IsDecomposition G D ↔
      ∀ e ∈ G.edgeSet, ∃! H : G.Subgraph, H ∈ D ∧ e ∈ H.edgeSet := by
  constructor
  · rintro ⟨hdisj, hcover⟩ e he
    have he' : e ∈ ⋃ H ∈ D, H.edgeSet := hcover.symm ▸ he
    simp only [Set.mem_iUnion] at he'
    obtain ⟨H, hHD, heH⟩ := he'
    refine ⟨H, ⟨hHD, heH⟩, ?_⟩
    intro K hK
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hK.1 hHD hne)) hK.2 heH
  · intro hu
    constructor
    · intro H hHD K hKD hne
      apply Set.disjoint_left.mpr
      intro e heH heK
      obtain ⟨L, _, hL⟩ := hu e (H.edgeSet_subset heH)
      exact hne ((hL H ⟨hHD, heH⟩).trans (hL K ⟨hKD, heK⟩).symm)
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨H, _, heH⟩
        exact H.edgeSet_subset heH
      · intro he
        obtain ⟨H, ⟨hHD, heH⟩, _⟩ := hu e he
        exact ⟨H, hHD, heH⟩

/-- Loop edges cannot occur in a simple graph or in any of its subgraphs. -/
theorem no_loops {V : Type*} (G : SimpleGraph V) (H : G.Subgraph) (v : V) :
    s(v, v) ∉ G.edgeSet ∧ s(v, v) ∉ H.edgeSet := by
  constructor
  · exact G.irrefl
  · intro h
    exact G.irrefl (H.adj_sub (Subgraph.mem_edgeSet.mp h))

/-- A simple path whose endpoints agree must be the zero-edge walk. -/
theorem closed_simple_walk_is_nil {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : p.IsPath) : p = .nil :=
  Walk.eq_nil_iff_nil.mpr (Walk.isPath_iff_nil.mp hp)

/-- The length-zero walk is a path; its subgraph has one vertex, not zero vertices. -/
theorem singleton_walk {V : Type*} (G : SimpleGraph V) (v : V) :
    Erdos583.IsPathSubgraph (G.singletonSubgraph v) ∧
      (G.singletonSubgraph v).edgeSet = ∅ ∧
      (G.singletonSubgraph v).verts = {v} := by
  exact ⟨⟨v, v, .nil, Walk.IsPath.nil, rfl⟩, edgeSet_singletonSubgraph v, rfl⟩

/-- The empty-vertex subgraph is never the subgraph of a walk. -/
theorem empty_subgraph_is_not_path {V : Type*} (G : SimpleGraph V) :
    ¬ Erdos583.IsPathSubgraph (⊥ : G.Subgraph) := by
  rintro ⟨u, v, p, _, heq⟩
  have hu : u ∈ (⊥ : G.Subgraph).verts := by
    rw [heq]
    exact p.start_mem_verts_toSubgraph
  simp at hu

/-- The only edge-free path subgraphs are singleton-vertex subgraphs. -/
theorem edge_free_path_is_singleton {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    (hp : Erdos583.IsPathSubgraph H) (hedges : H.edgeSet = ∅) :
    ∃ v, H = G.singletonSubgraph v := by
  obtain ⟨u, v, p, _, rfl⟩ := hp
  cases p with
  | nil => exact ⟨_, rfl⟩
  | @cons u w v h p =>
    exfalso
    have he : s(u, w) ∈ (Walk.cons h p).toSubgraph.edgeSet := by
      rw [Walk.mem_edges_toSubgraph]
      simp
    rw [hedges] at he
    exact he

/-- All vertices of a nonzero-edge path are non-isolated in the ambient graph. -/
theorem positive_path_verts_subset_support {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} (hp : Erdos583.IsPathSubgraph H) (he : H.edgeSet.Nonempty) :
    H.verts ⊆ G.support := by
  obtain ⟨u, v, p, _, rfl⟩ := hp
  have hnil : ¬ p.Nil := by
    intro hn
    obtain ⟨e, he⟩ := he
    have hemem := (p.mem_edges_toSubgraph).mp he
    rw [Walk.edges_eq_nil.mpr hn] at hemem
    simp at hemem
  intro x hx
  have hxs : x ∈ p.support := (p.mem_verts_toSubgraph).mp hx
  obtain ⟨e, hemem, hxe⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hnil).mp hxs
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := p.edges_subset_edgeSet hemem
    simp only [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hab.mem_support_left
    · exact hab.mem_support_right

/-- An isolated vertex can appear in a path only as its singleton zero-edge path. -/
theorem isolated_vertex_in_path_is_singleton {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} {v : V} (hp : Erdos583.IsPathSubgraph H)
    (hv : v ∈ H.verts) (hiso : G.IsIsolated v) : H = G.singletonSubgraph v := by
  have hempty : H.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hs : v ∈ G.support := positive_path_verts_subset_support hp ⟨e, he⟩ hv
    exact ((G.notMem_support_iff_isIsolated).mpr hiso) hs
  obtain ⟨w, hw⟩ := edge_free_path_is_singleton hp hempty
  have hvw : v = w := by
    rw [hw] at hv
    simpa using hv
  simpa [hvw] using hw

/-- Two singleton path subgraphs are distinct when their vertices differ. -/
theorem singleton_subgraph_ne {V : Type*} (G : SimpleGraph V) {u v : V}
    (h : u ≠ v) : G.singletonSubgraph u ≠ G.singletonSubgraph v := by
  intro heq
  have hu : u ∈ (G.singletonSubgraph v).verts := by
    rw [← heq]
    simp
  exact h (by simpa using hu)

/-- Decompositions cover all non-isolated vertices, even without connectedness. -/
theorem decomposition_covers_support {V : Type*} {G : SimpleGraph V}
    {D : Finset G.Subgraph} (hd : IsDecomposition G D) :
    G.support ⊆ ⋃ H ∈ D, H.verts := by
  intro v hv
  obtain ⟨w, hvw⟩ := (SimpleGraph.mem_support G).mp hv
  have he : s(v, w) ∈ ⋃ H ∈ D, H.edgeSet := by
    rw [hd.2]
    exact hvw
  simp only [Set.mem_iUnion] at he ⊢
  obtain ⟨H, hH, heH⟩ := he
  exact ⟨H, hH, H.edge_vert (Subgraph.mem_edgeSet.mp heH)⟩

/-- If all paths have edges, the covered vertices are exactly the non-isolated ones. -/
theorem positive_decomposition_covers_exact_support {V : Type*} {G : SimpleGraph V}
    {D : Finset G.Subgraph} (hd : IsDecomposition G D)
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H ∧ H.edgeSet.Nonempty) :
    (⋃ H ∈ D, H.verts) = G.support := by
  apply Set.Subset.antisymm
  · intro v hv
    simp only [Set.mem_iUnion] at hv
    obtain ⟨H, hH, hvH⟩ := hv
    exact positive_path_verts_subset_support (hp H hH).1 (hp H hH).2 hvH
  · exact decomposition_covers_support hd

/-- In a connected graph with at least two vertices, every decomposition covers all vertices. -/
theorem connected_decomposition_covers_vertices {V : Type*} [Nontrivial V]
    {G : SimpleGraph V} {D : Finset G.Subgraph} (hG : G.Connected)
    (hd : IsDecomposition G D) : (⋃ H ∈ D, H.verts) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  apply decomposition_covers_support hd
  rw [hG.preconnected.support_eq_univ]
  trivial

/-- A graph on an empty type fails the actual `Connected` hypothesis. -/
theorem empty_type_not_connected {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    ¬ G.Connected := by
  intro h
  exact isEmptyElim (Classical.choice h.nonempty)

/-- The empty family is a valid decomposition of any edgeless finite graph. -/
theorem edgeless_decomposition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hedges : G.edgeSet = ∅) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine ⟨∅, ?_, ⟨?_, ?_⟩, ?_⟩
  · simp
  · simp [Set.PairwiseDisjoint]
  · simpa using hedges.symm
  · simp

/-- Literal connected, one-vertex example: the empty edge decomposition omits its vertex. -/
theorem singleton_empty_decomposition_misses_vertex :
    let G : SimpleGraph (Fin 1) := ⊥
    let D : Finset G.Subgraph := ∅
    G.Connected ∧ (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card (Fin 1) : ℚ) / 2⌉₊ ∧
      (⋃ H ∈ D, H.verts) ≠ Set.univ := by
  dsimp only
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact SimpleGraph.connected_bot_iff.mpr ⟨inferInstance, ⟨0⟩⟩
  · simp
  · simp [Set.PairwiseDisjoint]
  · simp
  · simp
  · intro heq
    have h : (0 : Fin 1) ∈ ⋃ H ∈ (∅ : Finset (⊥ : SimpleGraph (Fin 1)).Subgraph), H.verts := by
      rw [heq]
      trivial
    simp at h

/-- On one vertex, the stronger demand for vertex coverage by positive-edge paths fails. -/
theorem singleton_no_positive_vertex_cover {V : Type*} [Subsingleton V] [Nonempty V]
    (G : SimpleGraph V) :
    ¬ ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.edgeSet.Nonempty) ∧ (⋃ H ∈ D, H.verts) = Set.univ := by
  rintro ⟨D, hpos, hcov⟩
  let v : V := Classical.choice (inferInstance : Nonempty V)
  have hv : v ∈ ⋃ H ∈ D, H.verts := by rw [hcov]; trivial
  simp only [Set.mem_iUnion] at hv
  obtain ⟨H, hH, _⟩ := hv
  obtain ⟨e, he⟩ := hpos H hH
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := H.adj_sub (Subgraph.mem_edgeSet.mp he)
    exact hab.ne (Subsingleton.elim a b)

/-- The one-vertex case also has a decomposition which covers the vertex. -/
theorem singleton_vertex_covering {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) (hV : Nonempty V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      (⋃ H ∈ D, H.verts) = Set.univ ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  let v : V := Classical.choice hV
  let : Unique V := { default := v, uniq := fun x => Subsingleton.elim x v }
  let D : Finset G.Subgraph := {G.singletonSubgraph v}
  have hG : G = ⊥ := by
    ext a b
    simp only [SimpleGraph.bot_adj, iff_false]
    exact fun hab => hab.ne (Subsingleton.elim a b)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro H hH
    have heq : H = G.singletonSubgraph v := by simpa [D] using hH
    subst H
    exact (singleton_walk G v).1
  · constructor
    · simp [D, Set.PairwiseDisjoint]
    · simp [D, hG]
  · ext x
    simp only [Set.mem_iUnion, D, Finset.mem_singleton, Set.mem_univ, iff_true]
    refine ⟨G.singletonSubgraph v, rfl, ?_⟩
    simp [Subsingleton.elim x v]
  · norm_num [D]

/-- Adding a vertex-coverage requirement does not change the connected assertion. -/
theorem connected_vertex_coverage_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) :
    (∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊) ↔
    (∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      (⋃ H ∈ D, H.verts) = Set.univ ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊) := by
  classical
  constructor
  · intro hex
    by_cases hsub : Subsingleton V
    · let : Subsingleton V := hsub
      exact singleton_vertex_covering G hG.nonempty
    · let : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨D, hp, hd, hb⟩ := hex
      exact ⟨D, hp, hd, connected_decomposition_covers_vertices hG hd, hb⟩
  · rintro ⟨D, hp, hd, _, hb⟩
    exact ⟨D, hp, hd, hb⟩

/-- Zero-edge paths can always be discarded from a decomposition. -/
theorem discard_zero_edge_paths {V : Type*} {G : SimpleGraph V} {D : Finset G.Subgraph}
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H) (hd : IsDecomposition G D) :
    ∃ E : Finset G.Subgraph,
      (∀ H ∈ E, Erdos583.IsPathSubgraph H ∧ H.edgeSet.Nonempty) ∧
      IsDecomposition G E ∧ E.card ≤ D.card := by
  classical
  let E : Finset G.Subgraph := D.filter (fun H => H.edgeSet.Nonempty)
  refine ⟨E, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    have hh := Finset.mem_filter.mp hH
    exact ⟨hp H hh.1, hh.2⟩
  · apply hd.1.subset
    intro H hH
    exact (Finset.mem_filter.mp hH).1
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      have he' : e ∈ ⋃ H ∈ D, H.edgeSet := hd.2.symm ▸ he
      simp only [Set.mem_iUnion] at he'
      obtain ⟨H, hHD, hHe⟩ := he'
      exact ⟨H, Finset.mem_filter.mpr ⟨hHD, ⟨e, hHe⟩⟩, hHe⟩
  · exact Finset.card_filter_le _ _

/-- This is the intended ceiling, including for `n = 0` and `n = 1`. -/
theorem ceil_half (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  apply Nat.le_antisymm
  · apply Nat.ceil_le.mpr
    have hn : n ≤ 2 * ((n + 1) / 2) := by omega
    have hq : (n : ℚ) ≤ (2 : ℚ) * (((n + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hn
    linarith
  · have hq : (n : ℚ) / 2 ≤ (⌈(n : ℚ) / 2⌉₊ : ℚ) := Nat.le_ceil _
    have hn : n ≤ 2 * ⌈(n : ℚ) / 2⌉₊ := by
      have hq' : (n : ℚ) ≤ (2 : ℚ) * (⌈(n : ℚ) / 2⌉₊ : ℚ) := by linarith
      exact_mod_cast hq'
    omega

/- ## Two different zero-edge paths -/

def emptyTwo : SimpleGraph (Fin 2) := ⊥

noncomputable def twoSingletons : Finset emptyTwo.Subgraph := by
  classical
  exact {emptyTwo.singletonSubgraph 0, emptyTwo.singletonSubgraph 1}

/-- Distinct singleton paths have the same empty edge set, and may coexist in a decomposition.
This particular family has size 2 and does not meet the bound 1; the empty family does. -/
theorem two_singletons_example :
    (∀ H ∈ twoSingletons, Erdos583.IsPathSubgraph H ∧ H.edgeSet = ∅) ∧
    IsDecomposition emptyTwo twoSingletons ∧ twoSingletons.card = 2 ∧
    ⌈(Fintype.card (Fin 2) : ℚ) / 2⌉₊ = 1 := by
  classical
  have hne : emptyTwo.singletonSubgraph 0 ≠ emptyTwo.singletonSubgraph 1 :=
    singleton_subgraph_ne emptyTwo (by decide)
  have hsingle : ∀ H ∈ twoSingletons, Erdos583.IsPathSubgraph H ∧ H.edgeSet = ∅ := by
    intro H hH
    simp only [twoSingletons, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> exact ⟨(singleton_walk _ _).1, edgeSet_singletonSubgraph _⟩
  refine ⟨hsingle, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro H hH K hK hHK
    change Disjoint H.edgeSet K.edgeSet
    rw [(hsingle H hH).2]
    exact disjoint_bot_left
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, hH, he⟩
      rw [(hsingle H hH).2] at he
      simp at he
    · intro he
      simp [emptyTwo] at he
  · simp [twoSingletons, hne]
  · norm_num

/- ## A triangle: valid edge partition, shared vertices, non-induced paths -/

def triangle : SimpleGraph (Fin 3) := ⊤

theorem triangle_connected : triangle.Connected := by
  simp [triangle]

theorem edge01 : triangle.Adj 0 1 := by simp [triangle]
theorem edge12 : triangle.Adj 1 2 := by simp [triangle]
theorem edge02 : triangle.Adj 0 2 := by simp [triangle]

def p : triangle.Walk 0 2 := .cons edge01 (.cons edge12 .nil)
def q : triangle.Walk 0 2 := edge02.toWalk

def P : triangle.Subgraph := p.toSubgraph
def Q : triangle.Subgraph := q.toSubgraph

noncomputable def trianglePaths : Finset triangle.Subgraph := by
  classical
  exact {P, Q}

theorem p_path : Erdos583.IsPathSubgraph P := by
  refine ⟨0, 2, p, ?_, rfl⟩
  apply Walk.IsPath.mk'
  simp [p]

theorem q_path : Erdos583.IsPathSubgraph Q :=
  ⟨0, 2, q, edge02.isPath_toWalk, rfl⟩

theorem P_edges : P.edgeSet = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
  ext x
  simp [P, p, Walk.toSubgraph, Subgraph.edgeSet_sup]
  tauto

theorem Q_edges : Q.edgeSet = {s((0 : Fin 3), 2)} := by
  simp [Q, q]

theorem P_ne_Q : P ≠ Q := by
  have hedge : s((0 : Fin 3), 1) ∈ P.edgeSet := by rw [P_edges]; simp
  intro h
  rw [h, Q_edges] at hedge
  simp [Sym2.eq] at hedge

theorem paths_edge_disjoint : Disjoint P.edgeSet Q.edgeSet := by
  rw [P_edges, Q_edges]
  apply Set.disjoint_left.mpr
  intro x hx hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  subst x
  rcases hx with h | h
  · exact (show (s((0 : Fin 3), 1) : Sym2 (Fin 3)) ≠ s(0, 2) from by decide) h.symm
  · exact (show (s((1 : Fin 3), 2) : Sym2 (Fin 3)) ≠ s(0, 2) from by decide) h.symm

theorem paths_cover_edges : P.edgeSet ∪ Q.edgeSet = triangle.edgeSet := by
  rw [P_edges, Q_edges]
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [triangle, Sym2.eq]

/-- Both paths share vertex 0; edge disjointness does not mean vertex disjointness. -/
theorem paths_share_vertex : ¬ Disjoint P.verts Q.verts := by
  intro hdisj
  have hp : (0 : Fin 3) ∈ P.verts := p.start_mem_verts_toSubgraph
  have hq : (0 : Fin 3) ∈ Q.verts := q.start_mem_verts_toSubgraph
  exact (Set.disjoint_left.mp hdisj) hp hq

/-- The path 0-1-2 is not induced in the ambient triangle, because of edge 0-2. -/
theorem path_not_induced : ¬ P.IsInduced := by
  intro h
  have h0 : (0 : Fin 3) ∈ P.verts := p.start_mem_verts_toSubgraph
  have h2 : (2 : Fin 3) ∈ P.verts := p.end_mem_verts_toSubgraph
  have h02 : P.Adj 0 2 := h h0 h2 edge02
  have he : s((0 : Fin 3), 2) ∈ P.edgeSet := Subgraph.mem_edgeSet.mpr h02
  rw [P_edges] at he
  simp [Sym2.eq] at he

/-- Explicit valid decomposition achieving the specified bound 2. -/
theorem triangle_decomposition :
    (∀ H ∈ trianglePaths, Erdos583.IsPathSubgraph H) ∧
    IsDecomposition triangle trianglePaths ∧ trianglePaths.card = 2 ∧
    trianglePaths.card ≤ ⌈(Fintype.card (Fin 3) : ℚ) / 2⌉₊ := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro H hH
    simp only [trianglePaths, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl
    · exact p_path
    · exact q_path
  · intro H hH K hK hne
    simp only [Finset.mem_coe, trianglePaths, Finset.mem_insert, Finset.mem_singleton] at hH hK
    rcases hH with rfl | rfl <;> rcases hK with rfl | rfl
    · contradiction
    · exact paths_edge_disjoint
    · exact paths_edge_disjoint.symm
    · contradiction
  · ext e
    rw [← paths_cover_edges]
    simp [trianglePaths]
  · simp [trianglePaths, P_ne_Q]
  · have hcard : trianglePaths.card = 2 := by simp [trianglePaths, P_ne_Q]
    rw [hcard]
    norm_num

/-- The triangle cannot be covered by only one simple path. -/
theorem triangle_not_one_path :
    ¬ ∃ H : triangle.Subgraph, Erdos583.IsPathSubgraph H ∧ H.edgeSet = triangle.edgeSet := by
  rintro ⟨H, ⟨u, v, w, hw, hH⟩, hedge⟩
  let es : Finset (Sym2 (Fin 3)) := {s((0 : Fin 3), 1), s((1 : Fin 3), 2), s((0 : Fin 3), 2)}
  have hsub : es ⊆ w.edges.toFinset := by
    intro e he
    simp only [es, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    all_goals apply List.mem_toFinset.mpr
    all_goals apply (w.mem_edges_toSubgraph).mp
    all_goals rw [← hH, hedge]
    all_goals simp [triangle]
  have hes : es.card = 3 := by decide
  have hc := Finset.card_le_card hsub
  rw [hes] at hc
  have hlen := List.toFinset_card_le w.edges
  rw [w.length_edges] at hlen
  have hp := hw.length_lt
  simp only [Fintype.card_fin] at hp
  omega

/-- The valid bound is tight for the triangle. -/
theorem triangle_at_least_two (D : Finset triangle.Subgraph)
    (hpaths : ∀ H ∈ D, Erdos583.IsPathSubgraph H) (hd : IsDecomposition triangle D) :
    2 ≤ D.card := by
  classical
  have hD : D.Nonempty := by
    have he : s((0 : Fin 3), 1) ∈ ⋃ H ∈ D, H.edgeSet := by
      rw [hd.2]
      exact edge01
    simp only [Set.mem_iUnion] at he
    obtain ⟨H, hHD, _⟩ := he
    exact ⟨H, hHD⟩
  by_contra h
  have hone : D.card = 1 := by
    have hpos := Finset.card_pos.mpr hD
    omega
  obtain ⟨H, hH⟩ := Finset.card_eq_one.mp hone
  subst D
  have hp := hpaths H (by simp)
  have hedge : H.edgeSet = triangle.edgeSet := by simpa using hd.2
  exact triangle_not_one_path ⟨H, hp, hedge⟩

/-- Requiring paths to be vertex-disjoint would make the statement false, even for a triangle. -/
theorem triangle_no_vertex_disjoint_decomp :
    ¬ ∃ D : Finset triangle.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition triangle D ∧
      Set.PairwiseDisjoint (D : Set triangle.Subgraph) (fun H => H.verts) := by
  rintro ⟨D, hpaths, hd, hvdisj⟩
  have cover {a b : Fin 3} (hab : triangle.Adj a b) :
      ∃ H ∈ D, H.Adj a b := by
    have he : s(a, b) ∈ ⋃ H ∈ D, H.edgeSet := by
      rw [hd.2]
      exact hab
    simp only [Set.mem_iUnion] at he
    obtain ⟨H, hH, hHedge⟩ := he
    exact ⟨H, hH, Subgraph.mem_edgeSet.mp hHedge⟩
  obtain ⟨A, hAD, hA⟩ := cover edge01
  obtain ⟨B, hBD, hB⟩ := cover edge12
  obtain ⟨C, hCD, hC⟩ := cover edge02
  have hAB : A = B := by
    by_contra hne
    have ha : (1 : Fin 3) ∈ A.verts := A.edge_vert hA.symm
    have hb : (1 : Fin 3) ∈ B.verts := B.edge_vert hB
    exact (Set.disjoint_left.mp (hvdisj hAD hBD hne)) ha hb
  have hAC : A = C := by
    by_contra hne
    have ha : (0 : Fin 3) ∈ A.verts := A.edge_vert hA
    have hc : (0 : Fin 3) ∈ C.verts := C.edge_vert hC
    exact (Set.disjoint_left.mp (hvdisj hAD hCD hne)) ha hc
  subst B
  subst C
  have h10 := hA.symm
  have h21 := hB.symm
  have h20 := hC.symm
  have hedge : A.edgeSet = triangle.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      change A.Adj x y ↔ triangle.Adj x y
      have hnoself (v : Fin 3) : ¬ A.Adj v v := fun h => triangle.irrefl (A.adj_sub h)
      fin_cases x <;> fin_cases y <;> simp_all [triangle]
  exact triangle_not_one_path ⟨A, hpaths A hAD, hedge⟩

/-- A vertex-spanning induced subgraph of the triangle cannot be a simple path. -/
theorem induced_path_not_all_three {H : triangle.Subgraph}
    (hp : Erdos583.IsPathSubgraph H) (hi : H.IsInduced) :
    ¬ ((0 : Fin 3) ∈ H.verts ∧ (1 : Fin 3) ∈ H.verts ∧ (2 : Fin 3) ∈ H.verts) := by
  rintro ⟨h0, h1, h2⟩
  have h01 := hi h0 h1 edge01
  have h12 := hi h1 h2 edge12
  have h02 := hi h0 h2 edge02
  have h10 := h01.symm
  have h21 := h12.symm
  have h20 := h02.symm
  have hedge : H.edgeSet = triangle.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      change H.Adj x y ↔ triangle.Adj x y
      have hnoself (v : Fin 3) : ¬ H.Adj v v := fun h => triangle.irrefl (H.adj_sub h)
      fin_cases x <;> fin_cases y <;> simp_all [triangle]
  exact triangle_not_one_path ⟨H, hp, hedge⟩

/-- A triangle needs at least three induced paths to cover its three edges. -/
theorem triangle_induced_paths_require_three (D : Finset triangle.Subgraph)
    (hp : ∀ H ∈ D, Erdos583.IsPathSubgraph H ∧ H.IsInduced)
    (hd : IsDecomposition triangle D) : 3 ≤ D.card := by
  classical
  have cover {a b : Fin 3} (hab : triangle.Adj a b) :
      ∃ H ∈ D, H.Adj a b := by
    have he : s(a, b) ∈ ⋃ H ∈ D, H.edgeSet := by
      rw [hd.2]
      exact hab
    simp only [Set.mem_iUnion] at he
    obtain ⟨H, hH, hHedge⟩ := he
    exact ⟨H, hH, Subgraph.mem_edgeSet.mp hHedge⟩
  obtain ⟨A, hAD, hA⟩ := cover edge01
  obtain ⟨B, hBD, hB⟩ := cover edge12
  obtain ⟨C, hCD, hC⟩ := cover edge02
  have hAB : A ≠ B := by
    intro heq
    subst B
    exact induced_path_not_all_three (hp A hAD).1 (hp A hAD).2
      ⟨hA.fst_mem, hA.snd_mem, hB.snd_mem⟩
  have hAC : A ≠ C := by
    intro heq
    subst C
    exact induced_path_not_all_three (hp A hAD).1 (hp A hAD).2
      ⟨hA.fst_mem, hA.snd_mem, hC.snd_mem⟩
  have hBC : B ≠ C := by
    intro heq
    subst C
    exact induced_path_not_all_three (hp B hBD).1 (hp B hBD).2
      ⟨hC.fst_mem, hB.fst_mem, hB.snd_mem⟩
  have hc : ({A, B, C} : Finset triangle.Subgraph).card = 3 := by
    simp [hAB, hAC, hBC]
  have hs : ({A, B, C} : Finset triangle.Subgraph) ⊆ D := by
    intro H hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl <;> assumption
  have hh := Finset.card_le_card hs
  omega

/-- The bound fails on a triangle if one mistakenly requires induced paths. -/
theorem triangle_no_induced_at_bound :
    ¬ ∃ D : Finset triangle.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H ∧ H.IsInduced) ∧
      IsDecomposition triangle D ∧
      D.card ≤ ⌈(Fintype.card (Fin 3) : ℚ) / 2⌉₊ := by
  rintro ⟨D, hp, hd, hcard⟩
  have hthree := triangle_induced_paths_require_three D hp hd
  have hb : ⌈(Fintype.card (Fin 3) : ℚ) / 2⌉₊ = 2 := by norm_num
  omega

/- ## All graphs of order at most three -/

/-- An edge is itself the edge set of a simple-path subgraph. -/
theorem one_edge_path {V : Type*} {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, Erdos583.IsPathSubgraph H ∧ H.edgeSet = {e} := by
  induction e using Sym2.ind with
  | _ u v =>
    have h : G.Adj u v := he
    exact ⟨G.subgraphOfAdj h, ⟨u, v, h.toWalk, h.isPath_toWalk, h.toSubgraph_toWalk.symm⟩,
      edgeSet_subgraphOfAdj h⟩

/-- Every finite graph can be partitioned using at most one path per edge. -/
theorem one_path_per_edge {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ G.edgeFinset.card := by
  classical
  have hex (e : G.edgeSet) :
      ∃ H : G.Subgraph, Erdos583.IsPathSubgraph H ∧ H.edgeSet = {e.val} :=
    one_edge_path e.property
  choose P hpath hedge using hex
  let D : Finset G.Subgraph := Finset.univ.image P
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    exact hpath e
  · intro H hH K hK hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hK
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' : x = e.val := by simpa [hedge e] using hx
    have hy' : x = f.val := by simpa [hedge f] using hy
    have hef : e = f := Subtype.ext (hx'.symm.trans hy')
    exact hne (congrArg P hef)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      let e' : G.edgeSet := ⟨e, he⟩
      refine ⟨P e', Finset.mem_image.mpr ⟨e', Finset.mem_univ e', rfl⟩, ?_⟩
      simp [hedge e', e']
  · calc
      D.card ≤ (Finset.univ : Finset G.edgeSet).card := Finset.card_image_le
      _ = G.edgeFinset.card := G.edgeSet_univ_card

/-- A relabeling carries an edge-path partition to one of no greater size. -/
theorem partition_under_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') {k : ℕ}
    (h : ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧ D.card ≤ k) :
    ∃ E : Finset G'.Subgraph,
      (∀ H ∈ E, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G' E ∧ E.card ≤ k := by
  classical
  obtain ⟨D, hp, hd, hk⟩ := h
  let E : Finset G'.Subgraph := D.image (fun H => H.map f.toHom)
  have hinj : Function.Injective (Sym2.map (⇑f)) :=
    f.toEquiv.toEmbedding.sym2Map.injective
  have hmap : Sym2.map (⇑f) '' G.edgeSet = G'.edgeSet := by
    ext e
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact f.toHom.map_mem_edgeSet ht
    · intro he
      obtain ⟨t, ht⟩ := f.mapEdgeSet.surjective ⟨e, he⟩
      exact ⟨t.val, t.property, congrArg Subtype.val ht⟩
  refine ⟨E, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨K, hKD, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨u, v, w, hw, rfl⟩ := hp K hKD
    refine ⟨f u, f v, w.map f.toHom, hw.map f.toEquiv.injective, ?_⟩
    exact (Walk.toSubgraph_map f.toHom w).symm
  · intro H hH K hK hne
    obtain ⟨A, hAD, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hK
    have hAB : A ≠ B := by
      intro heq
      apply hne
      rw [heq]
    change Disjoint (A.map f.toHom).edgeSet (B.map f.toHom).edgeSet
    simp only [Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective hinj (hd.1 hAD hBD hAB)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      rw [← hmap] at he
      obtain ⟨e', he', rfl⟩ := he
      have hc : e' ∈ ⋃ H ∈ D, H.edgeSet := hd.2.symm ▸ he'
      simp only [Set.mem_iUnion] at hc
      obtain ⟨A, hAD, heA⟩ := hc
      refine ⟨A.map f.toHom, Finset.mem_image.mpr ⟨A, hAD, rfl⟩, ?_⟩
      rw [Subgraph.edgeSet_map]
      exact ⟨e', heA, rfl⟩
  · exact (Finset.card_image_le.trans hk)

/-- All simple graphs of order at most two meet the asserted bound, connected or not. -/
theorem at_most_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 2) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  by_cases hs : Fintype.card V ≤ 1
  · let : Subsingleton V := ⟨Fintype.card_le_one_iff.mp hs⟩
    apply edgeless_decomposition G
    apply SimpleGraph.edgeSet_eq_empty.mpr
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    exact huv.ne (Subsingleton.elim u v)
  · have hn : Fintype.card V = 2 := by omega
    have hmax := (card_edgeFinset_le_card_choose_two (G := G))
    have he : G.edgeFinset.card ≤ 1 := by simpa [hn] using hmax
    obtain ⟨D, hp, hd, hc⟩ := one_path_per_edge G
    refine ⟨D, hp, hd, ?_⟩
    have hb : ⌈(Fintype.card V : ℚ) / 2⌉₊ = 1 := by simp [hn]
    rw [hb]
    omega

/-- Every simple graph on `Fin 3` meets the asserted bound. -/
theorem fin_three_all_graphs (G : SimpleGraph (Fin 3)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card (Fin 3) : ℚ) / 2⌉₊ := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hb : ⌈(Fintype.card (Fin 3) : ℚ) / 2⌉₊ = 2 := by norm_num
  by_cases hs : G.edgeFinset.card ≤ 2
  · obtain ⟨D, hp, hd, hc⟩ := one_path_per_edge G
    refine ⟨D, hp, hd, ?_⟩
    rw [hb]
    omega
  · have hmax : G.edgeFinset.card ≤ 3 := by
      simpa using (card_edgeFinset_le_card_choose_two (G := G))
    have hG : G.edgeFinset.card = 3 := by omega
    have ht : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
      rw [card_edgeFinset_top_eq_card_choose_two]
      norm_num
    have hsubset : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
      edgeFinset_mono le_top
    have heq : G = ⊤ := edgeFinset_inj.mp
      (Finset.eq_of_subset_of_card_le hsubset (by rw [hG, ht]))
    subst G
    exact ⟨trianglePaths, triangle_decomposition.1, triangle_decomposition.2.1,
      triangle_decomposition.2.2.2⟩

/-- No graph with at most three vertices is a counterexample; connectivity is unnecessary. -/
theorem at_most_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 3) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  by_cases h2 : Fintype.card V ≤ 2
  · exact at_most_two G h2
  · have hn : Fintype.card V = 3 := by omega
    let G' : SimpleGraph (Fin 3) := G.overFin hn
    have hh := partition_under_iso (G.overFinIso hn).symm (fin_three_all_graphs G')
    simpa [hn] using hh

/- ## Exhaustive kernel-checked certificate for graphs on four vertices -/

namespace FourVertex

variable {V : Type*}

/-- The unordered edges between consecutive entries of a vertex list. -/
def pathEdges [DecidableEq V] (l : List V) : Finset (Sym2 V) :=
  (l.zipWith (fun x y => s(x, y)) l.tail).toFinset

/-- If those consecutive edges occur in `G`, the list is a walk in `G`. -/
theorem path_edges_chain [DecidableEq V] (G : SimpleGraph V) (l : List V)
    (h : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) : l.IsChain G.Adj := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.isChain_cons_cons]
      constructor
      · apply G.mem_edgeSet.mp
        apply h s(a, b)
        simp [pathEdges]
      · apply ih
        intro e he
        apply h e
        simp only [pathEdges, List.tail_cons, List.zipWith_cons_cons, List.mem_toFinset,
          List.mem_cons] at he ⊢
        exact Or.inr he

/-- Turn a nonempty, duplicate-free vertex list into the corresponding path subgraph. -/
theorem path_from_edges [DecidableEq V] (G : SimpleGraph V) (l : List V)
    (hne : l ≠ []) (hnodup : l.Nodup) (h : ∀ e ∈ pathEdges l, e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, Erdos583.IsPathSubgraph H ∧
      H.edgeSet = (↑(pathEdges l) : Set (Sym2 V)) := by
  have hchain := path_edges_chain G l h
  let p := Walk.ofSupport l hne hchain
  have hp : p.IsPath := by
    apply Walk.IsPath.mk'
    simpa [p] using hnodup
  refine ⟨p.toSubgraph, ⟨_, _, p, hp, rfl⟩, ?_⟩
  ext e
  simp only [Walk.mem_edges_toSubgraph, Finset.mem_coe, pathEdges, List.mem_toFinset]
  rw [Walk.edges_eq_zipWith_support]
  simp [p]

/-- Two disjoint simple-list edge sets that cover `G` produce a valid decomposition. -/
theorem two_lists_make_partition [DecidableEq V] (G : SimpleGraph V) (l m : List V)
    (hlne : l ≠ []) (hmne : m ≠ []) (hln : l.Nodup) (hmn : m.Nodup)
    (hdisj : Disjoint (pathEdges l) (pathEdges m))
    (hcover : (↑(pathEdges l ∪ pathEdges m) : Set (Sym2 V)) = G.edgeSet) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧ D.card ≤ 2 := by
  classical
  have h1 : ∀ e ∈ pathEdges l, e ∈ G.edgeSet := by
    intro e he
    rw [← hcover]
    exact Finset.mem_union_left _ he
  have h2 : ∀ e ∈ pathEdges m, e ∈ G.edgeSet := by
    intro e he
    rw [← hcover]
    exact Finset.mem_union_right _ he
  obtain ⟨P, hp, hPedge⟩ := path_from_edges G l hlne hln h1
  obtain ⟨Q, hq, hQedge⟩ := path_from_edges G m hmne hmn h2
  have hPQdisj : Disjoint P.edgeSet Q.edgeSet := by
    rw [hPedge, hQedge]
    apply Set.disjoint_left.mpr
    intro e he1 he2
    exact (Finset.disjoint_left.mp hdisj) he1 he2
  have hc : P.edgeSet ∪ Q.edgeSet = G.edgeSet := by
    rw [hPedge, hQedge, ← Finset.coe_union, hcover]
  let D : Finset G.Subgraph := {P, Q}
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl <;> assumption
  · intro H hH K hK hne
    simp only [Finset.mem_coe, D, Finset.mem_insert, Finset.mem_singleton] at hH hK
    rcases hH with rfl | rfl <;> rcases hK with rfl | rfl
    · contradiction
    · exact hPQdisj
    · exact hPQdisj.symm
    · contradiction
  · ext e
    rw [← hc]
    simp [D]
  · calc
      D.card ≤ ({Q} : Finset G.Subgraph).card + 1 := Finset.card_insert_le P {Q}
      _ = 2 := by simp

/-- A graph whose six edges are given by Boolean flags. -/
def bitEdges (b01 b02 b03 b12 b13 b23 : Bool) : Finset (Sym2 (Fin 4)) :=
  (if b01 then {s((0 : Fin 4), 1)} else ∅) ∪
  (if b02 then {s((0 : Fin 4), 2)} else ∅) ∪
  (if b03 then {s((0 : Fin 4), 3)} else ∅) ∪
  (if b12 then {s((1 : Fin 4), 2)} else ∅) ∪
  (if b13 then {s((1 : Fin 4), 3)} else ∅) ∪
  (if b23 then {s((2 : Fin 4), 3)} else ∅)

/-- Candidate paths for the graph with these six Boolean flags. -/
def solution (b01 b02 b03 b12 b13 b23 : Bool) : List (Fin 4) × List (Fin 4) :=
  match b01, b02, b03, b12, b13, b23 with
  | false, false, false, false, false, false => ([0], [0])
  | true, false, false, false, false, false => ([0], [0, 1])
  | false, true, false, false, false, false => ([0], [0, 2])
  | true, true, false, false, false, false => ([0, 1], [0, 2])
  | false, false, true, false, false, false => ([0], [0, 3])
  | true, false, true, false, false, false => ([0, 1], [0, 3])
  | false, true, true, false, false, false => ([0, 2], [0, 3])
  | true, true, true, false, false, false => ([0, 1], [2, 0, 3])
  | false, false, false, true, false, false => ([0], [1, 2])
  | true, false, false, true, false, false => ([0, 1], [1, 2])
  | false, true, false, true, false, false => ([0, 2], [1, 2])
  | true, true, false, true, false, false => ([0, 1], [0, 2, 1])
  | false, false, true, true, false, false => ([0, 3], [1, 2])
  | true, false, true, true, false, false => ([0, 3], [0, 1, 2])
  | false, true, true, true, false, false => ([0, 3], [0, 2, 1])
  | true, true, true, true, false, false => ([0, 1, 2], [2, 0, 3])
  | false, false, false, false, true, false => ([0], [1, 3])
  | true, false, false, false, true, false => ([0, 1], [1, 3])
  | false, true, false, false, true, false => ([0, 2], [1, 3])
  | true, true, false, false, true, false => ([0, 2], [0, 1, 3])
  | false, false, true, false, true, false => ([0, 3], [1, 3])
  | true, false, true, false, true, false => ([0, 1], [0, 3, 1])
  | false, true, true, false, true, false => ([0, 2], [0, 3, 1])
  | true, true, true, false, true, false => ([0, 1, 3], [2, 0, 3])
  | false, false, false, true, true, false => ([1, 2], [1, 3])
  | true, false, false, true, true, false => ([0, 1], [2, 1, 3])
  | false, true, false, true, true, false => ([0, 2], [2, 1, 3])
  | true, true, false, true, true, false => ([0, 1, 3], [0, 2, 1])
  | false, false, true, true, true, false => ([0, 3], [2, 1, 3])
  | true, false, true, true, true, false => ([0, 1, 2], [0, 3, 1])
  | false, true, true, true, true, false => ([0, 2, 1], [0, 3, 1])
  | true, true, true, true, true, false => ([0, 1, 2], [1, 3, 0, 2])
  | false, false, false, false, false, true => ([0], [2, 3])
  | true, false, false, false, false, true => ([0, 1], [2, 3])
  | false, true, false, false, false, true => ([0, 2], [2, 3])
  | true, true, false, false, false, true => ([0, 1], [0, 2, 3])
  | false, false, true, false, false, true => ([0, 3], [2, 3])
  | true, false, true, false, false, true => ([0, 1], [0, 3, 2])
  | false, true, true, false, false, true => ([0, 2], [0, 3, 2])
  | true, true, true, false, false, true => ([0, 2, 3], [1, 0, 3])
  | false, false, false, true, false, true => ([1, 2], [2, 3])
  | true, false, false, true, false, true => ([0, 1], [1, 2, 3])
  | false, true, false, true, false, true => ([0, 2], [1, 2, 3])
  | true, true, false, true, false, true => ([0, 1, 2], [0, 2, 3])
  | false, false, true, true, false, true => ([0, 3], [1, 2, 3])
  | true, false, true, true, false, true => ([0, 1, 2], [0, 3, 2])
  | false, true, true, true, false, true => ([0, 2, 1], [0, 3, 2])
  | true, true, true, true, false, true => ([0, 2, 1], [1, 0, 3, 2])
  | false, false, false, false, true, true => ([1, 3], [2, 3])
  | true, false, false, false, true, true => ([0, 1], [1, 3, 2])
  | false, true, false, false, true, true => ([0, 2], [1, 3, 2])
  | true, true, false, false, true, true => ([0, 1, 3], [0, 2, 3])
  | false, false, true, false, true, true => ([0, 3], [1, 3, 2])
  | true, false, true, false, true, true => ([0, 1, 3], [0, 3, 2])
  | false, true, true, false, true, true => ([0, 2, 3], [0, 3, 1])
  | true, true, true, false, true, true => ([0, 3, 1], [1, 0, 2, 3])
  | false, false, false, true, true, true => ([1, 2], [1, 3, 2])
  | true, false, false, true, true, true => ([0, 1, 2], [1, 3, 2])
  | false, true, false, true, true, true => ([0, 2, 1], [1, 3, 2])
  | true, true, false, true, true, true => ([0, 1, 2], [0, 2, 3, 1])
  | false, false, true, true, true, true => ([0, 3, 1], [1, 2, 3])
  | true, false, true, true, true, true => ([0, 1, 3], [0, 3, 2, 1])
  | false, true, true, true, true, true => ([0, 2, 3], [0, 3, 1, 2])
  | true, true, true, true, true, true => ([0, 1, 2, 3], [1, 3, 0, 2])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- The kernel verifies all 64 cases, including distinctness and exact edge coverage. -/
theorem certificate_valid (a b c d e f : Bool) :
    let p := (solution a b c d e f).1
    let q := (solution a b c d e f).2
    p ≠ [] ∧ q ≠ [] ∧ p.Nodup ∧ q.Nodup ∧
      Disjoint (pathEdges p) (pathEdges q) ∧
      pathEdges p ∪ pathEdges q = bitEdges a b c d e f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem mem_if_singleton {α : Type*} [DecidableEq α] (b : Bool) (x y : α) :
    x ∈ (if b then {y} else ∅ : Finset α) ↔ b = true ∧ x = y := by
  cases b <;> simp

/-- Every graph on four vertices has at most two edge-disjoint paths covering its edges. -/
theorem fin_four_all_graphs (G : SimpleGraph (Fin 4)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card (Fin 4) : ℚ) / 2⌉₊ := by
  classical
  let : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let b01 := decide (G.Adj 0 1)
  let b02 := decide (G.Adj 0 2)
  let b03 := decide (G.Adj 0 3)
  let b12 := decide (G.Adj 1 2)
  let b13 := decide (G.Adj 1 3)
  let b23 := decide (G.Adj 2 3)
  have hgraph : bitEdges b01 b02 b03 b12 b13 b23 = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      fin_cases x <;> fin_cases y <;>
        simp only [bitEdges, Finset.mem_union, mem_if_singleton]
      all_goals simp [b01, b02, b03, b12, b13, b23, Sym2.eq, G.adj_comm]
      all_goals exact G.adj_comm _ _
  let l := (solution b01 b02 b03 b12 b13 b23).1
  let m := (solution b01 b02 b03 b12 b13 b23).2
  have hc : l ≠ [] ∧ m ≠ [] ∧ l.Nodup ∧ m.Nodup ∧
      Disjoint (pathEdges l) (pathEdges m) ∧
      pathEdges l ∪ pathEdges m = bitEdges b01 b02 b03 b12 b13 b23 :=
    certificate_valid b01 b02 b03 b12 b13 b23
  obtain ⟨hlne, hmne, hln, hmn, hdisj, hcover⟩ := hc
  have hcover' : (↑(pathEdges l ∪ pathEdges m) : Set (Sym2 (Fin 4))) = G.edgeSet := by
    rw [hcover, hgraph]
    simp
  obtain ⟨D, hp, hd, hcard⟩ := two_lists_make_partition G l m hlne hmne hln hmn hdisj hcover'
  refine ⟨D, hp, hd, ?_⟩
  have hb : ⌈(Fintype.card (Fin 4) : ℚ) / 2⌉₊ = 2 := by norm_num
  rw [hb]
  exact hcard

end FourVertex

/-- No graph with at most four vertices is a counterexample; connectivity is unnecessary. -/
theorem at_most_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 4) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧ IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  by_cases h3 : Fintype.card V ≤ 3
  · exact at_most_three G h3
  · have hn : Fintype.card V = 4 := by omega
    let G' : SimpleGraph (Fin 4) := G.overFin hn
    have hh := partition_under_iso (G.overFinIso hn).symm (FourVertex.fin_four_all_graphs G')
    simpa [hn] using hh

end SmallCounter583

