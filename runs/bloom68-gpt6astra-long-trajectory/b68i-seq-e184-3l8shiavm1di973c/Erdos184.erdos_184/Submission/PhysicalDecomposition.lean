import FormalConjecturesUtil

/-!
# Physical finite edge partitions

These definitions and lemmas concern actual `SimpleGraph` edges and subgraphs,
not abstract pieces or a covering with multiplicity.  All partitions use the
ambient `Sym2 V` edge sets in `SimpleGraph.IsDecomposition`.  A cycle is evaluated
on the subgraph's own vertex subtype, exactly as a connected 2-regular graph.
No conjecture or problem statement is imported.
-/

open SimpleGraph

namespace PhysicalGraph

open scoped Classical in
/-- All vertices, including isolated vertices, have even degree. -/
def EvenGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v, Even (G.degree v)

open scoped Classical in
/-- The physical cycle predicate, on the graph's given vertex type. -/
def IsCycle {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 2

open scoped Classical in
/-- The connected 2-regular-or-single-edge predicate, with no change of vertices. -/
def IsCycleOrEdge {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  IsCycle G ∨ G.edgeFinset.card = 1

open scoped Classical in
lemma isCycleOrEdge_iff {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsCycleOrEdge G ↔
      (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1 := Iff.rfl

variable {V : Type*} {G H K : SimpleGraph V}

open scoped Classical in
/-- Change only the ambient graph.  The vertices and adjacency of the piece
are unchanged, so its coercion to a graph on its vertex subtype is unchanged. -/
def liftSubgraph (h : H ≤ G) (A : H.Subgraph) : G.Subgraph where
  verts := A.verts
  Adj := A.Adj
  adj_sub ha := h (A.adj_sub ha)
  edge_vert := A.edge_vert
  symm := A.symm

open scoped Classical in
@[simp] lemma liftSubgraph_verts (h : H ≤ G) (A : H.Subgraph) :
    (liftSubgraph h A).verts = A.verts := rfl

open scoped Classical in
@[simp] lemma liftSubgraph_adj (h : H ≤ G) (A : H.Subgraph) (u v : V) :
    (liftSubgraph h A).Adj u v ↔ A.Adj u v := Iff.rfl

open scoped Classical in
@[simp] lemma liftSubgraph_coe (h : H ≤ G) (A : H.Subgraph) :
    (liftSubgraph h A).coe = A.coe := rfl

open scoped Classical in
@[simp] lemma liftSubgraph_edgeSet (h : H ≤ G) (A : H.Subgraph) :
    (liftSubgraph h A).edgeSet = A.edgeSet := rfl

open scoped Classical in
lemma liftSubgraph_injective (h : H ≤ G) : Function.Injective (liftSubgraph h) := by
  intro A B hab
  exact Subgraph.ext (congrArg (fun A : G.Subgraph => A.verts) hab)
    (congrArg (fun A : G.Subgraph => A.Adj) hab)

open scoped Classical in
/-- Lift an actual finite family, without identifying different pieces. -/
noncomputable def liftFamily (h : H ≤ G) (D : Finset H.Subgraph) : Finset G.Subgraph :=
  D.image (liftSubgraph h)

open scoped Classical in
@[simp] lemma mem_liftFamily (h : H ≤ G) (D : Finset H.Subgraph) (A : G.Subgraph) :
    A ∈ liftFamily h D ↔ ∃ B ∈ D, liftSubgraph h B = A := by
  classical
  simp only [liftFamily, Finset.mem_image]

open scoped Classical in
@[simp] lemma card_liftFamily (h : H ≤ G) (D : Finset H.Subgraph) :
    (liftFamily h D).card = D.card := by
  classical
  exact Finset.card_image_of_injective D (liftSubgraph_injective h)

open scoped Classical in
lemma pairwiseDisjoint_liftFamily (h : H ≤ G) {D : Finset H.Subgraph}
    (hd : Set.PairwiseDisjoint (D : Set H.Subgraph) Subgraph.edgeSet) :
    Set.PairwiseDisjoint (liftFamily h D : Set G.Subgraph) Subgraph.edgeSet := by
  classical
  intro A ha B hb hab
  obtain ⟨A', ha', rfl⟩ := (mem_liftFamily h D A).mp ha
  obtain ⟨B', hb', rfl⟩ := (mem_liftFamily h D B).mp hb
  exact hd ha' hb' (fun he => hab (congrArg (liftSubgraph h) he))

open scoped Classical in
lemma union_edgeSet_liftFamily (h : H ≤ G) (D : Finset H.Subgraph) :
    (⋃ A ∈ liftFamily h D, A.edgeSet) = ⋃ A ∈ D, A.edgeSet := by
  classical
  ext e
  simp only [Set.mem_iUnion, mem_liftFamily]
  constructor
  · rintro ⟨A, ⟨B, hb, rfl⟩, he⟩
    exact ⟨B, hb, he⟩
  · rintro ⟨B, hb, he⟩
    exact ⟨liftSubgraph h B, ⟨B, hb, rfl⟩, he⟩

open scoped Classical in
lemma lift_decomposition (h : H ≤ G) {D : Finset H.Subgraph}
    (hd : IsDecomposition H D) :
    Set.PairwiseDisjoint (liftFamily h D : Set G.Subgraph) Subgraph.edgeSet ∧
      (⋃ A ∈ liftFamily h D, A.edgeSet) = H.edgeSet :=
  ⟨pairwiseDisjoint_liftFamily h hd.1, (union_edgeSet_liftFamily h D).trans hd.2⟩

open scoped Classical in
/-- The single physical edge `e`, with just its endpoints as vertices. -/
def edgePiece (e : G.edgeSet) : G.Subgraph where
  verts := {v | v ∈ (e : Sym2 V)}
  Adj u v := s(u, v) = (e : Sym2 V)
  adj_sub ha := G.mem_edgeSet.mp (ha.symm ▸ e.property)
  edge_vert := by
    intro u v ha
    change u ∈ (e : Sym2 V)
    rw [← ha]
    simp
  symm := ⟨fun _ _ ha => Sym2.eq_swap.trans ha⟩

open scoped Classical in
@[simp] lemma edgePiece_edgeSet (e : G.edgeSet) :
    (edgePiece e).edgeSet = {(e : Sym2 V)} := by
  ext x
  induction x using Sym2.inductionOn with
  | _ u v => rfl

open scoped Classical in
lemma edgePiece_injective : Function.Injective (edgePiece (G := G)) := by
  intro e f hef
  apply Subtype.ext
  have h := congrArg Subgraph.edgeSet hef
  exact Set.singleton_injective (by simpa only [edgePiece_edgeSet] using h)

section Finite

variable [Fintype V]

open scoped Classical in
/-- Coercing a subgraph does not lose or duplicate ambient edges. -/
lemma card_coe_edgeFinset (A : G.Subgraph) :
    A.coe.edgeFinset.card = A.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
  rw [← A.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

open scoped Classical in
@[simp] lemma edgePiece_card (e : G.edgeSet) :
    (edgePiece e).coe.edgeFinset.card = 1 := by
  rw [card_coe_edgeFinset, edgePiece_edgeSet, Set.ncard_singleton]

open scoped Classical in
lemma edgePiece_isCycleOrEdge (e : G.edgeSet) : IsCycleOrEdge (edgePiece e).coe :=
  Or.inr (edgePiece_card e)

open scoped Classical in
/-- The finite exact partition into singleton physical edges. -/
noncomputable def edgeDecomposition (G : SimpleGraph V) : Finset G.Subgraph :=
  Finset.univ.image edgePiece

open scoped Classical in
lemma mem_edgeDecomposition (A : G.Subgraph) :
    A ∈ edgeDecomposition G ↔ ∃ e : G.edgeSet, edgePiece e = A := by
  classical
  simp [edgeDecomposition]

open scoped Classical in
lemma card_edgeDecomposition (G : SimpleGraph V) :
    (edgeDecomposition G).card = G.edgeFinset.card := by
  rw [edgeDecomposition, Finset.card_image_of_injective _ edgePiece_injective,
    Finset.card_univ, edgeFinset_card]

open scoped Classical in
lemma edgeDecomposition_single_edges (A : G.Subgraph) (ha : A ∈ edgeDecomposition G) :
    A.coe.edgeFinset.card = 1 := by
  obtain ⟨e, rfl⟩ := (mem_edgeDecomposition A).mp ha
  exact edgePiece_card e

open scoped Classical in
lemma edgeDecomposition_isDecomposition (G : SimpleGraph V) :
    IsDecomposition G (edgeDecomposition G) := by
  classical
  constructor
  · intro A ha B hb hab
    obtain ⟨e, rfl⟩ := (mem_edgeDecomposition A).mp ha
    obtain ⟨f, rfl⟩ := (mem_edgeDecomposition B).mp hb
    change Disjoint (edgePiece e).edgeSet (edgePiece f).edgeSet
    rw [edgePiece_edgeSet, edgePiece_edgeSet, Set.disjoint_singleton]
    exact fun he => hab (congrArg edgePiece (Subtype.ext he))
  · ext e
    simp only [Set.mem_iUnion, mem_edgeDecomposition]
    constructor
    · rintro ⟨A, ⟨a, rfl⟩, he⟩
      exact (edgePiece a).edgeSet_subset he
    · intro he
      exact ⟨edgePiece ⟨e, he⟩, ⟨⟨e, he⟩, rfl⟩, by simp⟩

open scoped Classical in
/-- Every finite graph has an exact finite edge decomposition, with exactly
one singleton-edge piece per edge.  This is not a linear-in-vertices bound. -/
theorem exists_edge_decomposition (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ A ∈ D, A.coe.edgeFinset.card = 1) ∧ IsDecomposition G D ∧
      D.card = G.edgeFinset.card :=
  ⟨edgeDecomposition G, fun A ha => edgeDecomposition_single_edges A ha,
    edgeDecomposition_isDecomposition G, card_edgeDecomposition G⟩

open scoped Classical in
/-- A cyclic walk produces a connected 2-regular subgraph on precisely the
vertices visited by the walk. -/
lemma walk_isCycle_toSubgraph {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    IsCycle p.toSubgraph.coe := by
  refine ⟨p.toSubgraph_connected.coe, fun w => ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)

open scoped Classical in
/-- Restoring all ambient vertices as isolates preserves even degrees. -/
lemma evenGraph_spanningCoe (A : G.Subgraph) (ha : EvenGraph A.coe) :
    EvenGraph A.spanningCoe := by
  intro v
  rw [Subgraph.degree_spanningCoe]
  by_cases hv : v ∈ A.verts
  · simpa only [Subgraph.coe_degree] using ha ⟨v, hv⟩
  · rw [Subgraph.degree_of_notMem_verts hv]
    exact ⟨0, rfl⟩

open scoped Classical in
lemma evenGraph_of_isCycle (h : IsCycle G) : EvenGraph G := by
  intro v
  rw [h.2 v]
  exact even_two

open scoped Classical in
lemma evenGraph_cycle_spanningCoe {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    EvenGraph p.toSubgraph.spanningCoe :=
  evenGraph_spanningCoe _ (evenGraph_of_isCycle (walk_isCycle_toSubgraph hp))

end Finite

open scoped Classical in
/-- Assemble exact decompositions of two edge-disjoint spanning graphs.
Vertices of individual pieces are preserved by `liftSubgraph`. -/
lemma assemble_isDecomposition (hH : H ≤ G) (hK : K ≤ G)
    (hdis : Disjoint H K) (hcover : H ⊔ K = G)
    {D : Finset H.Subgraph} {E : Finset K.Subgraph}
    (hd : IsDecomposition H D) (he : IsDecomposition K E) :
    IsDecomposition G (liftFamily hH D ∪ liftFamily hK E) := by
  classical
  obtain ⟨hpd, hud⟩ := lift_decomposition hH hd
  obtain ⟨hpe, hue⟩ := lift_decomposition hK he
  constructor
  · rw [Finset.coe_union]
    refine hpd.union hpe ?_
    intro A ha B hb _
    obtain ⟨A', ha', rfl⟩ := (mem_liftFamily hH D A).mp ha
    obtain ⟨B', hb', rfl⟩ := (mem_liftFamily hK E B).mp hb
    exact (disjoint_edgeSet.mpr hdis).mono A'.edgeSet_subset B'.edgeSet_subset
  · calc
      (⋃ A ∈ liftFamily hH D ∪ liftFamily hK E, A.edgeSet) =
          (⋃ A ∈ liftFamily hH D, A.edgeSet) ∪
            (⋃ A ∈ liftFamily hK E, A.edgeSet) := by
        ext e
        simp only [Set.mem_iUnion, Finset.mem_union, Set.mem_union]
        aesop
      _ = H.edgeSet ∪ K.edgeSet := by rw [hud, hue]
      _ = G.edgeSet := by rw [← edgeSet_sup, hcover]

open scoped Classical in
lemma card_assemble_le (hH : H ≤ G) (hK : K ≤ G)
    (D : Finset H.Subgraph) (E : Finset K.Subgraph) :
    (liftFamily hH D ∪ liftFamily hK E).card ≤ D.card + E.card := by
  classical
  simpa only [card_liftFamily] using Finset.card_union_le (liftFamily hH D) (liftFamily hK E)

end PhysicalGraph
