import Submission.EGBridgeWalk

/-!
# Edge partitions and decompositions into cycle or single-edge subgraphs

A subgraph has two relevant edge sets: its ambient `H.edgeSet` (used in
`IsDecomposition`) and the edges on the subtype of its vertices (used for the
one-edge condition). They are in bijection even if `H` has isolated vertices.
-/

namespace Erdos184.EG

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Same graph predicate as the specification, without depending on its entry module. -/
def GraphPiece {U : Type*} [Fintype U] (J : SimpleGraph U) : Prop :=
  open scoped Classical in
  (J.Connected ∧ J.IsRegularOfDegree 2) ∨ J.edgeFinset.card = 1

/-- Allows the caller's local-finiteness/edge enumeration instances, particularly for `H.coe`. -/
theorem graphPiece_iff [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] :
    GraphPiece G ↔ (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1 := by
  unfold GraphPiece
  congr!

/-- Ambient edge finset of a subgraph, as opposed to `H.coe.edgeFinset` on the subtype. -/
noncomputable def subgraphEdges [Fintype V] (H : G.Subgraph) : Edges V :=
  open scoped Classical in H.edgeSet.toFinset

@[simp] theorem coe_subgraphEdges [Fintype V] (H : G.Subgraph) :
    (subgraphEdges H : Set (Sym2 V)) = H.edgeSet := by
  classical exact Set.coe_toFinset _

@[simp] theorem mem_subgraphEdges [Fintype V] {H : G.Subgraph} {e : Sym2 V} :
    e ∈ subgraphEdges H ↔ e ∈ H.edgeSet := by
  classical exact Set.mem_toFinset

/-- Counting the subtype edges gives the same answer as counting the ambient edges. -/
theorem card_subgraphEdges [Fintype V] (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    (subgraphEdges H).card = H.coe.edgeFinset.card := by
  classical
  calc
    (subgraphEdges H).card = H.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = H.coe.edgeSet.ncard := by
      rw [← H.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    _ = H.coe.edgeFinset.card := Set.ncard_eq_toFinset_card' _

private theorem subgraphEdges_toSubgraph [Fintype V] [DecidableEq (Sym2 V)] {u v : V} (w : G.Walk u v) :
    subgraphEdges w.toSubgraph = w.edges.toFinset := by
  ext e
  rw [mem_subgraphEdges, w.mem_edges_toSubgraph, List.mem_toFinset]

open scoped Classical in
/-- Vertices outside an edge do not affect the single-edge alternative. -/
theorem isPiece_subgraphEdges [Fintype V] (H : G.Subgraph) (h : GraphPiece H.coe) :
    IsPiece (subgraphEdges H) := by
  rcases (graphPiece_iff H.coe).mp h with hc | he
  · obtain ⟨v, w, hw, rfl⟩ := (subgraph_cycle_iff_exists_isCycle H).mp hc
    rw [subgraphEdges_toSubgraph]
    exact isPiece_of_isCycle hw
  · exact .inl ((card_subgraphEdges H).trans he)

open scoped Classical in
/-- Realize a single admissible edge piece by a subgraph with exactly its ambient edges. -/
theorem exists_subgraph_of_isPiece [Fintype V] [Fintype G.edgeSet] {A : Edges V}
    (hA : A ⊆ G.edgeFinset) (hp : IsPiece A) :
    ∃ H : G.Subgraph, GraphPiece H.coe ∧ subgraphEdges H = A := by
  rcases (isPiece_iff_card_or_isCycle (fun e he ↦ mem_edgeFinset.mp (hA he))).mp hp with
    h | ⟨v, w, hw, rfl⟩
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h
    induction e using Sym2.ind with | h x y =>
    have hadj : G.Adj x y := mem_edgeFinset.mp (hA (Finset.mem_singleton_self _))
    let H := G.subgraphOfAdj hadj
    have hEq : subgraphEdges H = {s(x, y)} := by
      apply Finset.coe_injective
      rw [coe_subgraphEdges, Finset.coe_singleton]
      exact edgeSet_subgraphOfAdj hadj
    refine ⟨H, (graphPiece_iff H.coe).mpr (.inr ?_), hEq⟩
    rw [← card_subgraphEdges, hEq, Finset.card_singleton]
  · exact ⟨w.toSubgraph, (graphPiece_iff _).mpr (.inl ((subgraph_cycle_iff_exists_isCycle _).mpr
      ⟨v, w, hw, rfl⟩)), subgraphEdges_toSubgraph w⟩

open scoped Classical in
/-- Specification-shaped graph budget, using a predicate definitionally equal to `IsCycleOrEdge`. -/
def SpecDecomp [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, GraphPiece H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k

/-- Convert admissible pieces in either direction, without increasing the number of pieces. -/
theorem admits_iff_specDecomp [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    Admits G.edgeFinset k ↔ SpecDecomp G k := by
  classical
  constructor
  · rintro ⟨P, hp, hpart, hk⟩
    have hrep (a : P) := exists_subgraph_of_isPiece (hpart.part_subset a.property) (hp a a.property)
    choose F hpiece hproj using hrep
    let D := P.attach.image F
    have hedge (a : P) : (F a).edgeSet = (a.val : Set (Sym2 V)) := by
      rw [← coe_subgraphEdges, hproj]
    refine ⟨D, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans (Finset.card_attach.le.trans hk)⟩
    · intro H hH
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
      exact hpiece a
    · intro H hH K hK hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hK
      change Disjoint (F a).edgeSet (F b).edgeSet
      rw [hedge, hedge, Finset.disjoint_coe]
      exact hpart.1 a.property b.property (fun hab ↦ hne (congrArg F (Subtype.ext hab)))
    · ext e
      constructor
      · intro he
        obtain ⟨H, _, heH⟩ := Set.mem_iUnion₂.mp he
        exact H.edgeSet_subset heH
      · intro he
        obtain ⟨A, hA, heA⟩ := hpart.mem_iff.mp (mem_edgeFinset.mpr he)
        let a : P := ⟨A, hA⟩
        refine Set.mem_iUnion₂.mpr ⟨F a, Finset.mem_image_of_mem F (Finset.mem_attach _ _), ?_⟩
        rwa [hedge]
  · rintro ⟨D, hpiece, ⟨hdis, hcover⟩, hk⟩
    refine ⟨D.image subgraphEdges, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hk⟩
    · intro A hA
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hA
      exact isPiece_subgraphEdges H (hpiece H hH)
    · intro A hA B hB hne
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hB
      apply Finset.disjoint_coe.mp
      simp only [id_eq, coe_subgraphEdges]
      exact hdis hH hK (fun h ↦ hne (congrArg subgraphEdges h))
    · ext e
      rw [Finset.mem_biUnion, mem_edgeFinset, ← hcover, Set.mem_iUnion₂]
      constructor
      · rintro ⟨A, hA, he⟩
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hA
        exact ⟨H, hH, mem_subgraphEdges.mp he⟩
      · rintro ⟨H, hH, he⟩
        exact ⟨subgraphEdges H, Finset.mem_image_of_mem _ hH, mem_subgraphEdges.mpr he⟩

theorem cost_le_iff_specDecomp [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) :
    cost G.edgeFinset ≤ k ↔ SpecDecomp G k :=
  admits_iff_cost_le.symm.trans (admits_iff_specDecomp G k)

/-- The equivalence with the literal connected/regular-or-one-edge condition. -/
theorem admits_iff_exists_decomposition [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [∀ H : G.Subgraph, H.coe.LocallyFinite] [∀ H : G.Subgraph, Fintype H.coe.edgeSet] (k : ℕ) :
    Admits G.edgeFinset k ↔ ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  classical
  rw [admits_iff_specDecomp, SpecDecomp]
  simp_rw [graphPiece_iff]

end Erdos184.EG
