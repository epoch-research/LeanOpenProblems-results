import FormalConjecturesUtil

/-!
# Conditional reduction of the cycle-and-edge problem to even graphs

The piece predicate matches the conjecture's connected, 2-regular-or-one-edge
convention. `IsDecomposition` is the imported exact edge-partition predicate,
not an edge cover. The universal bound for even graphs is an explicit hypothesis,
not an assumed axiom or an asserted theorem.

The new unconditional graph-theoretic ingredient is a maximal even spanning
subgraph whose residual is a forest. No bound for even graphs is asserted.
-/

open Filter SimpleGraph

namespace Erdos184Reduction

set_option backward.isDefEq.respectTransparency false

universe u

/-- The target's connected, 2-regular convention for cycles. -/
def IsCycle {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in H.Connected ∧ H.IsRegularOfDegree 2

/-- Verbatim allowed-piece predicate of the supplied specification. -/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
def EvenGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v, Even (G.degree v)

open scoped Classical in
/-- The ONLY unproved mathematical input to the reduction, explicitly a hypothesis.
The same constant works for every finite graph, with no connectivity assumption. -/
def UniformEvenCycleBound (C : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    EvenGraph G → ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycle H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ C * Fintype.card V

open scoped Classical in
def UniformCycleEdgeBound (C : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ C * Fintype.card V

open scoped Classical in
/-- The full asymptotic target, defined here without referring to an admitted theorem. -/
def FaithfulTarget : Prop :=
  ∃ f : ℕ → ℝ,
    (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V)

/-- Disjoint edge sets make degrees add, without requiring disjoint vertices. -/
theorem even_sup_of_edge_disjoint {V : Type*} [Fintype V]
    {H K : SimpleGraph V} (hH : EvenGraph H) (hK : EvenGraph K)
    (hd : Disjoint H.edgeSet K.edgeSet) : EvenGraph (H ⊔ K) := by
  classical
  intro v
  have hn : Disjoint (H.neighborFinset v) (K.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w hwH hwK
    have heH : s(v, w) ∈ H.edgeSet := by simpa using hwH
    have heK : s(v, w) ∈ K.edgeSet := by simpa using hwK
    exact Set.disjoint_left.mp hd heH heK
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup,
    Finset.card_union_of_disjoint hn]
  exact (hH v).add (hK v)

/-- The spanning graph of a family of cycles has even degrees, including isolates. -/
theorem even_of_isCycles {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : G.IsCycles) : EvenGraph G := by
  classical
  intro v
  have hc : (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, card_neighborSet_eq_degree]
  by_cases hn : (G.neighborSet v).Nonempty
  · rw [← hc, h hn]
    exact ⟨1, rfl⟩
  · rw [← hc, Set.not_nonempty_iff_eq_empty.mp hn]
    simp

/-- UNCONDITIONAL: every finite graph has an even spanning subgraph with an
acyclic edge-complement. This is the maximal-even-subgraph version of greedy
cycle removal; it does not use the even-graph bound. -/
theorem exists_even_residual_acyclic {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ EvenGraph H ∧ (G \ H).IsAcyclic := by
  classical
  have hb : (⊥ : SimpleGraph V) ≤ G ∧ EvenGraph (⊥ : SimpleGraph V) := by
    refine ⟨bot_le, ?_⟩
    intro v
    simp [degree, neighborFinset]
  obtain ⟨H, _, hH⟩ := Finite.exists_le_maximal
    (p := fun H : SimpleGraph V ↦ H ≤ G ∧ EvenGraph H) hb
  refine ⟨H, hH.prop.1, hH.prop.2, ?_⟩
  intro v p hp
  let K := p.toSubgraph.spanningCoe
  have hK : K ≤ G \ H := p.toSubgraph.spanningCoe_le
  have heK : EvenGraph K := even_of_isCycles hp.isCycles_spanningCoe_toSubgraph
  have hd : Disjoint H.edgeSet K.edgeSet := by
    apply Set.disjoint_left.mpr
    intro e heH heK
    induction e using Sym2.ind with
    | h a b => exact (hK heK).2 heH
  have hnew : H ⊔ K ≤ G ∧ EvenGraph (H ⊔ K) :=
    ⟨sup_le hH.prop.1 (hK.trans sdiff_le), even_sup_of_edge_disjoint hH.prop.2 heK hd⟩
  have hmax : H ⊔ K ≤ H := hH.2 hnew le_sup_left
  have hzero : p.toSubgraph.neighborSet v = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false, Subgraph.mem_neighborSet]
    intro hw
    exact (hK hw).2 (hmax (Or.inr hw))
  have htwo := hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
  rw [hzero] at htwo
  simp at htwo

open scoped Classical in
/-- A forest has at most n-1 edges, also at order zero (natural subtraction).
The proof extends it to a tree in the complete graph when the vertex type is nonempty. -/
theorem forest_edge_bound {V : Type*} [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) : F.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    let := h
    have hzero : F = ⊥ := by
      ext v w
      exact isEmptyElim v
    simp [hzero]
  | inr h =>
    let := h
    obtain ⟨T, hFT, _, hT⟩ :=
      (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hF
    have hcard := Finset.card_le_card (edgeFinset_mono hFT)
    have htree := hT.card_edgeFinset
    omega

/-- Reambient a subgraph along a graph inclusion, preserving both vertex support
and adjacency literally; in particular its `coe` graph is unchanged. -/
def liftPiece {V : Type*} {H G : SimpleGraph V} (h : H ≤ G) (K : H.Subgraph) :
    G.Subgraph where
  verts := K.verts
  Adj := K.Adj
  adj_sub := fun hab ↦ h (K.adj_sub hab)
  edge_vert := K.edge_vert
  symm := K.symm

@[simp] theorem liftPiece_edgeSet {V : Type*} {H G : SimpleGraph V}
    (h : H ≤ G) (K : H.Subgraph) : (liftPiece h K).edgeSet = K.edgeSet := rfl

@[simp] theorem liftPiece_coe {V : Type*} {H G : SimpleGraph V}
    (h : H ≤ G) (K : H.Subgraph) : (liftPiece h K).coe = K.coe := rfl

/-- The number of edges of `K.coe` is the number of ambient edges of `K`. -/
theorem coe_edge_card {V : Type*} [Fintype V] {G : SimpleGraph V} (K : G.Subgraph) :
    open scoped Classical in K.coe.edgeFinset.card = K.edgeSet.ncard := by
  classical
  calc
    K.coe.edgeFinset.card = K.coe.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      rfl
    _ = (Sym2.map (fun v : K.verts ↦ (v : V)) '' K.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = K.edgeSet.ncard := by rw [Subgraph.image_coe_edgeSet_coe]

open scoped Classical in
/-- Each ambient edge has an actual subgraph whose coe graph has exactly one edge. -/
theorem exists_single_edge_piece {V : Type*} [Fintype V] {G : SimpleGraph V}
    (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ K : G.Subgraph, K.edgeSet = {e} ∧ IsCycleOrEdge K.coe := by
  classical
  induction e using Sym2.ind with
  | h a b =>
    refine ⟨G.subgraphOfAdj he, edgeSet_subgraphOfAdj he, Or.inr ?_⟩
    rw [coe_edge_card, edgeSet_subgraphOfAdj]
    simp


open scoped Classical in
/-- A partition of an edge block by allowed pieces, all in the original ambient graph. -/
def EdgePartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (E : Set (Sym2 V)) (D : Finset G.Subgraph) : Prop :=
  (∀ K ∈ D, IsCycleOrEdge K.coe) ∧
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun K ↦ K.edgeSet) ∧
  (⋃ K ∈ D, K.edgeSet) = E

private theorem edgePartition_subset {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E : Set (Sym2 V)} {D : Finset G.Subgraph} (hD : EdgePartition G E D)
    {K : G.Subgraph} (hK : K ∈ D) : K.edgeSet ⊆ E := by
  intro e he
  rw [← hD.2.2]
  exact Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨hK, he⟩⟩

open scoped Classical in
/-- Transporting an exact cycle partition to a larger ambient graph loses no edges,
adds none, and does not increase its number of pieces. -/
theorem lift_cycle_partition {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (hHG : H ≤ G) (D : Finset H.Subgraph)
    (hg : ∀ K ∈ D, IsCycle K.coe) (hp : IsDecomposition H D) :
    ∃ D' : Finset G.Subgraph, EdgePartition G H.edgeSet D' ∧ D'.card ≤ D.card := by
  classical
  refine ⟨D.image (liftPiece hHG), ⟨?_, ?_, ?_⟩, Finset.card_image_le⟩
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    exact Or.inl (hg L hL)
  · intro K hK L hL hKL
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hL
    exact hp.1 hA hB (fun hAB ↦ hKL (congrArg (liftPiece hHG) hAB))
  · rw [← hp.2]
    ext e
    simp only [Set.mem_iUnion, Finset.mem_image]
    constructor
    · rintro ⟨K, ⟨L, hL, rfl⟩, he⟩
      exact ⟨L, hL, he⟩
    · rintro ⟨L, hL, he⟩
      exact ⟨liftPiece hHG L, ⟨L, hL, rfl⟩, he⟩

/-- UNCONDITIONAL: any edge block has a genuine singleton-edge partition,
with at most one piece per edge. -/
theorem singleton_edge_partition {V : Type*} [Fintype V] (G : SimpleGraph V)
    (E : Set (Sym2 V)) (hE : E ⊆ G.edgeSet) :
    ∃ D : Finset G.Subgraph, EdgePartition G E D ∧ D.card ≤ E.ncard := by
  classical
  choose piece hpiece hgood using
    (fun e : E ↦ exists_single_edge_piece (G := G) (e : Sym2 V) (hE e.property))
  let D := Finset.univ.image piece
  refine ⟨D, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hK
    exact hgood e
  · intro K hK L hL hKL
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hL
    change Disjoint (piece e).edgeSet (piece f).edgeSet
    rw [hpiece, hpiece]
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hKL
    apply congrArg piece
    apply Subtype.ext
    exact (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨K, hK, he⟩
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hK
      rw [hpiece, Set.mem_singleton_iff] at he
      exact he ▸ f.property
    · intro he
      refine ⟨piece ⟨e, he⟩, Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [hpiece]
      exact Set.mem_singleton _
  · calc
      D.card ≤ (Finset.univ : Finset E).card := Finset.card_image_le
      _ = E.ncard := by simp [Set.ncard_eq_toFinset_card', Set.toFinset_card]

open scoped Classical in
/-- Disjoint edge-block partitions can be assembled even when their vertex supports overlap.
Proof adapted from `Erdos184Critical.combine_cycle_partitions`. -/
theorem union_edge_partitions {V : Type*} [Fintype V] {G : SimpleGraph V}
    {E₀ E₁ : Set (Sym2 V)} {D₀ D₁ : Finset G.Subgraph}
    (h₀ : EdgePartition G E₀ D₀) (h₁ : EdgePartition G E₁ D₁)
    (hd : Disjoint E₀ E₁) : EdgePartition G (E₀ ∪ E₁) (D₀ ∪ D₁) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact h₀.1 K hK
    · exact h₁.1 K hK
  · intro K hK L hL hKL
    rcases Finset.mem_union.mp hK with hK | hK <;>
      rcases Finset.mem_union.mp hL with hL | hL
    · exact h₀.2.1 hK hL hKL
    · exact hd.mono (edgePartition_subset h₀ hK) (edgePartition_subset h₁ hL)
    · exact hd.symm.mono (edgePartition_subset h₁ hK) (edgePartition_subset h₀ hL)
    · exact h₁.2.1 hK hL hKL
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_union, Set.mem_union]
    constructor
    · rintro ⟨K, (hK | hK), he⟩
      · exact Or.inl (edgePartition_subset h₀ hK he)
      · exact Or.inr (edgePartition_subset h₁ hK he)
    · intro he
      rcases he with he | he
      · rw [← h₀.2.2] at he
        obtain ⟨K, he⟩ := Set.mem_iUnion.mp he
        obtain ⟨hK, heK⟩ := Set.mem_iUnion.mp he
        exact ⟨K, Or.inl hK, heK⟩
      · rw [← h₁.2.2] at he
        obtain ⟨K, he⟩ := Set.mem_iUnion.mp he
        obtain ⟨hK, heK⟩ := Set.mem_iUnion.mp he
        exact ⟨K, Or.inr hK, heK⟩

open scoped Classical in
/-- CONDITIONAL finite bound: a universal even-graph coefficient C gives at most
C*n + (n-1) actual cycle-or-edge subgraphs, with exact edge partition. -/
theorem even_bound_implies_finite_bound {C : ℕ} (hC : UniformEvenCycleBound.{u} C)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      D.card ≤ C * Fintype.card V + (Fintype.card V - 1) := by
  classical
  obtain ⟨H, hHG, hEven, hForest⟩ := exists_even_residual_acyclic G
  obtain ⟨D, hgood, hpart, hcard⟩ := hC H hEven
  obtain ⟨Dc, hDc, hDc_card⟩ := lift_cycle_partition hHG D hgood hpart
  obtain ⟨Ds, hDs, hDs_card⟩ := singleton_edge_partition G (G \ H).edgeSet
    (edgeSet_mono sdiff_le)
  have hd : Disjoint H.edgeSet (G \ H).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e heH heF
    induction e using Sym2.ind with
    | h a b => exact heF.2 heH
  have hcover : H.edgeSet ∪ (G \ H).edgeSet = G.edgeSet := by
    rw [edgeSet_sdiff]
    exact Set.union_sdiff_cancel (edgeSet_mono hHG)
  have hp := union_edge_partitions hDc hDs hd
  refine ⟨Dc ∪ Ds, hp.1, ⟨hp.2.1, hp.2.2.trans hcover⟩, ?_⟩
  have hf : (G \ H).edgeSet.ncard ≤ Fintype.card V - 1 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    have hb := forest_edge_bound hForest
    simp only [edgeFinset_card] at hb
    convert hb using 1
    congr 1
    exact Subsingleton.elim _ _
  calc
    (Dc ∪ Ds).card ≤ Dc.card + Ds.card := Finset.card_union_le _ _
    _ ≤ C * Fintype.card V + (Fintype.card V - 1) :=
      Nat.add_le_add (hDc_card.trans hcard) (hDs_card.trans hf)

/-- The explicit linear-constant reduction C ↦ C+1. -/
theorem even_bound_implies_uniform {C : ℕ} (hC : UniformEvenCycleBound.{u} C) :
    UniformCycleEdgeBound.{u} (C + 1) := by
  classical
  intro V _ _ G
  obtain ⟨D, hg, hp, hc⟩ := even_bound_implies_finite_bound hC G
  refine ⟨D, hg, hp, hc.trans ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left (Nat.sub_le _ _) _

/-- Copied proof pattern from `Erdos184Critical.uniform_implies_faithful`. -/
theorem uniform_implies_faithful {C : ℕ} (hC : UniformCycleEdgeBound.{u} C) :
    FaithfulTarget.{u} := by
  classical
  refine ⟨fun n ↦ (C : ℝ) * (n : ℝ),
    Asymptotics.isBigO_const_mul_self (C : ℝ) (fun n : ℕ ↦ (n : ℝ)) atTop, ?_⟩
  intro V _ _ G
  obtain ⟨D, hg, hp, hc⟩ := hC G
  refine ⟨D, hg, hp, ?_⟩
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hc

/-- Main conditional bridge. This does NOT assert the even-graph bound or the target. -/
theorem universal_even_bound_implies_target
    (h : ∃ C : ℕ, UniformEvenCycleBound.{u} C) : FaithfulTarget.{u} := by
  obtain ⟨C, hC⟩ := h
  exact uniform_implies_faithful (even_bound_implies_uniform hC)


end Erdos184Reduction
