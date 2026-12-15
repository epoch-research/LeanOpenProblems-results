import FormalConjecturesUtil

/-!
# Basic Infrastructure for Erdős Problem 184

Provides core building blocks used across all modules of the proof of Erdős-Gallai:
- `IsCycleOrEdgeGraph`, `HasCycleEdgeDecomp`, `IsCycleEdgePacking`
- Lifting subgraphs along `≤`, graph isomorphisms, and induced subgraphs
- Combining decompositions over edge-disjoint graph unions and packings
- List-based simple paths and cycles (`listEdges`, `walkOfList`, `cycleSubgraphOfList`)
- Closing two internally vertex-disjoint simple paths into a simple cycle
- Graph degree, edge count, and cut-edge counting helpers (`cutEdges`, `inducedSubgraph`, `bipSubgraph`)
-/

open SimpleGraph Finset

namespace Erdos184

section CycleOrEdge

/-- A graph is a cycle or an edge if it is connected and 2-regular, or has exactly one edge.
Definitionally identical to `Erdos184.IsCycleOrEdge` in `Spec.lean`. -/
def IsCycleOrEdgeGraph {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

private lemma isCycleOrEdgeGraph_of_iso_mp {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (iso : H₁ ≃g H₂) :
    IsCycleOrEdgeGraph H₁ → IsCycleOrEdgeGraph H₂ := by
  classical
  unfold IsCycleOrEdgeGraph
  intro h
  rcases h with ⟨hconn, hreg⟩ | hedge
  · left
    refine ⟨?_, ?_⟩
    · have : Nonempty U₁ := hconn.nonempty
      have : Nonempty U₂ := ⟨iso (Classical.arbitrary U₁)⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨w⟩ := hconn (iso.symm u) (iso.symm v)
      exact ⟨(w.map iso.toHom).copy (by simp) (by simp)⟩
    · intro v
      have h1 := hreg (iso.symm v)
      have hcard : (H₂.neighborFinset v).card = (H₁.neighborFinset (iso.symm v)).card := by
        refine Finset.card_bij (fun x _ => iso.symm x) ?_ ?_ ?_
        · intro x hx
          rw [mem_neighborFinset] at hx ⊢
          exact iso.symm.map_rel_iff.mpr hx
        · intro x _ y _ hxy
          exact iso.symm.injective hxy
        · intro x hx
          refine ⟨iso x, ?_, by simp⟩
          rw [mem_neighborFinset] at hx ⊢
          have hrel := iso.map_rel_iff.mpr hx
          simpa using hrel
      rw [SimpleGraph.degree] at h1 ⊢
      convert hcard.trans h1
  · right
    have hcard : H₂.edgeFinset.card = H₁.edgeFinset.card := by
      refine Finset.card_bij (fun x _ => Sym2.map iso.symm x) ?_ ?_ ?_
      · intro x hx
        rw [mem_edgeFinset] at hx ⊢
        induction x using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, mem_edgeSet] at hx ⊢
          exact iso.symm.map_rel_iff.mpr hx
      · intro x _ y _ hxy
        have : Sym2.map iso (Sym2.map iso.symm x) = Sym2.map iso (Sym2.map iso.symm y) := by
          rw [hxy]
        simpa [Sym2.map_map] using this
      · intro x hx
        refine ⟨Sym2.map iso x, ?_, by simp [Sym2.map_map]⟩
        rw [mem_edgeFinset] at hx ⊢
        induction x using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, mem_edgeSet] at hx ⊢
          exact iso.map_rel_iff.mpr hx
    convert hcard.trans hedge

lemma isCycleOrEdgeGraph_of_iso {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂]
    {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂} (e : H₁ ≃g H₂) :
    IsCycleOrEdgeGraph H₁ ↔ IsCycleOrEdgeGraph H₂ :=
  ⟨isCycleOrEdgeGraph_of_iso_mp e, isCycleOrEdgeGraph_of_iso_mp e.symm⟩

open Classical in
lemma edgeSet_nonempty_of_isCycleOrEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} (hH : IsCycleOrEdgeGraph H.coe) : H.edgeSet.Nonempty := by
  unfold IsCycleOrEdgeGraph at hH
  rcases hH with ⟨hconn, hreg⟩ | hedge
  · obtain ⟨u⟩ := hconn.nonempty
    have hdeg : (H.coe.neighborFinset u).card = 2 := by
      have := hreg u
      rw [SimpleGraph.degree] at this
      convert this
    have hne : (H.coe.neighborFinset u).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hne
    rw [mem_neighborFinset] at hv
    exact ⟨s(u.1, v.1), hv⟩
  · have hedge' : H.coe.edgeFinset.card = 1 := by convert hedge
    have hne : H.coe.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, he⟩ := hne
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      exact ⟨s(u.1, v.1), he⟩

open Classical in
lemma subgraphOfAdj_isCycleOrEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {u v : V} (h : G.Adj u v) : IsCycleOrEdgeGraph (G.subgraphOfAdj h).coe := by
  unfold IsCycleOrEdgeGraph
  right
  let u' : (G.subgraphOfAdj h).verts := ⟨u, by simp⟩
  let v' : (G.subgraphOfAdj h).verts := ⟨v, by simp⟩
  have heq : (G.subgraphOfAdj h).coe.edgeFinset = {s(u', v')} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_edgeSet, Subgraph.coe_adj, subgraphOfAdj_adj,
        Finset.mem_singleton]
      constructor
      · intro hab
        rw [Sym2.eq_iff] at hab ⊢
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
        · right; exact ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
      · intro hab
        rw [Sym2.eq_iff] at hab ⊢
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩
        · right; exact ⟨(congrArg Subtype.val h2).symm, (congrArg Subtype.val h1).symm⟩
  have hcard : (G.subgraphOfAdj h).coe.edgeFinset.card = 1 := by
    rw [heq, Finset.card_singleton]
  convert hcard

lemma subgraphOfAdj_edgeSet {V : Type*} (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (G.subgraphOfAdj h).edgeSet = {s(u, v)} := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp [eq_comm]

open Classical in
lemma walk_isCycle_toSubgraph_isCycleOrEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    IsCycleOrEdgeGraph p.toSubgraph.coe := by
  unfold IsCycleOrEdgeGraph
  left
  refine ⟨p.toSubgraph_connected, ?_⟩
  intro ⟨v, hv⟩
  have hmem : v ∈ p.support := p.mem_verts_toSubgraph.mp hv
  have hncard := hp.ncard_neighborSet_toSubgraph_eq_two hmem
  have hbij : (p.toSubgraph.coe.neighborFinset ⟨v, hv⟩).card =
      (p.toSubgraph.neighborSet v).toFinset.card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      rw [mem_neighborFinset] at hx
      rw [Set.mem_toFinset]
      exact hx
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro x hx
      rw [Set.mem_toFinset] at hx
      exact ⟨⟨x, p.toSubgraph.edge_vert hx.symm⟩, by rw [mem_neighborFinset]; exact hx, rfl⟩
  have hdeg : (p.toSubgraph.coe.neighborFinset ⟨v, hv⟩).card = 2 := by
    rw [hbij, ← Set.ncard_eq_toFinset_card']
    exact hncard
  rw [SimpleGraph.degree]
  convert hdeg

open Classical in
lemma walk_isCycle_spanningCoe_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {p : G.Walk u u} (hp : p.IsCycle) (v : V) :
    p.toSubgraph.spanningCoe.degree v = if v ∈ p.support then 2 else 0 := by
  split_ifs with hv
  · have hncard := hp.ncard_neighborSet_toSubgraph_eq_two hv
    have hcard : (p.toSubgraph.spanningCoe.neighborFinset v).card =
        (p.toSubgraph.neighborSet v).toFinset.card := by
      congr 1; ext w
      simp [mem_neighborFinset]
    rw [SimpleGraph.degree, hcard, ← Set.ncard_eq_toFinset_card']
    exact hncard
  · rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighborFinset] at hw
    have : v ∈ p.toSubgraph.verts := p.toSubgraph.edge_vert hw
    exact hv (p.mem_verts_toSubgraph.mp this)

end CycleOrEdge

section DecompAlgebra

open Classical in
/-- `G` admits a decomposition into at most `k` edge-disjoint cycles and edges. -/
def HasCycleEdgeDecomp {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, IsCycleOrEdgeGraph H.coe) ∧
    IsDecomposition G D ∧
    D.card ≤ k

open Classical in
/-- `D` is a partial packing of edge-disjoint cycles and edges inside `G`. -/
def IsCycleEdgePacking {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Finset G.Subgraph) : Prop :=
  (∀ H ∈ D, IsCycleOrEdgeGraph H.coe) ∧
  Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet)

/-- Lift a subgraph along a graph inequality `G₁ ≤ G₂`, preserving `verts`, `Adj`, `coe`, and `edgeSet` definitionally. -/
def liftLESubgraph {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    G₂.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub hab := h (H.adj_sub hab)
  edge_vert := H.edge_vert
  symm := H.symm

@[simp]
lemma liftLESubgraph_edgeSet {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (H : G₁.Subgraph) :
    (liftLESubgraph h H).edgeSet = H.edgeSet := rfl

lemma liftLESubgraph_injective {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    Function.Injective (liftLESubgraph h) := by
  intro H₁ H₂ heq
  cases H₁; cases H₂
  simp only [liftLESubgraph, Subgraph.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  rfl

open Classical in
lemma liftLESubgraph_isCycleOrEdge {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    {H : G₁.Subgraph} (hH : IsCycleOrEdgeGraph H.coe) :
    IsCycleOrEdgeGraph (liftLESubgraph h H).coe := hH

lemma HasCycleEdgeDecomp.mono {V : Type*} [Fintype V] {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (h : HasCycleEdgeDecomp G k₁) (hle : k₁ ≤ k₂) : HasCycleEdgeDecomp G k₂ := by
  rcases h with ⟨D, hv, hd, hc⟩
  exact ⟨D, hv, hd, hc.trans hle⟩

lemma hasCycleEdgeDecomp_bot {V : Type*} [Fintype V] :
    HasCycleEdgeDecomp (⊥ : SimpleGraph V) 0 := by
  refine ⟨∅, by simp, ⟨by simp, ?_⟩, by simp⟩
  ext e
  simp

open Classical in
lemma hasCycleEdgeDecomp_of_edgeFinset_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasCycleEdgeDecomp G G.edgeFinset.card := by
  let f : Sym2 V → G.Subgraph := fun e =>
    if he : e ∈ G.edgeSet then
      G.subgraphOfAdj (show G.Adj (Quot.out e).1 (Quot.out e).2 by
        have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
        rw [← G.mem_edgeSet, hq]; exact he)
    else ⊥
  have hf_edge : ∀ e ∈ G.edgeFinset, (f e).edgeSet = {e} := by
    intro e he
    have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
    simp only [f, dif_pos he']
    rw [subgraphOfAdj_edgeSet]
    have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    rw [hq]
  have hf_valid : ∀ e ∈ G.edgeFinset, IsCycleOrEdgeGraph (f e).coe := by
    intro e he
    have he' : e ∈ G.edgeSet := mem_edgeFinset.mp he
    have hfe : f e = G.subgraphOfAdj (show G.Adj (Quot.out e).1 (Quot.out e).2 by
        have hq : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
        rw [← G.mem_edgeSet, hq]; exact he') := dif_pos he'
    rw [hfe]
    exact subgraphOfAdj_isCycleOrEdge G _
  refine ⟨G.edgeFinset.image f, ?_, ⟨?_, ?_⟩, Finset.card_image_le⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨e, he, rfl⟩
    exact hf_valid e he
  · intro H₁ hH₁ H₂ hH₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₁) with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₂) with ⟨e₂, he₂, rfl⟩
    have hne' : e₁ ≠ e₂ := fun h => hne (by rw [h])
    rw [Function.onFun, hf_edge e₁ he₁, hf_edge e₂ he₂]
    exact Set.disjoint_singleton.mpr hne'
  · ext e
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_image]
    constructor
    · rintro ⟨H, ⟨e', he', rfl⟩, heH⟩
      rw [hf_edge e' he', Set.mem_singleton_iff] at heH
      subst heH
      exact mem_edgeFinset.mp he'
    · intro he
      have he' : e ∈ G.edgeFinset := mem_edgeFinset.mpr he
      refine ⟨f e, ⟨e, he', rfl⟩, ?_⟩
      rw [hf_edge e he']
      rfl

/-- Combine decompositions of two edge-disjoint graphs `G₁` and `G₂`. -/
lemma hasCycleEdgeDecomp_sup {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    (hdisj : Disjoint G₁ G₂) {k₁ k₂ : ℕ}
    (h₁ : HasCycleEdgeDecomp G₁ k₁) (h₂ : HasCycleEdgeDecomp G₂ k₂) :
    HasCycleEdgeDecomp (G₁ ⊔ G₂) (k₁ + k₂) := by
  classical
  rcases h₁ with ⟨D₁, hv₁, ⟨hpd₁, hu₁⟩, hc₁⟩
  rcases h₂ with ⟨D₂, hv₂, ⟨hpd₂, hu₂⟩, hc₂⟩
  have hdisjE : Disjoint G₁.edgeSet G₂.edgeSet := by
    rw [Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      have : (G₁ ⊓ G₂).Adj u v := ⟨he₁, he₂⟩
      rw [disjoint_iff.mp hdisj] at this
      exact this
  let D₁' := D₁.image (liftLESubgraph (le_sup_left : G₁ ≤ G₁ ⊔ G₂))
  let D₂' := D₂.image (liftLESubgraph (le_sup_right : G₂ ≤ G₁ ⊔ G₂))
  have hsub₁ : ∀ H ∈ D₁, H.edgeSet ⊆ G₁.edgeSet := by
    intro H hH e he
    rw [← hu₁]
    exact Set.mem_biUnion hH he
  have hsub₂ : ∀ H ∈ D₂, H.edgeSet ⊆ G₂.edgeSet := by
    intro H hH e he
    rw [← hu₂]
    exact Set.mem_biUnion hH he
  refine ⟨D₁' ∪ D₂', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
      exact liftLESubgraph_isCycleOrEdge _ (hv₁ H₀ hH₀)
    · rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
      exact liftLESubgraph_isCycleOrEdge _ (hv₂ H₀ hH₀)
  · intro H₁ hH₁ H₂ hH₂ hne
    rw [Finset.mem_coe, Finset.mem_union] at hH₁ hH₂
    rcases hH₁ with hH₁ | hH₁ <;> rcases hH₂ with hH₂ | hH₂
    · rcases Finset.mem_image.mp hH₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hH₂ with ⟨B, hB, rfl⟩
      have hAB : A ≠ B := fun h => hne (by rw [h])
      change Disjoint (liftLESubgraph le_sup_left A).edgeSet (liftLESubgraph le_sup_left B).edgeSet
      rw [liftLESubgraph_edgeSet, liftLESubgraph_edgeSet]
      exact hpd₁ hA hB hAB
    · rcases Finset.mem_image.mp hH₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hH₂ with ⟨B, hB, rfl⟩
      change Disjoint (liftLESubgraph le_sup_left A).edgeSet (liftLESubgraph le_sup_right B).edgeSet
      rw [liftLESubgraph_edgeSet, liftLESubgraph_edgeSet]
      exact hdisjE.mono (hsub₁ A hA) (hsub₂ B hB)
    · rcases Finset.mem_image.mp hH₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hH₂ with ⟨B, hB, rfl⟩
      change Disjoint (liftLESubgraph le_sup_right A).edgeSet (liftLESubgraph le_sup_left B).edgeSet
      rw [liftLESubgraph_edgeSet, liftLESubgraph_edgeSet]
      exact hdisjE.symm.mono (hsub₂ A hA) (hsub₁ B hB)
    · rcases Finset.mem_image.mp hH₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hH₂ with ⟨B, hB, rfl⟩
      have hAB : A ≠ B := fun h => hne (by rw [h])
      change Disjoint (liftLESubgraph le_sup_right A).edgeSet (liftLESubgraph le_sup_right B).edgeSet
      rw [liftLESubgraph_edgeSet, liftLESubgraph_edgeSet]
      exact hpd₂ hA hB hAB
  · ext e
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_union, edgeSet_sup, Set.mem_union]
    constructor
    · rintro ⟨H, hH | hH, he⟩
      · rcases Finset.mem_image.mp hH with ⟨A, hA, rfl⟩
        exact Or.inl (hsub₁ A hA he)
      · rcases Finset.mem_image.mp hH with ⟨B, hB, rfl⟩
        exact Or.inr (hsub₂ B hB he)
    · rintro (he | he)
      · rw [← hu₁] at he
        rcases Set.mem_iUnion₂.mp he with ⟨A, hA, heA⟩
        exact ⟨liftLESubgraph le_sup_left A, Or.inl (Finset.mem_image_of_mem _ hA), heA⟩
      · rw [← hu₂] at he
        rcases Set.mem_iUnion₂.mp he with ⟨B, hB, heB⟩
        exact ⟨liftLESubgraph le_sup_right B, Or.inr (Finset.mem_image_of_mem _ hB), heB⟩
  · calc (D₁' ∪ D₂').card ≤ D₁'.card + D₂'.card := Finset.card_union_le _ _
      _ ≤ D₁.card + D₂.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ k₁ + k₂ := add_le_add hc₁ hc₂

/-- Combine decompositions over a finite pairwise edge-disjoint family of graphs. -/
lemma hasCycleEdgeDecomp_biSup {V ι : Type*} [Fintype V] [DecidableEq ι]
    (s : Finset ι) (G : ι → SimpleGraph V) (k : ι → ℕ)
    (hdisj : Set.PairwiseDisjoint (s : Set ι) G)
    (h : ∀ i ∈ s, HasCycleEdgeDecomp (G i) (k i)) :
    HasCycleEdgeDecomp (⨆ i ∈ s, G i) (∑ i ∈ s, k i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasCycleEdgeDecomp_bot
  | @insert a t hat ih =>
    have hbi : (⨆ i ∈ insert a t, G i) = G a ⊔ ⨆ i ∈ t, G i := by
      ext u v
      simp only [iSup_adj, sup_adj, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl | hi, huv⟩
        · exact Or.inl huv
        · exact Or.inr ⟨i, hi, huv⟩
      · rintro (huv | ⟨i, hi, huv⟩)
        · exact ⟨a, Or.inl rfl, huv⟩
        · exact ⟨i, Or.inr hi, huv⟩
    rw [hbi, Finset.sum_insert hat]
    have hdisj_t : Set.PairwiseDisjoint (t : Set ι) G :=
      hdisj.subset (by intro x hx; exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    have h_t : ∀ i ∈ t, HasCycleEdgeDecomp (G i) (k i) :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hdisj_at : Disjoint (G a) (⨆ i ∈ t, G i) := by
      rw [disjoint_iff]
      ext u v
      simp only [inf_adj, iSup_adj, bot_adj, iff_false, not_and]
      rintro ha ⟨i, hi, hgi⟩
      have hne : a ≠ i := fun hEq => hat (hEq ▸ hi)
      have hbot := disjoint_iff.mp (hdisj (Finset.mem_insert_self a t)
        (Finset.mem_insert_of_mem hi) hne)
      have : (G a ⊓ G i).Adj u v := ⟨ha, hgi⟩
      rw [hbot] at this
      exact this
    exact hasCycleEdgeDecomp_sup hdisj_at (h a (Finset.mem_insert_self a t)) (ih hdisj_t h_t)

/-- Graph obtained by removing all edges belonging to a packing `D`. -/
def removePacking {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : SimpleGraph V :=
  G.deleteEdges (⋃ H ∈ D, H.edgeSet)

lemma removePacking_le {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) :
    removePacking G D ≤ G :=
  deleteEdges_le _

lemma removePacking_edgeSet {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) :
    (removePacking G D).edgeSet = G.edgeSet \ (⋃ H ∈ D, H.edgeSet) :=
  G.edgeSet_deleteEdges _

/-- Graph formed by the union of edges in a packing `D`. -/
def packingGraph {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) : SimpleGraph V :=
  fromEdgeSet (⋃ H ∈ D, H.edgeSet)

lemma packingGraph_le {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) :
    packingGraph G D ≤ G := by
  intro u v huv
  rw [packingGraph, fromEdgeSet_adj] at huv
  rcases Set.mem_iUnion₂.mp huv.1 with ⟨H, _, he⟩
  exact H.adj_sub he

lemma packingGraph_edgeSet {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) :
    (packingGraph G D).edgeSet = ⋃ H ∈ D, H.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [packingGraph, mem_edgeSet, fromEdgeSet_adj, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨H, hH, he⟩, _⟩
      exact ⟨H, hH, he⟩
    · rintro ⟨H, hH, he⟩
      exact ⟨⟨H, hH, he⟩, (H.adj_sub he).ne⟩

lemma packingGraph_sup_removePacking {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) :
    packingGraph G D ⊔ removePacking G D = G := by
  ext u v
  simp only [sup_adj, packingGraph, removePacking, fromEdgeSet_adj, deleteEdges_adj,
    Set.mem_iUnion, exists_prop]
  constructor
  · rintro (⟨⟨H, _, he⟩, _⟩ | ⟨huv, _⟩)
    · exact H.adj_sub he
    · exact huv
  · intro huv
    by_cases h : ∃ H ∈ D, s(u, v) ∈ H.edgeSet
    · exact Or.inl ⟨h, huv.ne⟩
    · exact Or.inr ⟨huv, h⟩

lemma disjoint_packingGraph_removePacking {V : Type*} (G : SimpleGraph V) (D : Finset G.Subgraph) :
    Disjoint (packingGraph G D) (removePacking G D) := by
  rw [disjoint_iff]
  ext u v
  simp only [inf_adj, packingGraph, removePacking, fromEdgeSet_adj, deleteEdges_adj,
    bot_adj, iff_false, not_and]
  rintro ⟨he, _⟩ _ hne
  exact hne he

/-- A packing `D` in `G` plus a decomposition of `removePacking G D` yields a decomposition of `G`. -/
lemma hasCycleEdgeDecomp_of_packing {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Finset G.Subgraph} (hP : IsCycleEdgePacking G D) {k : ℕ}
    (hrem : HasCycleEdgeDecomp (removePacking G D) k) :
    HasCycleEdgeDecomp G (D.card + k) := by
  classical
  rcases hP with ⟨hvalid, hpd⟩
  rcases hrem with ⟨D₂, hvalid₂, ⟨hpd₂, hu₂⟩, hcard₂⟩
  let D₂' := D₂.image (liftLESubgraph (removePacking_le G D))
  have hsub₂ : ∀ H ∈ D₂, H.edgeSet ⊆ (removePacking G D).edgeSet := by
    intro H hH e he
    rw [← hu₂]
    exact Set.mem_biUnion hH he
  have hdisj_pack_rem : ∀ H₁ ∈ D, ∀ H₂ ∈ D₂, Disjoint H₁.edgeSet H₂.edgeSet := by
    intro H₁ hH₁ H₂ hH₂
    rw [Set.disjoint_left]
    intro e he₁ he₂
    have he2 := hsub₂ H₂ hH₂ he₂
    rw [removePacking_edgeSet] at he2
    exact he2.2 (Set.mem_biUnion hH₁ he₁)
  refine ⟨D ∪ D₂', ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hH | hH
    · exact hvalid H hH
    · rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
      exact liftLESubgraph_isCycleOrEdge _ (hvalid₂ H₀ hH₀)
  · intro H₁ hH₁ H₂ hH₂ hne
    rw [Finset.mem_coe, Finset.mem_union] at hH₁ hH₂
    rcases hH₁ with hH₁ | hH₁ <;> rcases hH₂ with hH₂ | hH₂
    · exact hpd hH₁ hH₂ hne
    · rcases Finset.mem_image.mp hH₂ with ⟨B, hB, rfl⟩
      change Disjoint H₁.edgeSet (liftLESubgraph (removePacking_le G D) B).edgeSet
      rw [liftLESubgraph_edgeSet]
      exact hdisj_pack_rem H₁ hH₁ B hB
    · rcases Finset.mem_image.mp hH₁ with ⟨A, hA, rfl⟩
      change Disjoint (liftLESubgraph (removePacking_le G D) A).edgeSet H₂.edgeSet
      rw [liftLESubgraph_edgeSet]
      exact (hdisj_pack_rem H₂ hH₂ A hA).symm
    · rcases Finset.mem_image.mp hH₁ with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hH₂ with ⟨B, hB, rfl⟩
      have hAB : A ≠ B := fun h => hne (by rw [h])
      change Disjoint (liftLESubgraph (removePacking_le G D) A).edgeSet
        (liftLESubgraph (removePacking_le G D) B).edgeSet
      rw [liftLESubgraph_edgeSet, liftLESubgraph_edgeSet]
      exact hpd₂ hA hB hAB
  · ext e
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_union]
    constructor
    · rintro ⟨H, hH | hH, he⟩
      · exact H.edgeSet_subset he
      · rcases Finset.mem_image.mp hH with ⟨B, hB, rfl⟩
        exact edgeSet_mono (removePacking_le G D) (hsub₂ B hB he)
    · intro he
      by_cases h : ∃ H ∈ D, e ∈ H.edgeSet
      · rcases h with ⟨H, hH, heH⟩
        exact ⟨H, Or.inl hH, heH⟩
      · have herem : e ∈ (removePacking G D).edgeSet := by
          rw [removePacking_edgeSet]
          refine ⟨he, ?_⟩
          simpa using h
        rw [← hu₂] at herem
        rcases Set.mem_iUnion₂.mp herem with ⟨B, hB, heB⟩
        exact ⟨liftLESubgraph (removePacking_le G D) B, Or.inr (Finset.mem_image_of_mem _ hB), heB⟩
  · have h1 := Finset.card_union_le D D₂'
    have h2 : D₂'.card ≤ D₂.card := Finset.card_image_le
    omega

/-- Spanning subgraph of `G` keeping only edges with both endpoints in `S`. -/
def inducedSubgraph {V : Type*} (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.2.2

lemma inducedSubgraph_le {V : Type*} (G : SimpleGraph V) (S : Set V) :
    inducedSubgraph G S ≤ G := fun _ _ h => h.2.2

/-- Spanning subgraph of `G` keeping only edges between `A` and `B`. -/
def bipSubgraph {V : Type*} (G : SimpleGraph V) (A B : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun x => Or.inr ⟨x.2, x.1⟩) (fun x => Or.inl ⟨x.2, x.1⟩)⟩⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

lemma bipSubgraph_le {V : Type*} (G : SimpleGraph V) (A B : Set V) :
    bipSubgraph G A B ≤ G := fun _ _ h => h.1

/-- Push a subgraph of `G.induce S` to a subgraph of `inducedSubgraph G S`. -/
def liftInduceSubgraph {V : Type*} (G : SimpleGraph V) (S : Set V)
    (H : (G.induce S).Subgraph) : (inducedSubgraph G S).Subgraph where
  verts := Subtype.val '' H.verts
  Adj u v := ∃ hu : u ∈ S, ∃ hv : v ∈ S, H.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by
    rintro u v ⟨hu, hv, hadj⟩
    exact ⟨hu, hv, H.adj_sub hadj⟩
  edge_vert := by
    rintro u v ⟨hu, hv, hadj⟩
    exact ⟨⟨u, hu⟩, H.edge_vert hadj, rfl⟩
  symm := ⟨by
    rintro u v ⟨hu, hv, hadj⟩
    exact ⟨hv, hu, hadj.symm⟩⟩

noncomputable def liftInduceSubgraph_iso {V : Type*} (G : SimpleGraph V) (S : Set V)
    (H : (G.induce S).Subgraph) :
    H.coe ≃g (liftInduceSubgraph G S H).coe where
  toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun := fun y =>
    let hy := y.2
    let hspec := Classical.choose_spec hy
    let hyS : y.1 ∈ S := hspec.2 ▸ (Classical.choose hy).2
    ⟨⟨y.1, hyS⟩, by
      have heq : (⟨y.1, hyS⟩ : S) = Classical.choose hy := Subtype.ext hspec.2.symm
      rw [heq]; exact hspec.1⟩
  left_inv := fun ⟨⟨u, hu⟩, hmem⟩ => by
    apply Subtype.ext; apply Subtype.ext; rfl
  right_inv := fun ⟨u, hu⟩ => by
    apply Subtype.ext; rfl
  map_rel_iff' := by
    rintro ⟨⟨u, hu⟩, hmu⟩ ⟨⟨v, hv⟩, hmv⟩
    simp only [Subgraph.coe_adj, liftInduceSubgraph]
    constructor
    · rintro ⟨_, _, hadj⟩; exact hadj
    · intro hadj; exact ⟨hu, hv, hadj⟩

open Classical in
lemma hasCycleEdgeDecomp_inducedSubgraph_of_induce {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Set V} {k : ℕ}
    (h : HasCycleEdgeDecomp (G.induce S) k) :
    HasCycleEdgeDecomp (inducedSubgraph G S) k := by
  rcases h with ⟨D, hv, ⟨hpd, hu⟩, hc⟩
  let f := liftInduceSubgraph G S
  have hf_edge : ∀ H : (G.induce S).Subgraph,
      (f H).edgeSet = Sym2.map Subtype.val '' H.edgeSet := by
    intro H
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Subgraph.mem_edgeSet, f, liftInduceSubgraph, Set.mem_image]
      constructor
      · rintro ⟨hu', hv', hadj⟩
        exact ⟨s(⟨u, hu'⟩, ⟨v, hv'⟩), hadj, rfl⟩
      · rintro ⟨e', he', heq⟩
        induction e' using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨a.2, b.2, he'⟩
          · exact ⟨b.2, a.2, he'.symm⟩
  have hinj_sym2 : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
    Sym2.map.injective Subtype.val_injective
  refine ⟨D.image f, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hc⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H₀, hH₀, rfl⟩
    exact (isCycleOrEdgeGraph_of_iso (liftInduceSubgraph_iso G S H₀)).mp (hv H₀ hH₀)
  · intro H₁ hH₁ H₂ hH₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₁) with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₂) with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h => hne (by rw [h])
    change Disjoint (f A).edgeSet (f B).edgeSet
    rw [hf_edge A, hf_edge B]
    exact Set.disjoint_image_of_injective hinj_sym2 (hpd hA hB hAB)
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_iUnion, exists_prop, mem_edgeSet, inducedSubgraph]
      constructor
      · rintro ⟨H, hH, heH⟩
        rcases Finset.mem_image.mp hH with ⟨A, hA, rfl⟩
        rcases heH with ⟨hu', hv', hadj⟩
        exact ⟨hu', hv', A.adj_sub hadj⟩
      · rintro ⟨hu', hv', hadj⟩
        have hmem : s((⟨u, hu'⟩ : S), ⟨v, hv'⟩) ∈ (G.induce S).edgeSet := hadj
        rw [← hu] at hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨A, hA, heA⟩
        exact ⟨f A, Finset.mem_image_of_mem f hA, hu', hv', heA⟩

/-- Push a subgraph across a graph isomorphism `e : G₁ ≃g G₂`. -/
def mapIsoSubgraph {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : G₁.Subgraph) : G₂.Subgraph where
  verts := e '' H.verts
  Adj u v := H.Adj (e.symm u) (e.symm v)
  adj_sub hadj := by
    have hrel := e.map_rel_iff.mpr (H.adj_sub hadj)
    simpa using hrel
  edge_vert hadj := ⟨e.symm _, H.edge_vert hadj, by simp⟩
  symm := ⟨fun _ _ hadj => hadj.symm⟩

def mapIsoSubgraph_coe_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : G₁.Subgraph) :
    H.coe ≃g (mapIsoSubgraph e H).coe where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    have : e.symm y.1 = x := by rw [← hxy]; simp
    rw [this]; exact hx⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.Adj a b
    simp

lemma hasCycleEdgeDecomp_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {k : ℕ} :
    HasCycleEdgeDecomp G₁ k → HasCycleEdgeDecomp G₂ k := by
  classical
  rintro ⟨D, hv, ⟨hpd, hu⟩, hc⟩
  let f := mapIsoSubgraph e
  have hf_edge : ∀ H : G₁.Subgraph, (f H).edgeSet = Sym2.map e '' H.edgeSet := by
    intro H
    ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [Subgraph.mem_edgeSet, f, mapIsoSubgraph, Set.mem_image]
      constructor
      · intro hadj
        exact ⟨s(e.symm u, e.symm v), hadj, by simp⟩
      · rintro ⟨y, hy, hyx⟩
        induction y using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hyx
          rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa using hy
          · simpa using hy.symm
  refine ⟨D.image f, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hc⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨A, hA, rfl⟩
    exact (isCycleOrEdgeGraph_of_iso (mapIsoSubgraph_coe_iso e A)).mp (hv A hA)
  · intro H₁ hH₁ H₂ hH₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₁) with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hH₂) with ⟨B, hB, rfl⟩
    have hAB : A ≠ B := fun h => hne (by rw [h])
    change Disjoint (f A).edgeSet (f B).edgeSet
    rw [hf_edge A, hf_edge B]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) (hpd hA hB hAB)
  · ext x
    induction x using Sym2.ind with
    | _ u v =>
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_image, mem_edgeSet]
      constructor
      · rintro ⟨H, ⟨A, hA, rfl⟩, hadj⟩
        have hrel := e.map_rel_iff.mpr (A.adj_sub hadj)
        simpa using hrel
      · intro hadj
        have hmem : s(e.symm u, e.symm v) ∈ G₁.edgeSet := e.symm.map_rel_iff.mpr hadj
        rw [← hu] at hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨A, hA, heA⟩
        exact ⟨f A, ⟨A, hA, rfl⟩, heA⟩

end DecompAlgebra

section ListWalks

/-- Edges of a vertex list `[v₀, v₁, ..., v_k]` as `Sym2 V`. -/
def listEdges {V : Type*} : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | a :: b :: t => s(a, b) :: listEdges (b :: t)

@[simp] lemma listEdges_nil {V : Type*} : listEdges ([] : List V) = [] := rfl
@[simp] lemma listEdges_singleton {V : Type*} (a : V) : listEdges [a] = [] := rfl
@[simp] lemma listEdges_cons_cons {V : Type*} (a b : V) (t : List V) :
    listEdges (a :: b :: t) = s(a, b) :: listEdges (b :: t) := rfl

lemma listEdges_length {V : Type*} (l : List V) : (listEdges l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [listEdges_cons_cons, List.length_cons] at ih ⊢
      omega

lemma listEdges_append_cons {V : Type*} (l₁ : List V) (x : V) (l₂ : List V) :
    listEdges (l₁ ++ x :: l₂) = listEdges (l₁ ++ [x]) ++ listEdges (x :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.cons_append, listEdges_cons_cons] at ih ⊢
      rw [ih]

lemma listEdges_append_singleton {V : Type*} (l : List V) (hl : l ≠ []) (x : V) :
    listEdges (l ++ [x]) = listEdges l ++ [s(l.getLast hl, x)] := by
  induction l with
  | nil => exact False.elim (hl rfl)
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.cons_append, listEdges_cons_cons, List.getLast_cons (List.cons_ne_nil _ _)]
      rw [← List.cons_append, ih (List.cons_ne_nil _ _)]

lemma listEdges_reverse {V : Type*} (l : List V) :
    listEdges l.reverse = (listEdges l).reverse := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [List.reverse_cons, listEdges_cons_cons] at ih ⊢
      have h1 : (t'.reverse ++ [b]) ++ [a] = t'.reverse ++ b :: [a] := by simp
      rw [h1, listEdges_append_cons, ih]
      simp [Sym2.eq_swap]

lemma mem_listEdges_iff {V : Type*} {l : List V} {e : Sym2 V} :
    e ∈ listEdges l ↔ ∃ (i : ℕ) (hi : i + 1 < l.length),
      e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [listEdges_cons_cons, List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨0, by simp, rfl⟩
        · rcases ih.mp h with ⟨i, hi, rfl⟩
          exact ⟨i + 1, by simpa using hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => left; rfl
        | succ j =>
          right
          exact ih.mpr ⟨j, by simpa using hi, rfl⟩

lemma listEdges_subset_of_isChain {V : Type*} {G : SimpleGraph V} {l : List V}
    (hc : l.IsChain G.Adj) : ∀ e ∈ listEdges l, e ∈ G.edgeSet := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.isChain_cons_cons] at hc
      intro e he
      simp only [listEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact hc.1
      · exact ih hc.2 e he

/-- Build a `G.Walk` from a nonempty list `l` satisfying `l.IsChain G.Adj`. -/
def walkOfList {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []), l.IsChain G.Adj → G.Walk (l.head hl) (l.getLast hl)
  | [], hl, _ => False.elim (hl rfl)
  | [_], _, _ => Walk.nil
  | _ :: b :: t, _, hc =>
    Walk.cons (List.isChain_cons_cons.mp hc).1
      (walkOfList (b :: t) (List.cons_ne_nil _ _) (List.isChain_cons_cons.mp hc).2)

@[simp]
lemma walkOfList_support {V : Type*} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj) :
    (walkOfList l hl hc).support = l := by
  match l with
  | [] => exact False.elim (hl rfl)
  | [_] => rfl
  | a :: b :: t =>
    change a :: (walkOfList (b :: t) (List.cons_ne_nil _ _)
      (List.isChain_cons_cons.mp hc).2).support = a :: b :: t
    rw [walkOfList_support]

@[simp]
lemma walkOfList_edges {V : Type*} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj) :
    (walkOfList l hl hc).edges = listEdges l := by
  match l with
  | [] => exact False.elim (hl rfl)
  | [_] => rfl
  | a :: b :: t =>
    change s(a, b) :: (walkOfList (b :: t) (List.cons_ne_nil _ _)
      (List.isChain_cons_cons.mp hc).2).edges = s(a, b) :: listEdges (b :: t)
    rw [walkOfList_edges]

lemma walkOfList_length {V : Type*} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj) :
    (walkOfList l hl hc).length = l.length - 1 := by
  have h := (walkOfList l hl hc).length_support
  rw [walkOfList_support] at h
  omega

lemma walkOfList_isPath {V : Type*} {G : SimpleGraph V}
    {l : List V} (hl : l ≠ []) (hc : l.IsChain G.Adj) (hn : l.Nodup) :
    (walkOfList l hl hc).IsPath := by
  rw [Walk.isPath_def, walkOfList_support]
  exact hn

/-- Build a closed cycle walk from a nodup chain `l` of length ≥ 3 with closing edge `G.Adj last head`. -/
def cycleWalkOfList {V : Type*} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    G.Walk (l.head hl) (l.head hl) :=
  (walkOfList l hl hc).append (Walk.cons hclose Walk.nil)

lemma cycleWalkOfList_support {V : Type*} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    (cycleWalkOfList l hl hc hclose).support = l ++ [l.head hl] := by
  simp [cycleWalkOfList, Walk.support_append]

lemma cycleWalkOfList_edges {V : Type*} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    (cycleWalkOfList l hl hc hclose).edges = listEdges l ++ [s(l.getLast hl, l.head hl)] := by
  simp [cycleWalkOfList, Walk.edges_append]

lemma cycleWalkOfList_length {V : Type*} {G : SimpleGraph V}
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    (cycleWalkOfList l hl hc hclose).length = l.length := by
  simp only [cycleWalkOfList, Walk.length_append, walkOfList_length, Walk.length_cons,
    Walk.length_nil]
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a t => simp

lemma cycleWalkOfList_isCycle {V : Type*} {G : SimpleGraph V}
    {l : List V} (hl : l ≠ []) (hc : l.IsChain G.Adj) (hn : l.Nodup)
    (hlen : 3 ≤ l.length) (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    (cycleWalkOfList l hl hc hclose).IsCycle := by
  rw [Walk.isCycle_def]
  have hlen_w : (cycleWalkOfList l hl hc hclose).length = l.length :=
    cycleWalkOfList_length l hl hc hclose
  have hne : cycleWalkOfList l hl hc hclose ≠ Walk.nil := by
    intro h
    have := congrArg Walk.length h
    rw [hlen_w, Walk.length_nil] at this
    omega
  have htail_nodup : (cycleWalkOfList l hl hc hclose).support.tail.Nodup := by
    rw [cycleWalkOfList_support]
    cases l with
    | nil => exact False.elim (hl rfl)
    | cons a t =>
      simp only [List.cons_append, List.tail_cons, List.head_cons]
      rw [List.nodup_cons] at hn
      rw [List.nodup_append]
      refine ⟨hn.2, List.nodup_singleton a, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      intro hxa
      exact hn.1 (hxa ▸ hx)
  have hedges_nodup : (cycleWalkOfList l hl hc hclose).edges.Nodup := by
    rw [cycleWalkOfList_edges]
    have h1 : (listEdges l).Nodup := by
      have hp := walkOfList_isPath hl hc hn
      rw [← walkOfList_edges l hl hc]
      exact hp.edges_nodup
    rw [List.nodup_append]
    refine ⟨h1, List.nodup_singleton _, ?_⟩
    intro e he e' he'
    rw [List.mem_singleton] at he'
    subst he'
    intro heq
    subst heq
    rcases mem_listEdges_iff.mp he with ⟨i, hi, hpair⟩
    have hhead : l.head hl = l[0]'(by omega) := List.head_eq_getElem_zero hl
    have hlast : l.getLast hl = l[l.length - 1]'(by omega) := List.getLast_eq_getElem hl
    rw [hhead, hlast, Sym2.eq_iff] at hpair
    have hinj := List.nodup_iff_injective_getElem.mp hn
    rcases hpair with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have h1 := congrArg Fin.val (hinj (a₁ := ⟨l.length - 1, by omega⟩) (a₂ := ⟨i, by omega⟩) hA)
      dsimp at h1
      omega
    · have h1 := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨i, by omega⟩) hB)
      have h2 := congrArg Fin.val (hinj (a₁ := ⟨l.length - 1, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) hA)
      dsimp at h1 h2
      omega
  exact ⟨⟨hedges_nodup⟩, hne, htail_nodup⟩

/-- Subgraph of `G` corresponding to a simple cycle given by vertex list `l`. -/
def cycleSubgraphOfList {V : Type*} (G : SimpleGraph V)
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hl) (l.head hl)) : G.Subgraph :=
  (cycleWalkOfList l hl hc hclose).toSubgraph

open Classical in
lemma cycleSubgraphOfList_isCycleOrEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {l : List V} (hl : l ≠ []) (hc : l.IsChain G.Adj) (hn : l.Nodup)
    (hlen : 3 ≤ l.length) (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    IsCycleOrEdgeGraph (cycleSubgraphOfList G l hl hc hclose).coe :=
  walk_isCycle_toSubgraph_isCycleOrEdge (cycleWalkOfList_isCycle hl hc hn hlen hclose)

lemma cycleSubgraphOfList_edgeSet {V : Type*} (G : SimpleGraph V)
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    (cycleSubgraphOfList G l hl hc hclose).edgeSet =
      {e | e ∈ listEdges l} ∪ {s(l.getLast hl, l.head hl)} := by
  ext e
  simp only [cycleSubgraphOfList, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet,
    cycleWalkOfList_edges, List.mem_append, List.mem_singleton, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]

lemma cycleSubgraphOfList_verts {V : Type*} (G : SimpleGraph V)
    (l : List V) (hl : l ≠ []) (hc : l.IsChain G.Adj)
    (hclose : G.Adj (l.getLast hl) (l.head hl)) :
    (cycleSubgraphOfList G l hl hc hclose).verts = {v | v ∈ l} := by
  ext v
  simp only [cycleSubgraphOfList, Walk.verts_toSubgraph, Set.mem_ofPred_eq,
    cycleWalkOfList_support, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | rfl)
    · exact h
    · exact List.head_mem hl
  · exact Or.inl

open Classical in
lemma cycleSubgraphOfList_spanningCoe_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    {l : List V} (hl : l ≠ []) (hc : l.IsChain G.Adj) (hn : l.Nodup)
    (hlen : 3 ≤ l.length) (hclose : G.Adj (l.getLast hl) (l.head hl)) (v : V) :
    (cycleSubgraphOfList G l hl hc hclose).spanningCoe.degree v = if v ∈ l then 2 else 0 := by
  rw [cycleSubgraphOfList, walk_isCycle_spanningCoe_degree
    (cycleWalkOfList_isCycle hl hc hn hlen hclose)]
  have hiff : v ∈ (cycleWalkOfList l hl hc hclose).support ↔ v ∈ l := by
    rw [cycleWalkOfList_support, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.elim id (fun he => he ▸ List.head_mem hl), Or.inl⟩
  simp [hiff]

/-- Helper: `IsChain` for a symmetric relation is preserved by `List.reverse`. -/
lemma isChain_reverse_of_symm {V : Type*} {R : V → V → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List V} (hc : l.IsChain R) :
    l.reverse.IsChain R := by
  rw [List.isChain_iff_getElem] at hc ⊢
  intro i hi
  have hlen : l.reverse.length = l.length := List.length_reverse
  have hi' : l.length - 2 - i + 1 < l.length := by omega
  have h := hc (l.length - 2 - i) hi'
  have heq1 : l.reverse[i] = l[l.length - 2 - i + 1] := by
    rw [List.getElem_reverse]
    congr 1; omega
  have heq2 : l.reverse[i + 1] = l[l.length - 2 - i] := by
    rw [List.getElem_reverse]
    congr 1; omega
  rw [heq1, heq2]
  exact hsym _ _ h

/-- Helper: head of `l.dropLast` equals head of `l` when `2 ≤ l.length`. -/
lemma head_dropLast {V : Type*} (l : List V) (hl : l ≠ []) (hdl : l.dropLast ≠ []) :
    l.dropLast.head hdl = l.head hl := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons a t =>
    cases t with
    | nil => simp at hdl
    | cons b t' => simp

open Classical in
/-- Helper: two internally vertex-disjoint simple paths with the same endpoints (not both single-edge)
combine into a simple cycle whose edge set is the union of their edge sets. -/
lemma exists_cycle_of_two_paths {V : Type*} [Fintype V] (G : SimpleGraph V)
    {p₁ p₂ : List V} (hp₁ : 2 ≤ p₁.length) (hp₂ : 2 ≤ p₂.length)
    (hc₁ : p₁.IsChain G.Adj) (hc₂ : p₂.IsChain G.Adj)
    (hn₁ : p₁.Nodup) (hn₂ : p₂.Nodup)
    (hhead : p₁.head (by intro h; simp [h] at hp₁) = p₂.head (by intro h; simp [h] at hp₂))
    (hlast : p₁.getLast (by intro h; simp [h] at hp₁) = p₂.getLast (by intro h; simp [h] at hp₂))
    (hsum : 5 ≤ p₁.length + p₂.length)
    (hdisj : ∀ x ∈ p₁, x ∈ p₂ →
      x = p₁.head (by intro h; simp [h] at hp₁) ∨ x = p₁.getLast (by intro h; simp [h] at hp₁)) :
    ∃ C : G.Subgraph, IsCycleOrEdgeGraph C.coe ∧
      C.edgeSet = {e | e ∈ listEdges p₁} ∪ {e | e ∈ listEdges p₂} ∧
      C.verts = {v | v ∈ p₁} ∪ {v | v ∈ p₂} := by
  have hne₁ : p₁ ≠ [] := by intro h; simp [h] at hp₁
  have hne₂ : p₂ ≠ [] := by intro h; simp [h] at hp₂
  have hne₂r : p₂.reverse ≠ [] := by simp [hne₂]
  let u := p₁.head hne₁
  let v := p₁.getLast hne₁
  let l := p₁.dropLast ++ p₂.reverse.dropLast
  have hdl₁ : p₁ = p₁.dropLast ++ [v] := (List.dropLast_append_getLast hne₁).symm
  have hdl₂ : p₂.reverse = p₂.reverse.dropLast ++ [u] := by
    have hgl : p₂.reverse.getLast hne₂r = u := by
      rw [List.getLast_reverse]; exact hhead.symm
    rw [← hgl]
    exact (List.dropLast_append_getLast hne₂r).symm
  have hlen₁ : p₁.dropLast.length = p₁.length - 1 := List.length_dropLast
  have hlen₂ : p₂.reverse.dropLast.length = p₂.length - 1 := by simp
  have hlen_l : 3 ≤ l.length := by
    simp only [l, List.length_append, hlen₁, hlen₂]; omega
  have hl_ne : l ≠ [] := by intro h; simp [h] at hlen_l
  have hne_dl₁ : p₁.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; rw [hlen₁] at this; simp at this; omega
  have hne_dl₂ : p₂.reverse.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; rw [hlen₂] at this; simp at this; omega
  have hl_head : l.head hl_ne = u := by
    calc l.head hl_ne = p₁.dropLast.head hne_dl₁ := List.head_append_of_ne_nil hne_dl₁
      _ = p₁.head hne₁ := head_dropLast p₁ hne₁ hne_dl₁
  have hdl₂_head : p₂.reverse.dropLast.head hne_dl₂ = v := by
    calc p₂.reverse.dropLast.head hne_dl₂ = p₂.reverse.head hne₂r :=
          head_dropLast p₂.reverse hne₂r hne_dl₂
      _ = p₂.getLast hne₂ := List.head_reverse hne₂r
      _ = v := hlast.symm
  have hl_nodup : l.Nodup := by
    have hnd₁ : p₁.dropLast.Nodup := by
      rw [hdl₁, List.nodup_append] at hn₁; exact hn₁.1
    have hnd₂ : p₂.reverse.dropLast.Nodup := by
      have hn₂r : p₂.reverse.Nodup := List.nodup_reverse.mpr hn₂
      rw [hdl₂, List.nodup_append] at hn₂r; exact hn₂r.1
    rw [List.nodup_append]
    refine ⟨hnd₁, hnd₂, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hx₁ : x ∈ p₁ := by rw [hdl₁]; exact List.mem_append_left _ hx
    have hx₂ : x ∈ p₂ := by
      have : x ∈ p₂.reverse := by rw [hdl₂]; exact List.mem_append_left _ hy
      exact List.mem_reverse.mp this
    rcases hdisj x hx₁ hx₂ with rfl | rfl
    · have hn₂r : p₂.reverse.Nodup := List.nodup_reverse.mpr hn₂
      rw [hdl₂, List.nodup_append] at hn₂r
      exact hn₂r.2.2 _ hy _ (List.mem_singleton_self _) rfl
    · rw [hdl₁, List.nodup_append] at hn₁
      exact hn₁.2.2 _ hx _ (List.mem_singleton_self _) rfl
  have hc₂r : p₂.reverse.IsChain G.Adj := isChain_reverse_of_symm (fun _ _ h => h.symm) hc₂
  have hlast_dl₁_adj_v : G.Adj (p₁.dropLast.getLast hne_dl₁) v := by
    rw [hdl₁, List.isChain_append] at hc₁
    exact hc₁.2.2 _ (List.getLast?_eq_some_getLast hne_dl₁) _ rfl
  have hlast_dl₂_adj_u : G.Adj (p₂.reverse.dropLast.getLast hne_dl₂) u := by
    rw [hdl₂, List.isChain_append] at hc₂r
    exact hc₂r.2.2 _ (List.getLast?_eq_some_getLast hne_dl₂) _ rfl
  have hl_chain : l.IsChain G.Adj := by
    rw [List.isChain_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdl₁, List.isChain_append] at hc₁; exact hc₁.1
    · rw [hdl₂, List.isChain_append] at hc₂r; exact hc₂r.1
    · intro x hx y hy
      rw [List.getLast?_eq_some_getLast hne_dl₁, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_eq_some_head hne_dl₂, Option.mem_def, Option.some.injEq] at hy
      rw [← hx, ← hy, hdl₂_head]
      exact hlast_dl₁_adj_v
  have hl_last : l.getLast hl_ne = p₂.reverse.dropLast.getLast hne_dl₂ :=
    List.getLast_append_of_ne_nil _ hne_dl₂
  have hl_close : G.Adj (l.getLast hl_ne) (l.head hl_ne) := by
    rw [hl_last, hl_head]
    exact hlast_dl₂_adj_u
  refine ⟨cycleSubgraphOfList G l hl_ne hl_chain hl_close,
    cycleSubgraphOfList_isCycleOrEdge G hl_ne hl_chain hl_nodup hlen_l hl_close, ?_, ?_⟩
  · rw [cycleSubgraphOfList_edgeSet]
    have hsplit_dl₂ : p₂.reverse.dropLast = v :: p₂.reverse.dropLast.tail := by
      cases hq : p₂.reverse.dropLast with
      | nil => exact False.elim (hne_dl₂ hq)
      | cons a t =>
        have ha : a = v := by
          have := hdl₂_head; simp [hq] at this; exact this
        subst ha; rfl
    have hE1 : listEdges p₁ = listEdges (p₁.dropLast ++ [v]) := by rw [← hdl₁]
    have hE2 : listEdges p₂.reverse = listEdges p₂.reverse.dropLast ++ [s(l.getLast hl_ne, u)] := by
      rw [hl_last]
      conv_lhs => rw [hdl₂]
      exact listEdges_append_singleton p₂.reverse.dropLast hne_dl₂ u
    have hEl : listEdges l = listEdges p₁ ++ listEdges p₂.reverse.dropLast := by
      simp only [l]
      conv_lhs => rw [hsplit_dl₂]
      rw [listEdges_append_cons, ← hE1, ← hsplit_dl₂]
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, hEl, List.mem_append,
      hl_head]
    have hmem₂ : e ∈ listEdges p₂ ↔ e ∈ listEdges p₂.reverse := by
      rw [listEdges_reverse, List.mem_reverse]
    rw [hmem₂, hE2, List.mem_append, List.mem_singleton]
    tauto
  · rw [cycleSubgraphOfList_verts]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, l, List.mem_append]
    constructor
    · rintro (hx | hx)
      · left; rw [hdl₁]; exact List.mem_append_left _ hx
      · right
        have : x ∈ p₂.reverse := by rw [hdl₂]; exact List.mem_append_left _ hx
        exact List.mem_reverse.mp this
    · rintro (hx | hx)
      · rw [hdl₁, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inl hx
        · right; rw [← hdl₂_head]; exact List.head_mem hne_dl₂
      · have hx' : x ∈ p₂.reverse := List.mem_reverse.mpr hx
        rw [hdl₂, List.mem_append, List.mem_singleton] at hx'
        rcases hx' with hx' | rfl
        · exact Or.inr hx'
        · left
          have hu_dl₁ : u = p₁.dropLast.head hne_dl₁ := (head_dropLast p₁ hne₁ hne_dl₁).symm
          rw [hu_dl₁]; exact List.head_mem hne_dl₁

end ListWalks

section GraphCounting

/-- Ordered-pair edge count `e_G(A, B) = |{(a, b) ∈ A × B : G.Adj a b}|`.
Equals `((bipSubgraph G A B).edgeFinset).card` when `Disjoint A B`. -/
noncomputable def cutEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  open Classical in
  ∑ a ∈ A, (G.neighborFinset a ∩ B).card

lemma cutEdges_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    open Classical in
    cutEdges G A B = ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  unfold cutEdges
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext y
  simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_filter]
  tauto

lemma cutEdges_comm {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    cutEdges G A B = cutEdges G B A := by
  classical
  rw [cutEdges_eq_card_filter, cutEdges_eq_card_filter]
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _ q _ hpq
    exact Prod.swap_injective hpq
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

lemma cutEdges_le_mul {V : Type*} [Fintype V] (G : SimpleGraph V) (A B : Finset V) :
    cutEdges G A B ≤ A.card * B.card := by
  classical
  unfold cutEdges
  calc ∑ a ∈ A, (G.neighborFinset a ∩ B).card
      ≤ ∑ _a ∈ A, B.card := Finset.sum_le_sum fun a _ => Finset.card_le_card Finset.inter_subset_right
    _ = A.card * B.card := by simp

lemma cutEdges_union_left {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A₁ A₂ B : Finset V} (h : Disjoint A₁ A₂) :
    cutEdges G (A₁ ∪ A₂) B = cutEdges G A₁ B + cutEdges G A₂ B := by
  classical
  unfold cutEdges
  exact Finset.sum_union h

lemma cutEdges_union_right {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {A B₁ B₂ : Finset V} (h : Disjoint B₁ B₂) :
    cutEdges G A (B₁ ∪ B₂) = cutEdges G A B₁ + cutEdges G A B₂ := by
  rw [cutEdges_comm, cutEdges_union_left G h, cutEdges_comm G B₁ A, cutEdges_comm G B₂ A]

lemma cutEdges_mono_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (A B : Finset V) : cutEdges G₁ A B ≤ cutEdges G₂ A B := by
  classical
  unfold cutEdges
  refine Finset.sum_le_sum fun a _ => Finset.card_le_card ?_
  intro b hb
  simp only [Finset.mem_inter, mem_neighborFinset] at hb ⊢
  exact ⟨h hb.1, hb.2⟩

open Classical in
lemma cutEdges_eq_bipSubgraph_edgeFinset_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) :
    cutEdges G A B = (bipSubgraph G (A : Set V) (B : Set V)).edgeFinset.card := by
  rw [cutEdges_eq_card_filter]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    rw [mem_edgeFinset, mem_edgeSet]
    exact ⟨hp.2, Or.inl ⟨hp.1.1, hp.1.2⟩⟩
  · intro p hp q hq hpq
    simp only [Finset.mem_filter, Finset.mem_product] at hp hq
    rw [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      exact Finset.disjoint_left.mp h hp.1.1 (h1 ▸ hq.1.2)
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      rcases he with ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
      · exact ⟨(u, v), by simp [Finset.mem_coe.mp hu, Finset.mem_coe.mp hv, hadj], rfl⟩
      · exact ⟨(v, u), by simp [Finset.mem_coe.mp hu, Finset.mem_coe.mp hv, hadj.symm], Sym2.eq_swap⟩

open Classical in
lemma cutEdges_self_eq_twice_induced {V : Type*} [Fintype V]
    (G : SimpleGraph V) (A : Finset V) :
    cutEdges G A A = 2 * (inducedSubgraph G (A : Set V)).edgeFinset.card := by
  have hdeg : ∀ v : V, (inducedSubgraph G (A : Set V)).degree v =
      if v ∈ A then (G.neighborFinset v ∩ A).card else 0 := by
    intro v
    split_ifs with hv
    · rw [SimpleGraph.degree]
      congr 1; ext w
      rw [mem_neighborFinset, Finset.mem_inter, mem_neighborFinset]
      change (v ∈ (A : Set V) ∧ w ∈ (A : Set V) ∧ G.Adj v w) ↔ G.Adj v w ∧ w ∈ A
      simp [hv, and_comm]
    · rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_neighborFinset] at hw
      exact hv hw.1
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (inducedSubgraph G (A : Set V))
  rw [← hsum]
  calc cutEdges G A A
      = ∑ a ∈ A, (inducedSubgraph G (A : Set V)).degree a := by
        unfold cutEdges
        refine Finset.sum_congr rfl fun a ha => by rw [hdeg a, if_pos ha]
    _ = ∑ v : V, (inducedSubgraph G (A : Set V)).degree v := by
        refine Finset.sum_subset (Finset.subset_univ A) fun v _ hv => by
          rw [hdeg v, if_neg hv]

open Classical in
lemma degree_sdiff_add {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G) (v : V) :
    (G \ H).degree v + H.degree v = G.degree v := by
  simp only [SimpleGraph.degree]
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext w
    simp only [Finset.mem_union, mem_neighborFinset, sdiff_adj]
    exact ⟨fun h => h.elim (fun x => x.1) (fun x => hle x),
      fun h => by by_cases hw : H.Adj v w; exact Or.inr hw; exact Or.inl ⟨h, hw⟩⟩
  · rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_neighborFinset, sdiff_adj] at hw₁
    rw [mem_neighborFinset] at hw₂
    exact hw₁.2 hw₂

open Classical in
lemma edgeFinset_card_sdiff_add {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G) :
    (G \ H).edgeFinset.card + H.edgeFinset.card = G.edgeFinset.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, sdiff_adj]
      exact ⟨fun h => h.elim (fun x => x.1) (fun x => hle x),
        fun h => by by_cases hw : H.Adj u v; exact Or.inr hw; exact Or.inl ⟨h, hw⟩⟩
  · rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, sdiff_adj] at he₁
      rw [mem_edgeFinset, mem_edgeSet] at he₂
      exact he₁.2 he₂

open Classical in
lemma degree_removePacking_add {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Finset G.Subgraph} (hpd : Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet))
    (v : V) :
    (removePacking G D).degree v + ∑ H ∈ D, H.spanningCoe.degree v = G.degree v := by
  have h1 := degree_sdiff_add (packingGraph_le G D) v
  have hrem_deg : (removePacking G D).degree v = (G \ packingGraph G D).degree v := by
    simp only [SimpleGraph.degree]
    congr 1; ext w
    rw [mem_neighborFinset, mem_neighborFinset]
    rfl
  rw [hrem_deg]
  suffices hpack : (packingGraph G D).degree v = ∑ H ∈ D, H.spanningCoe.degree v by
    rw [← hpack]; exact h1
  simp only [SimpleGraph.degree]
  rw [← Finset.card_biUnion]
  · congr 1; ext w
    simp only [Finset.mem_biUnion, mem_neighborFinset, Subgraph.spanningCoe_adj]
    change (fromEdgeSet (⋃ H ∈ D, H.edgeSet)).Adj v w ↔ ∃ H ∈ D, H.Adj v w
    rw [fromEdgeSet_adj, Set.mem_iUnion₂]
    constructor
    · rintro ⟨⟨H, hH, he⟩, _⟩
      exact ⟨H, hH, he⟩
    · rintro ⟨H, hH, he⟩
      exact ⟨⟨H, hH, he⟩, (H.adj_sub he).ne⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    rw [mem_neighborFinset, Subgraph.spanningCoe_adj] at hw₁ hw₂
    have he₁ : s(v, w) ∈ H₁.edgeSet := hw₁
    have he₂ : s(v, w) ∈ H₂.edgeSet := hw₂
    exact Set.disjoint_left.mp (hpd hH₁ hH₂ hne) he₁ he₂

open Classical in
lemma edgeFinset_card_removePacking_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {D : Finset G.Subgraph} (hP : IsCycleEdgePacking G D) (hne : D.Nonempty) :
    (removePacking G D).edgeFinset.card < G.edgeFinset.card := by
  have h1 := edgeFinset_card_sdiff_add (packingGraph_le G D)
  have hrem_card : (removePacking G D).edgeFinset.card = (G \ packingGraph G D).edgeFinset.card := by
    congr 1; ext e
    rw [mem_edgeFinset, mem_edgeFinset]
    rfl
  rw [hrem_card]
  obtain ⟨H, hH⟩ := hne
  obtain ⟨e, he⟩ := edgeSet_nonempty_of_isCycleOrEdge (hP.1 H hH)
  have he' : e ∈ (packingGraph G D).edgeFinset := by
    rw [mem_edgeFinset, packingGraph_edgeSet]
    exact Set.mem_biUnion hH he
  have hpos : 0 < (packingGraph G D).edgeFinset.card := Finset.card_pos.mpr ⟨e, he'⟩
  omega

end GraphCounting

end Erdos184
