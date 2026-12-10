import FormalConjecturesUtil

/-!
# Reducing cycle-and-edge decompositions to Eulerian cycle decompositions

All subtractions and inclusions of `SimpleGraph V` below keep the entire vertex type `V`.
Thus extracting a maximal even-degree subgraph does not increase the vertex parameter in a
cycle bound. The pieces of a decomposition, in contrast, are `Subgraph`s with their own
vertex sets: a cycle piece must be connected and 2-regular on those vertices.

`linear_bound_of_eulerian` takes the even-degree cycle bound as a hypothesis, and
`linear_bound_of_connected_eulerian` only requires it for connected graphs. Neither theorem
proves that hypothesis. `asymptotic_bound_of_eulerian` packages the reduction with the witness
`f n = (C + 1) * n`.
-/

open SimpleGraph

namespace Erdos184Preparation

open scoped Classical

variable {V : Type*} [Fintype V]

/-- The even-degree condition, allowing isolated vertices and multiple components. -/
def EvenDegrees (G : SimpleGraph V) : Prop := ∀ v, Even (G.degree v)

private theorem evenDegrees_bot : EvenDegrees (⊥ : SimpleGraph V) := by
  intro v
  simp [degree]

private theorem evenDegrees_sup_of_disjoint {H K : SimpleGraph V} (hH : EvenDegrees H)
    (hK : EvenDegrees K) (hd : Disjoint H K) : EvenDegrees (H ⊔ K) := by
  intro v
  rw [degree, neighborFinset_sup, Finset.card_union_of_disjoint
    (disjoint_neighborFinset_of_disjoint H K v hd)]
  exact (hH v).add (hK v)

private theorem evenDegrees_of_isCycles {K : SimpleGraph V} (h : K.IsCycles) : EvenDegrees K := by
  intro v
  by_cases hv : (K.neighborSet v).Nonempty
  · have htwo : K.degree v = 2 := (Set.ncard_eq_toFinset_card' _).symm.trans (h hv)
    simp [htwo]
  · have hz : K.degree v = 0 := Nat.eq_zero_of_not_pos (fun hp ↦ hv (degree_pos_iff_nonempty.mp hp))
    simp [hz]

/-- A finite forest has at most as many edges as vertices, including on the empty vertex type. -/
theorem card_edges_le_vertices_of_acyclic {F : SimpleGraph V} [Fintype F.edgeSet]
    (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V := by
  cases isEmpty_or_nonempty V with
  | inl hempty => simpa using (card_edgeFinset_le_card_choose_two (G := F))
  | inr hnonempty =>
    obtain ⟨T, hFT, _, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic (le_top (a := F)) hF
    have hle := Finset.card_le_card (edgeFinset_mono hFT)
    have hcard := hT.card_edgeFinset
    omega

/-- A cycle in the unused edges could be added to a maximal even-degree subgraph, so the
unused edges form a forest. -/
theorem acyclic_sdiff_of_maximal_even {G H : SimpleGraph V}
    (h : Maximal (fun K ↦ K ≤ G ∧ EvenDegrees K) H) : (G \ H).IsAcyclic := by
  intro v p hp
  let K := p.toSubgraph.spanningCoe
  have hK : K ≤ G \ H := p.toSubgraph.spanningCoe_le
  have hd : Disjoint H K := disjoint_sdiff_self_right.mono_right hK
  have heven : EvenDegrees K := evenDegrees_of_isCycles hp.isCycles_spanningCoe_toSubgraph
  have hle : H ⊔ K ≤ H := h.2 ⟨sup_le h.1.1 (hK.trans sdiff_le),
    evenDegrees_sup_of_disjoint h.1.2 heven hd⟩ le_sup_left
  have ha : K.Adj v p.snd := Walk.adj_toSubgraph_iff_mem_edges.mpr
    (Walk.mk_start_snd_mem_edges hp.not_nil)
  exact (hK ha).2 (hle (Or.inr ha))

/-- Extract a maximal Eulerian (even-degree) spanning subgraph. Its edge complement inside
`G` is a forest with at most `Fintype.card V` edges. -/
theorem exists_maximal_even_with_forest (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, Maximal (fun K ↦ K ≤ G ∧ EvenDegrees K) H ∧
      (G \ H).IsAcyclic ∧ (G \ H).edgeFinset.card ≤ Fintype.card V := by
  obtain ⟨H, hH⟩ := exists_maximal_of_wellFoundedGT (fun K ↦ K ≤ G ∧ EvenDegrees K)
    ⟨⊥, bot_le, evenDegrees_bot⟩
  have hF := acyclic_sdiff_of_maximal_even hH
  exact ⟨H, hH, hF, card_edges_le_vertices_of_acyclic hF⟩

/-- Cycle pieces are tested on their own vertex sets, not on the spanning graph. -/
def IsCycleGraph (K : SimpleGraph V) : Prop := K.Connected ∧ K.IsRegularOfDegree 2

/-- The cycle-or-single-edge predicate used in the decomposition target. -/
def IsCycleOrEdge (K : SimpleGraph V) : Prop := IsCycleGraph K ∨ K.edgeFinset.card = 1

private theorem coe_card_edgeFinset {G : SimpleGraph V} (S : G.Subgraph) :
    S.coe.edgeFinset.card = S.edgeSet.ncard := by
  rw [← S.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
    (Sym2.map.injective Subtype.val_injective), Set.ncard_eq_toFinset_card']
  rfl

omit [Fintype V] in
private theorem exists_single_edge_piece {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ S : G.Subgraph, S.edgeSet = {e} := by
  induction e using Sym2.ind with
  | h v w => exact ⟨G.subgraphOfAdj he, edgeSet_subgraphOfAdj he⟩

/-- Decompose a graph into singleton edges, without charging any pieces for isolated vertices. -/
theorem singleton_decomposition (F : SimpleGraph V) [Fintype F.edgeSet] :
    ∃ E : Finset F.Subgraph, (∀ S ∈ E, S.coe.edgeFinset.card = 1) ∧
      IsDecomposition F E ∧ E.card ≤ F.edgeFinset.card := by
  choose piece hp using fun a : F.edgeFinset ↦
    exists_single_edge_piece (mem_edgeFinset.mp a.property)
  refine ⟨F.edgeFinset.attach.image piece, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    simp [coe_card_edgeFinset, hp]
  · intro S hS T hT hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hT
    change Disjoint (piece a).edgeSet (piece b).edgeSet
    rw [hp a, hp b, Set.disjoint_singleton]
    exact fun hab ↦ hne (congrArg piece (Subtype.ext hab))
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun S _ ↦ S.edgeSet_subset)
    intro e he
    let a : F.edgeFinset := ⟨e, mem_edgeFinset.mpr he⟩
    refine Set.mem_iUnion₂.mpr ⟨piece a, Finset.mem_image_of_mem _ (Finset.mem_attach _ a), ?_⟩
    rw [hp]
    exact Set.mem_singleton _
  · exact Finset.card_image_le.trans Finset.card_attach.le

/-- Change only the ambient graph of a piece. The vertex set and adjacency of the piece
are definitionally unchanged. -/
private def liftPiece {G H : SimpleGraph V} (hle : H ≤ G) (S : H.Subgraph) : G.Subgraph where
  verts := S.verts
  Adj := S.Adj
  adj_sub h := hle (S.adj_sub h)
  edge_vert := S.edge_vert
  symm := S.symm

omit [Fintype V] in
private theorem disjoint_liftPieces {G H : SimpleGraph V} (hle : H ≤ G) {D : Finset H.Subgraph}
    (hD : IsDecomposition H D) :
    Set.PairwiseDisjoint (D.image (liftPiece hle) : Set G.Subgraph) Subgraph.edgeSet := by
  intro S hS T hT hne
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hT
  exact hD.1 ha hb (ne_of_apply_ne _ hne)

/-- Extend any cycle decomposition of a spanning subgraph `H ≤ G`, adding at most one
piece for each edge in `G` not in `H`. -/
theorem extend_cycle_decomposition {G H : SimpleGraph V} (hle : H ≤ G) {D : Finset H.Subgraph}
    (hc : ∀ S ∈ D, IsCycleGraph S.coe) (hD : IsDecomposition H D) :
    ∃ A : Finset G.Subgraph, (∀ S ∈ A, IsCycleOrEdge S.coe) ∧ IsDecomposition G A ∧
      A.card ≤ D.card + (G \ H).edgeFinset.card := by
  obtain ⟨E, he, hE, hcardE⟩ := singleton_decomposition (G \ H)
  let l := liftPiece hle
  let r := liftPiece (sdiff_le : G \ H ≤ G)
  refine ⟨D.image l ∪ E.image r, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Or.inl (hc a ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (he a ha)
  · rw [Finset.coe_union]
    apply (disjoint_liftPieces hle hD).union (disjoint_liftPieces sdiff_le hE)
    intro S hS T hT _
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hT
    have hd : Disjoint H (G \ H) := disjoint_sdiff_self_right
    exact (disjoint_edgeSet.mpr hd).mono a.edgeSet_subset b.edgeSet_subset
  · simp only [Finset.set_biUnion_union, Finset.set_biUnion_finset_image]
    change (⋃ a ∈ D, a.edgeSet) ∪ (⋃ b ∈ E, b.edgeSet) = G.edgeSet
    rw [hD.2, hE.2, ← edgeSet_sup, sup_sdiff_cancel_right hle]
  · exact (Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le (Finset.card_image_le.trans hcardE))

universe u

/-- The uniform input sought in the Eulerian case. No connectivity is required here. -/
def EulerianCycleBound (C : ℝ) : Prop :=
  ∀ {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U), EvenDegrees H →
    ∃ D : Finset H.Subgraph, (∀ S ∈ D, IsCycleGraph S.coe) ∧ IsDecomposition H D ∧
      (D.card : ℝ) ≤ C * Fintype.card U

/-- A `C n` Eulerian bound gives a `(C+1) n` cycle-or-edge bound, with the same vertex
parameter and without an additive constant. -/
theorem linear_bound_of_eulerian {C : ℝ} (hC : EulerianCycleBound.{u} C)
    {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U) :
    ∃ A : Finset G.Subgraph, (∀ S ∈ A, IsCycleOrEdge S.coe) ∧ IsDecomposition G A ∧
      (A.card : ℝ) ≤ (C + 1) * Fintype.card U := by
  obtain ⟨H, hmax, _, hforest⟩ := exists_maximal_even_with_forest G
  obtain ⟨D, hc, hD, hn⟩ := hC H hmax.1.2
  obtain ⟨A, ha, hA, hsize⟩ := extend_cycle_decomposition hmax.1.1 hc hD
  refine ⟨A, ha, hA, ?_⟩
  have htotal : A.card ≤ D.card + Fintype.card U := hsize.trans (Nat.add_le_add_left hforest _)
  calc (A.card : ℝ) ≤ (D.card : ℝ) + Fintype.card U := by exact_mod_cast htotal
       _ ≤ C * Fintype.card U + Fintype.card U := add_le_add hn le_rfl
       _ = (C + 1) * Fintype.card U := by ring

/-- Conditional reduction in the asymptotic form, with explicit witness `f n = (C+1)n`. -/
theorem asymptotic_bound_of_eulerian {C : ℝ} (hC : EulerianCycleBound.{u} C) :
    ∃ f : ℕ → ℝ, (f =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
        ∃ A : Finset G.Subgraph, (∀ S ∈ A, IsCycleOrEdge S.coe) ∧ IsDecomposition G A ∧
          (A.card : ℝ) ≤ f (Fintype.card U) :=
  ⟨fun n ↦ (C + 1) * n, Asymptotics.isBigO_const_mul_self _ _ _,
    fun G ↦ linear_bound_of_eulerian hC G⟩

/- If “Eulerian” includes connectivity

A cycle bound for connected even-degree graphs suffices as well. Apply it to each connected
component and use the fact that the component vertex counts sum to the original vertex count.
-/

/-- Version of the input that only has to handle connected even-degree graphs. -/
def ConnectedEulerianCycleBound (C : ℝ) : Prop :=
  ∀ {U : Type u} [Fintype U] [DecidableEq U] (H : SimpleGraph U), H.Connected → EvenDegrees H →
    ∃ D : Finset H.Subgraph, (∀ S ∈ D, IsCycleGraph S.coe) ∧ IsDecomposition H D ∧
      (D.card : ℝ) ≤ C * Fintype.card U

private theorem evenDegrees_component {G : SimpleGraph V} (hG : EvenDegrees G)
    (c : G.ConnectedComponent) : EvenDegrees c.toSimpleGraph := by
  intro v
  have hs : G.neighborSet v.val ⊆ c.supp := fun _ hw ↦ c.mem_supp_of_adj_mem_supp v.2 hw
  have hd := degree_induce_of_neighborSet_subset (s := c.supp) (v := v) hs
  convert! hd.symm ▸ (hG v.val) using 2

private theorem isCycleGraph_of_iso {W : Type*} [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V}
    (i : H ≃g G) (hH : IsCycleGraph H) : IsCycleGraph G := by
  refine ⟨i.connected_iff.mp hH.1, ?_⟩
  intro v
  obtain ⟨u, rfl⟩ := i.surjective v
  exact (i.degree_eq u).trans (hH.2 u)

omit [Fintype V] in
private theorem component_sym2_ne {G : SimpleGraph V} {c d : G.ConnectedComponent} (hcd : c ≠ d)
    (x : Sym2 c) (y : Sym2 d) :
    Sym2.map c.toSimpleGraph_hom x ≠ Sym2.map d.toSimpleGraph_hom y := by
  change Sym2.map Subtype.val x ≠ Sym2.map Subtype.val y
  intro hxy
  have hx : x.out.1.val ∈ Sym2.map Subtype.val x := Sym2.mem_map.mpr ⟨_, x.out_fst_mem, rfl⟩
  rw [hxy] at hx
  obtain ⟨v, _, hv⟩ := Sym2.mem_map.mp hx
  exact hcd (ConnectedComponent.eq_of_common_vertex x.out.1.2 (hv ▸ v.2))

/-- Componentwise gluing loses nothing in the Eulerian constant. -/
theorem eulerian_bound_of_connected {C : ℝ} (hC : ConnectedEulerianCycleBound.{u} C) :
    EulerianCycleBound.{u} C := by
  intro U _ _ G hG
  choose D hc hD hn using fun c : G.ConnectedComponent ↦
    hC c.toSimpleGraph c.connected_toSimpleGraph (evenDegrees_component hG c)
  let I := (c : G.ConnectedComponent) × ↥(D c)
  let piece : I → G.Subgraph := fun ⟨c, P⟩ ↦ P.val.map c.toSimpleGraph_hom
  refine ⟨Finset.univ.image piece, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro P hP
    obtain ⟨⟨c, S⟩, _, rfl⟩ := Finset.mem_image.mp hP
    let inc := c.toSimpleGraph_hom.toCopy Subtype.val_injective
    exact isCycleGraph_of_iso (inc.isoSubgraphMap S.val) (hc c _ S.2)
  · intro P hP Q hQ hne
    obtain ⟨⟨c, S⟩, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨⟨d, T⟩, _, rfl⟩ := Finset.mem_image.mp hQ
    change Disjoint (S.val.map c.toSimpleGraph_hom).edgeSet (T.val.map d.toSimpleGraph_hom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    by_cases h : c = d
    · subst d
      apply Set.disjoint_image_of_injective (Sym2.map.injective Subtype.val_injective)
      exact (hD c).1 S.2 T.2 (fun h ↦ hne (congrArg (Subgraph.map c.toSimpleGraph_hom) h))
    · exact Set.disjoint_image_image (fun x _ y _ ↦ component_sym2_ne h x y)
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun S _ ↦ S.edgeSet_subset)
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      let c := G.connectedComponentMk u
      let u' : c := ⟨u, rfl⟩
      let v' : c := ⟨v, c.mem_supp_of_adj_mem_supp u'.2 he⟩
      have hev : s(u', v') ∈ c.toSimpleGraph.edgeSet := he
      rw [← (hD c).2] at hev
      obtain ⟨S, hS, heS⟩ := Set.mem_iUnion₂.mp hev
      let i : I := ⟨c, ⟨S, hS⟩⟩
      refine Set.mem_iUnion₂.mpr ⟨piece i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      change s(u, v) ∈ (S.map c.toSimpleGraph_hom).edgeSet
      rw [Subgraph.edgeSet_map]
      exact ⟨s(u', v'), heS, rfl⟩
  · have hsize : (Finset.univ.image piece).card ≤ ∑ c, (D c).card := calc
        _ ≤ Fintype.card I := Finset.card_image_le.trans Finset.card_univ.le
        _ = _ := by simp [I, Fintype.card_sigma]
    have hverts : ∑ c : G.ConnectedComponent, Fintype.card c = Fintype.card U := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv G.connectedComponentMk)
    calc ((Finset.univ.image piece).card : ℝ) ≤ ∑ c, ((D c).card : ℝ) := by exact_mod_cast hsize
         _ ≤ ∑ c : G.ConnectedComponent, C * Fintype.card c := Finset.sum_le_sum fun c _ ↦ hn c
         _ = C * Fintype.card U := by rw [← Finset.mul_sum, ← Nat.cast_sum, hverts]

/-- The linear reduction also works if the cycle-bound hypothesis only covers connected
Eulerian graphs. -/
theorem linear_bound_of_connected_eulerian {C : ℝ} (hC : ConnectedEulerianCycleBound.{u} C)
    {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U) :
    ∃ A : Finset G.Subgraph, (∀ S ∈ A, IsCycleOrEdge S.coe) ∧ IsDecomposition G A ∧
      (A.card : ℝ) ≤ (C + 1) * Fintype.card U :=
  linear_bound_of_eulerian (eulerian_bound_of_connected hC) G

end Erdos184Preparation
