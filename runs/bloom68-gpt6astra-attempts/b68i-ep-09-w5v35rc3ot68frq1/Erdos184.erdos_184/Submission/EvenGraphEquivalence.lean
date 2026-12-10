import Submission.EvenGraphReduction

/-!
# Exact equivalence with a uniform bound for even graphs

Continuation of `EvenGraphReduction`. No conjectural bound is asserted.
Cycles are actual subgraphs with connected, 2-regular `coe` graphs, and all
decompositions are exact edge partitions.
-/

open Filter SimpleGraph

namespace Erdos184Reduction

set_option backward.isDefEq.respectTransparency false

universe u

/-- Removing an even spanning subgraph preserves even degrees. -/
theorem even_sdiff_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hHG : H ≤ G) (hG : EvenGraph G) (hH : EvenGraph H) : EvenGraph (G \ H) := by
  classical
  intro v
  have hs : H.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    simpa using hHG (show H.Adj v w from by simpa using hw)
  have hd : (G \ H).degree v + H.degree v = G.degree v := by
    simpa only [← card_neighborFinset_eq_degree, neighborFinset_sdiff] using
      Finset.card_sdiff_add_card_eq_card hs
  have heG := hG v
  have heH := hH v
  simp only [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at hd heG heH ⊢
  obtain ⟨a, ha⟩ := heG
  obtain ⟨b, hb⟩ := heH
  exact ⟨a - b, by omega⟩

/-- A finite even forest has no edges (a longest nontrivial path would give a leaf). -/
theorem even_acyclic_eq_bot {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : EvenGraph G) (hF : G.IsAcyclic) : G = ⊥ := by
  classical
  apply eq_bot_iff.mpr
  intro a b hab
  let : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hlong := hmax a b (.cons hab .nil) (by simp [hab.ne])
  have hnil : ¬p.Nil := by
    intro hn
    have hz := Walk.length_eq_zero_iff.mpr hn
    simp [hz] at hlong
  have hdeg : G.degree u = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.snd, p.adj_snd hnil, ?_⟩
    intro w hadj
    apply hF.eq_snd_of_adj_start hp hadj
    by_contra hs
    have hle := hmax w v (p.cons hadj.symm) (hp.cons hs)
    simp at hle
  have he := hG u
  rw [hdeg] at he
  norm_num at he

open scoped Classical in
/-- A simple cycle walk supplies the target's exact connected, 2-regular piece. -/
theorem isCycle_toSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) : IsCycle p.toSubgraph.coe := by
  classical
  refine ⟨p.toSubgraph_connected, ?_⟩
  intro w
  rw [Subgraph.coe_degree, ← Subgraph.finset_card_neighborSet_eq_degree]
  have h := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)
  simpa only [Set.ncard_eq_toFinset_card'] using h

open scoped Classical in
/-- A target-cycle, viewed as a spanning graph, is even, including outside isolates. -/
theorem even_spanningCoe_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {K : G.Subgraph} (hK : IsCycle K.coe) : EvenGraph K.spanningCoe := by
  classical
  intro v
  rw [Subgraph.degree_spanningCoe]
  by_cases hv : v ∈ K.verts
  · have hd := hK.2 (⟨v, hv⟩ : K.verts)
    rw [Subgraph.coe_degree] at hd
    rw [hd]
    exact ⟨1, rfl⟩
  · rw [K.degree_of_notMem_verts hv]
    exact ⟨0, rfl⟩

open scoped Classical in
/-- Explicit-image version of the lifting construction, retaining its cycle witnesses. -/
theorem edgePartition_lift_image {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (hHG : H ≤ G) (D : Finset H.Subgraph)
    (hg : ∀ K ∈ D, IsCycleOrEdge K.coe) (hp : IsDecomposition H D) :
    EdgePartition G H.edgeSet (D.image (liftPiece hHG)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    exact hg L hL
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

open scoped Classical in
/-- UNCONDITIONAL: every finite even graph has an exact partition into connected
2-regular subgraphs, with at most one piece per edge. This is not a linear-in-order bound. -/
theorem even_cycle_partition_le_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : EvenGraph G) :
    ∃ D : Finset G.Subgraph, (∀ K ∈ D, IsCycle K.coe) ∧
      IsDecomposition G D ∧ D.card ≤ G.edgeFinset.card := by
  classical
  induction hn : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hF : G.IsAcyclic
    · have hbot := even_acyclic_eq_bot hG hF
      refine ⟨∅, by simp, ⟨by simp, by simp [hbot]⟩, by simp⟩
    · obtain ⟨v, p, hp⟩ : ∃ (v : V) (p : G.Walk v v), p.IsCycle := by
        simpa only [SimpleGraph.IsAcyclic, not_forall, not_not] using hF
      let K := p.toSubgraph
      let H := K.spanningCoe
      have hHG : H ≤ G := K.spanningCoe_le
      have hH : EvenGraph H := even_of_isCycles hp.isCycles_spanningCoe_toSubgraph
      have hK : IsCycle K.coe := isCycle_toSubgraph hp
      have hpos : 0 < H.edgeFinset.card := by
        rw [Finset.card_pos, edgeFinset_nonempty]
        intro heq
        have htwo := hp.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support
        have hz : K.neighborSet v = ∅ := by
          ext w
          change H.Adj v w ↔ False
          simp [heq]
        rw [hz] at htwo
        simp at htwo
      have hcount : (G \ H).edgeFinset.card + H.edgeFinset.card = G.edgeFinset.card := by
        rw [edgeFinset_sdiff]
        exact Finset.card_sdiff_add_card_eq_card (edgeFinset_mono hHG)
      have hlt : (G \ H).edgeFinset.card < n := by omega
      obtain ⟨D, hg, hd, hc⟩ := ih _ hlt (G \ H) (even_sdiff_of_le hHG hG hH)
        (by simp only [edgeFinset_card, ← Nat.card_eq_fintype_card])
      let D' := D.image (liftPiece (sdiff_le : G \ H ≤ G))
      have hD' : EdgePartition G (G \ H).edgeSet D' :=
        edgePartition_lift_image sdiff_le D (fun L hL ↦ Or.inl (hg L hL)) hd
      have hD'good : ∀ L ∈ D', IsCycle L.coe := by
        intro L hL
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hL
        exact hg M hM
      have hsingle : EdgePartition G H.edgeSet {K} := by
        refine ⟨by simpa using (show IsCycleOrEdge K.coe from Or.inl hK), ?_, ?_⟩
        · simp
        · simp [H, Subgraph.edgeSet_spanningCoe]
      have hdisj : Disjoint H.edgeSet (G \ H).edgeSet := by
        rw [edgeSet_sdiff]
        exact Set.disjoint_sdiff_right
      have hcover : H.edgeSet ∪ (G \ H).edgeSet = G.edgeSet := by
        rw [edgeSet_sdiff]
        exact Set.union_sdiff_cancel (edgeSet_mono hHG)
      have hpart := union_edge_partitions hsingle hD' hdisj
      refine ⟨{K} ∪ D', ?_, ⟨hpart.2.1, hpart.2.2.trans hcover⟩, ?_⟩
      · intro L hL
        rcases Finset.mem_union.mp hL with hL | hL
        · exact Finset.mem_singleton.mp hL ▸ hK
        · exact hD'good L hL
      · have hcard : D'.card ≤ D.card := Finset.card_image_le
        have hu := Finset.card_union_le ({K} : Finset G.Subgraph) D'
        simp only [Finset.card_singleton] at hu
        omega

/-- The spanning union retains exactly the ambient edge sets of its pieces. -/
theorem edgeSet_sup_pieces {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : Finset G.Subgraph) :
    (D.sup Subgraph.spanningCoe).edgeSet = ⋃ K ∈ D, K.edgeSet := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert K D hKD ih =>
    simp [Finset.sup_insert, edgeSet_sup, Subgraph.edgeSet_spanningCoe, ih]

open scoped Classical in
/-- The spanning union of an edge-disjoint family of target-cycles is even. -/
theorem even_sup_cycle_pieces {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : Finset G.Subgraph) (hg : ∀ K ∈ D, IsCycle K.coe)
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) (fun K ↦ K.edgeSet)) :
    EvenGraph (D.sup Subgraph.spanningCoe) := by
  classical
  revert hg hd
  induction D using Finset.induction_on with
  | empty =>
    intro _ _ v
    simp [Finset.sup_empty, degree, neighborFinset]
  | @insert K D hKD ih =>
    intro hg hd
    rw [Finset.sup_insert]
    apply even_sup_of_edge_disjoint (even_spanningCoe_of_isCycle (hg K (by simp)))
      (ih (fun L hL ↦ hg L (by simp [hL])) (fun L hL M hM hLM ↦
        hd (by simp [hL]) (by simp [hM]) hLM))
    rw [Subgraph.edgeSet_spanningCoe, edgeSet_sup_pieces]
    refine Set.disjoint_iUnion_right.mpr fun L ↦ Set.disjoint_iUnion_right.mpr fun hL ↦ ?_
    exact hd (by simp) (by simp [hL]) (by rintro rfl; exact hKD hL)

open scoped Classical in
/-- UNCONDITIONAL: in an even graph, a mixed cycle/edge partition can be replaced
by a pure cycle partition without increasing its number of pieces. The unused
single-edge block is still even and is decomposed by `even_cycle_partition_le_edges`. -/
theorem mixed_partition_to_cycles {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : EvenGraph G) (D : Finset G.Subgraph)
    (hg : ∀ K ∈ D, IsCycleOrEdge K.coe) (hp : IsDecomposition G D) :
    ∃ E : Finset G.Subgraph, (∀ K ∈ E, IsCycle K.coe) ∧
      IsDecomposition G E ∧ E.card ≤ D.card := by
  classical
  let C := D.filter (fun K ↦ IsCycle K.coe)
  let S := D.filter (fun K ↦ ¬IsCycle K.coe)
  let H := C.sup Subgraph.spanningCoe
  let R := G \ H
  have hCgood : ∀ K ∈ C, IsCycle K.coe := fun _ hK ↦ (Finset.mem_filter.mp hK).2
  have hCdisj : Set.PairwiseDisjoint (C : Set G.Subgraph) (fun K ↦ K.edgeSet) := by
    intro K hK L hL hKL
    exact hp.1 (Finset.mem_filter.mp hK).1 (Finset.mem_filter.mp hL).1 hKL
  have hHG : H ≤ G := Finset.sup_le (fun K _ ↦ K.spanningCoe_le)
  have hH : EvenGraph H := even_sup_cycle_pieces C hCgood hCdisj
  have hR : EvenGraph R := even_sdiff_of_le hHG hG hH
  have hHedge : H.edgeSet = ⋃ K ∈ C, K.edgeSet := edgeSet_sup_pieces C
  have hRedge : R.edgeSet = ⋃ K ∈ S, K.edgeSet := by
    rw [show R.edgeSet = G.edgeSet \ H.edgeSet from edgeSet_sdiff G H]
    ext e
    constructor
    · rintro ⟨heG, heH⟩
      rw [← hp.2] at heG
      obtain ⟨K, heG⟩ := Set.mem_iUnion.mp heG
      obtain ⟨hK, heK⟩ := Set.mem_iUnion.mp heG
      have hn : ¬IsCycle K.coe := by
        intro hcycle
        apply heH
        rw [hHedge]
        exact Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨hK, hcycle⟩, heK⟩⟩
      exact Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hK, hn⟩, heK⟩⟩
    · intro he
      obtain ⟨K, he⟩ := Set.mem_iUnion.mp he
      obtain ⟨hK, heK⟩ := Set.mem_iUnion.mp he
      have hKS := Finset.mem_filter.mp hK
      refine ⟨K.edgeSet_subset heK, ?_⟩
      intro heH
      rw [hHedge] at heH
      obtain ⟨L, heH⟩ := Set.mem_iUnion.mp heH
      obtain ⟨hL, heL⟩ := Set.mem_iUnion.mp heH
      have hLC := Finset.mem_filter.mp hL
      exact Set.disjoint_left.mp
        (hp.1 hKS.1 hLC.1 (by rintro rfl; exact hKS.2 hLC.2)) heK heL
  have hScard : ∀ K ∈ S, K.edgeSet.ncard = 1 := by
    intro K hK
    have hm := Finset.mem_filter.mp hK
    have he := (hg K hm.1).resolve_left hm.2
    rwa [coe_edge_card] at he
  have hRcard : R.edgeFinset.card ≤ S.card := by
    have hb := S.set_ncard_biUnion_le (fun K : G.Subgraph ↦ K.edgeSet)
    rw [← hRedge] at hb
    have heq : R.edgeSet.ncard = R.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card']
      rfl
    rw [heq] at hb
    calc
      R.edgeFinset.card ≤ ∑ K ∈ S, K.edgeSet.ncard := hb
      _ = ∑ _K ∈ S, (1 : ℕ) := Finset.sum_congr rfl hScard
      _ = S.card := by simp
  obtain ⟨B, hBg, hBp, hBc⟩ := even_cycle_partition_le_edges R hR
  let B' := B.image (liftPiece (sdiff_le : R ≤ G))
  have hB' : EdgePartition G R.edgeSet B' :=
    edgePartition_lift_image sdiff_le B (fun K hK ↦ Or.inl (hBg K hK)) hBp
  have hB'good : ∀ K ∈ B', IsCycle K.coe := by
    intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    exact hBg L hL
  have hC : EdgePartition G H.edgeSet C :=
    ⟨fun K hK ↦ Or.inl (hCgood K hK), hCdisj, hHedge.symm⟩
  have hdisj : Disjoint H.edgeSet R.edgeSet := by
    rw [show R.edgeSet = G.edgeSet \ H.edgeSet from edgeSet_sdiff G H]
    exact Set.disjoint_sdiff_right
  have hcover : H.edgeSet ∪ R.edgeSet = G.edgeSet := by
    rw [show R.edgeSet = G.edgeSet \ H.edgeSet from edgeSet_sdiff G H]
    exact Set.union_sdiff_cancel (edgeSet_mono hHG)
  have hpart := union_edge_partitions hC hB' hdisj
  refine ⟨C ∪ B', ?_, ⟨hpart.2.1, hpart.2.2.trans hcover⟩, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact hCgood K hK
    · exact hB'good K hK
  · have hBcard : B'.card ≤ B.card := Finset.card_image_le
    have hsplit : C.card + S.card = D.card :=
      Finset.card_filter_add_card_filter_not (s := D) (fun K : G.Subgraph ↦ IsCycle K.coe)
    have hnorm : B.card ≤ R.edgeFinset.card := by
      simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using hBc
    calc
      (C ∪ B').card ≤ C.card + B'.card := Finset.card_union_le _ _
      _ ≤ C.card + S.card := Nat.add_le_add_left (hBcard.trans (hnorm.trans hRcard)) _
      _ = D.card := hsplit

/-- A uniform mixed bound yields the SAME coefficient for pure cycles in even graphs. -/
theorem uniform_cycle_edge_bound_implies_even {C : ℕ}
    (hC : UniformCycleEdgeBound.{u} C) : UniformEvenCycleBound.{u} C := by
  classical
  intro V _ _ G hG
  obtain ⟨D, hg, hp, hc⟩ := hC G
  obtain ⟨E, hEg, hEp, hEc⟩ := mixed_partition_to_cycles G hG D hg hp
  exact ⟨E, hEg, hEp, hEc.trans hc⟩

/-- Exact asymptotic-to-uniform argument from
`Erdos184Critical.faithful_implies_uniform`, reproduced for the reduction's
identical predicates. Order zero uses the empty partition. -/
theorem faithful_implies_uniform (h : FaithfulTarget.{u}) :
    ∃ C : ℕ, UniformCycleEdgeBound.{u} C := by
  classical
  obtain ⟨f, hf, hdec⟩ := h
  obtain ⟨A, _hApos, hA⟩ := Asymptotics.bound_of_isBigO_nat_atTop hf
  obtain ⟨C, hC⟩ := exists_nat_gt A
  refine ⟨C, ?_⟩
  intro V _ _ G
  by_cases hn : Fintype.card V = 0
  · let : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hG : G = ⊥ := by
      ext a b
      exact isEmptyElim a
    refine ⟨∅, by simp, ?_, by simp⟩
    constructor
    · simp
    · simp [hG]
  · obtain ⟨D, hgood, hpart, hcard⟩ := hdec G
    have hnonzero : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn
    have hb := hA hnonzero
    simp only [Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ (Fintype.card V : ℝ) from Nat.cast_nonneg _)] at hb
    have hc : (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ) := by
      calc
        (D.card : ℝ) ≤ f (Fintype.card V) := hcard
        _ ≤ |f (Fintype.card V)| := le_abs_self _
        _ ≤ A * (Fintype.card V : ℝ) := hb
        _ ≤ (C : ℝ) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right hC.le (Nat.cast_nonneg _)
    exact ⟨D, hgood, hpart, by exact_mod_cast hc⟩

/-- Exact equivalence of the two formulations of the mixed bound. -/
theorem faithful_iff_uniform :
    FaithfulTarget.{u} ↔ ∃ C : ℕ, UniformCycleEdgeBound.{u} C :=
  ⟨faithful_implies_uniform, fun ⟨_C, hC⟩ ↦ uniform_implies_faithful hC⟩

/-- The converse reduction. This is an implication, not an assertion of either bound. -/
theorem faithful_implies_universal_even_bound (h : FaithfulTarget.{u}) :
    ∃ C : ℕ, UniformEvenCycleBound.{u} C := by
  obtain ⟨C, hC⟩ := faithful_implies_uniform h
  exact ⟨C, uniform_cycle_edge_bound_implies_even hC⟩

/-- CONDITIONAL EQUIVALENCE ONLY: it does not prove the Erdős–Gallai target.
The forward direction preserves the mixed coefficient; the reverse direction
uses the existing reduction's coefficient C+1. -/
theorem faithful_iff_universal_even_bound :
    FaithfulTarget.{u} ↔ ∃ C : ℕ, UniformEvenCycleBound.{u} C :=
  ⟨faithful_implies_universal_even_bound, universal_even_bound_implies_target⟩

end Erdos184Reduction
