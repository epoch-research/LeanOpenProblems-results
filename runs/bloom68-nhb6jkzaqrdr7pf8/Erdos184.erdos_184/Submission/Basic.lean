import FormalConjecturesUtil

/-!
# Basic lemmas for Erdős Problem 184

Foundational definitions and decomposition combinators for decomposing finite simple graphs
into cycles and single edges.
-/

open SimpleGraph

namespace Erdos184

variable {V : Type*}

/--
A graph $H$ is a cycle or an edge if it is connected and 2-regular, or if it has exactly one edge.
-/
def IsCycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  open scoped Classical in
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

open scoped Classical in
theorem isCycleOrEdge_subgraphOfAdj [Fintype V] {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    IsCycleOrEdge (G.subgraphOfAdj h).coe := by
  unfold IsCycleOrEdge
  right
  have hcard := (IsTree.coe_subgraphOfAdj h).card_edgeFinset
  rw [Set.fintypeCard_eq_ncard] at hcard
  have hnc : (G.subgraphOfAdj h).verts.ncard = 2 := by
    rw [SimpleGraph.subgraphOfAdj_verts, Set.ncard_pair h.ne]
  convert Nat.succ_inj.mp (hcard.trans hnc)

open scoped Classical in
theorem isCycleOrEdge_toSubgraph_of_isCycle [Fintype V] {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) :
    IsCycleOrEdge p.toSubgraph.coe := by
  left
  refine ⟨p.toSubgraph_connected, fun ⟨v, hv⟩ ↦ ?_⟩
  have hmem : v ∈ p.support := p.mem_verts_toSubgraph.mp hv
  have hncard := hp.ncard_neighborSet_toSubgraph_eq_two hmem
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hncard

/-- Lift a subgraph of `G₁` to a subgraph of `G` when `G₁ ≤ G`. -/
@[simps]
def Subgraph.ofLe {G₁ G : SimpleGraph V} (h : G₁ ≤ G) (H : G₁.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub hx := h (H.adj_sub hx)
  edge_vert hx := H.edge_vert hx
  symm := H.symm

@[simp]
lemma Subgraph.ofLe_coe {G₁ G : SimpleGraph V} (h : G₁ ≤ G) (H : G₁.Subgraph) :
    (Subgraph.ofLe h H).coe = H.coe := rfl

@[simp]
lemma Subgraph.ofLe_edgeSet {G₁ G : SimpleGraph V} (h : G₁ ≤ G) (H : G₁.Subgraph) :
    (Subgraph.ofLe h H).edgeSet = H.edgeSet := rfl

/-- Embedding of `G₁.Subgraph` into `G.Subgraph` when `G₁ ≤ G`. -/
def Subgraph.ofLeEmbedding {G₁ G : SimpleGraph V} (h : G₁ ≤ G) :
    G₁.Subgraph ↪ G.Subgraph where
  toFun := Subgraph.ofLe h
  inj' _ _ heq := Subgraph.ext (congr_arg (Subgraph.verts (G := G)) heq)
    (congr_arg (Subgraph.Adj (G := G)) heq)

@[simp]
lemma Subgraph.ofLeEmbedding_apply {G₁ G : SimpleGraph V} (h : G₁ ≤ G) (H : G₁.Subgraph) :
    Subgraph.ofLeEmbedding h H = Subgraph.ofLe h H := rfl

open scoped Classical in
lemma exists_decomposition_sup [Fintype V] {G₁ G₂ : SimpleGraph V} (hdisj : Disjoint G₁ G₂)
    {D₁ : Finset G₁.Subgraph} {D₂ : Finset G₂.Subgraph}
    (hc₁ : ∀ H ∈ D₁, IsCycleOrEdge H.coe) (hd₁ : IsDecomposition G₁ D₁)
    (hc₂ : ∀ H ∈ D₂, IsCycleOrEdge H.coe) (hd₂ : IsDecomposition G₂ D₂) :
    ∃ D : Finset (G₁ ⊔ G₂).Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition (G₁ ⊔ G₂) D ∧
      D.card ≤ D₁.card + D₂.card := by
  have hle₁ : G₁ ≤ G₁ ⊔ G₂ := le_sup_left
  have hle₂ : G₂ ≤ G₁ ⊔ G₂ := le_sup_right
  let D₁' := D₁.map (Subgraph.ofLeEmbedding hle₁)
  let D₂' := D₂.map (Subgraph.ofLeEmbedding hle₂)
  refine ⟨D₁' ∪ D₂', ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hH₁ | hH₂
    · rcases Finset.mem_map.mp hH₁ with ⟨H₀, hH₀, rfl⟩
      exact hc₁ H₀ hH₀
    · rcases Finset.mem_map.mp hH₂ with ⟨H₀, hH₀, rfl⟩
      exact hc₂ H₀ hH₀
  · constructor
    · intro H₁ hH₁ H₂ hH₂ hne
      simp only [D₁', D₂', Finset.mem_coe, Finset.mem_union, Finset.mem_map,
        Subgraph.ofLeEmbedding_apply] at hH₁ hH₂
      rcases hH₁ with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩ <;>
      rcases hH₂ with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
      · exact hd₁.1 hA hB (by intro h; subst h; exact hne rfl)
      · exact Disjoint.mono A.edgeSet_subset B.edgeSet_subset
          (SimpleGraph.disjoint_edgeSet.mpr hdisj)
      · exact Disjoint.mono A.edgeSet_subset B.edgeSet_subset
          (SimpleGraph.disjoint_edgeSet.mpr hdisj.symm)
      · exact hd₂.1 hA hB (by intro h; subst h; exact hne rfl)
    · ext e
      simp only [D₁', D₂', Set.mem_iUnion, Finset.mem_union, Finset.mem_map,
        Subgraph.ofLeEmbedding_apply, SimpleGraph.edgeSet_sup,
        Set.mem_union, ← hd₁.2, ← hd₂.2]
      aesop
  · calc (D₁' ∪ D₂').card ≤ D₁'.card + D₂'.card := Finset.card_union_le _ _
      _ = D₁.card + D₂.card := by rw [Finset.card_map, Finset.card_map]

open scoped Classical in
lemma exists_decomposition_bot [Fintype V] :
    ∃ D : Finset (⊥ : SimpleGraph V).Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition (⊥ : SimpleGraph V) D ∧
      D.card = 0 := by
  refine ⟨∅, by simp, ⟨by simp, by simp⟩, rfl⟩

open scoped Classical in
lemma exists_decomposition_le_sdiff [Fintype V] {G₁ G : SimpleGraph V} (hle : G₁ ≤ G)
    {D₁ : Finset G₁.Subgraph} {D₂ : Finset (G \ G₁).Subgraph}
    (hc₁ : ∀ H ∈ D₁, IsCycleOrEdge H.coe) (hd₁ : IsDecomposition G₁ D₁)
    (hc₂ : ∀ H ∈ D₂, IsCycleOrEdge H.coe) (hd₂ : IsDecomposition (G \ G₁) D₂) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ D₁.card + D₂.card := by
  have hsdiff : G \ G₁ ≤ G := sdiff_le
  let D₁' := D₁.map (Subgraph.ofLeEmbedding hle)
  let D₂' := D₂.map (Subgraph.ofLeEmbedding hsdiff)
  refine ⟨D₁' ∪ D₂', ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hH₁ | hH₂
    · rcases Finset.mem_map.mp hH₁ with ⟨H₀, hH₀, rfl⟩
      exact hc₁ H₀ hH₀
    · rcases Finset.mem_map.mp hH₂ with ⟨H₀, hH₀, rfl⟩
      exact hc₂ H₀ hH₀
  · constructor
    · intro H₁ hH₁ H₂ hH₂ hne
      simp only [D₁', D₂', Finset.mem_coe, Finset.mem_union, Finset.mem_map,
        Subgraph.ofLeEmbedding_apply] at hH₁ hH₂
      rcases hH₁ with ⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩ <;>
      rcases hH₂ with ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩
      · exact hd₁.1 hA hB (by intro h; subst h; exact hne rfl)
      · exact Disjoint.mono A.edgeSet_subset B.edgeSet_subset
          (SimpleGraph.disjoint_edgeSet.mpr disjoint_sdiff_self_right)
      · exact Disjoint.mono A.edgeSet_subset B.edgeSet_subset
          (SimpleGraph.disjoint_edgeSet.mpr disjoint_sdiff_self_left)
      · exact hd₂.1 hA hB (by intro h; subst h; exact hne rfl)
    · have hsup : G₁.edgeSet ∪ (G \ G₁).edgeSet = G.edgeSet := by
        rw [← SimpleGraph.edgeSet_sup, sup_sdiff_cancel_right hle]
      ext e
      simp only [D₁', D₂', Set.mem_iUnion, Finset.mem_union, Finset.mem_map,
        Subgraph.ofLeEmbedding_apply, ← hsup, Set.mem_union, ← hd₁.2, ← hd₂.2]
      aesop
  · calc (D₁' ∪ D₂').card ≤ D₁'.card + D₂'.card := Finset.card_union_le _ _
      _ = D₁.card + D₂.card := by rw [Finset.card_map, Finset.card_map]

open scoped Classical in
lemma exists_decomposition_insert_sdiff [Fintype V] {G : SimpleGraph V} (H : G.Subgraph)
    (hH : IsCycleOrEdge H.coe)
    {D' : Finset (G \ H.spanningCoe).Subgraph}
    (hc' : ∀ K ∈ D', IsCycleOrEdge K.coe)
    (hd' : IsDecomposition (G \ H.spanningCoe) D') :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ D'.card + 1 := by
  have hsdiff : G \ H.spanningCoe ≤ G := sdiff_le
  let D₂ := D'.map (Subgraph.ofLeEmbedding hsdiff)
  refine ⟨insert H D₂, ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK₂
    · exact hH
    · rcases Finset.mem_map.mp hK₂ with ⟨K₀, hK₀, rfl⟩
      exact hc' K₀ hK₀
  · constructor
    · intro K₁ hK₁ K₂ hK₂ hne
      simp only [D₂, Finset.mem_coe, Finset.mem_insert, Finset.mem_map,
        Subgraph.ofLeEmbedding_apply] at hK₁ hK₂
      have hdisj : Disjoint H.edgeSet (G \ H.spanningCoe).edgeSet := by
        rw [← Subgraph.edgeSet_spanningCoe]
        exact SimpleGraph.disjoint_edgeSet.mpr disjoint_sdiff_self_right
      rcases hK₁ with rfl | ⟨A, hA, rfl⟩ <;>
      rcases hK₂ with rfl | ⟨B, hB, rfl⟩
      · exact (hne rfl).elim
      · exact Disjoint.mono_right B.edgeSet_subset hdisj
      · exact (Disjoint.mono_right A.edgeSet_subset hdisj).symm
      · exact hd'.1 hA hB (by intro h; subst h; exact hne rfl)
    · have hsup : H.edgeSet ∪ (G \ H.spanningCoe).edgeSet = G.edgeSet := by
        rw [← Subgraph.edgeSet_spanningCoe, ← SimpleGraph.edgeSet_sup,
          sup_sdiff_cancel_right H.spanningCoe_le]
      ext e
      simp only [D₂, Set.mem_iUnion, Finset.mem_insert, Finset.mem_map,
        Subgraph.ofLeEmbedding_apply, ← hsup, Set.mem_union, ← hd'.2]
      aesop
  · calc (insert H D₂).card ≤ D₂.card + 1 := Finset.card_insert_le _ _
      _ = D'.card + 1 := by rw [Finset.card_map]

open scoped Classical in
lemma IsAcyclic.card_edgeFinset_le [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have : G = ⊥ := Subsingleton.elim _ _
    subst this
    simp
  · obtain ⟨T, hGT, hmax⟩ :=
      (⊤ : SimpleGraph V).exists_maximal_isAcyclic_of_le_isAcyclic le_top hG
    have hmax' : Maximal IsAcyclic T := by
      refine ⟨hmax.1.2, fun H hH hTH ↦ hmax.2 ⟨le_top, hH⟩ hTH⟩
    have hT : T.IsTree := maximal_isAcyclic_iff_isTree.mp hmax'
    have hcard := hT.card_edgeFinset
    have hle : G.edgeFinset.card ≤ T.edgeFinset.card :=
      Finset.card_mono (edgeFinset_mono hGT)
    omega

open scoped Classical in
lemma exists_decomposition_edges [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ G.edgeFinset.card := by
  suffices ∀ n (G : SimpleGraph V), G.edgeFinset.card = n →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition G D ∧
        D.card ≤ n from this _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G hn
    by_cases hbot : G = ⊥
    · subst hbot
      obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_bot (V := V)
      exact ⟨D, hc, hd, by omega⟩
    · have hex : ∃ u v, G.Adj u v := by
        by_contra! h
        apply hbot
        ext u v
        simp [h u v]
      rcases hex with ⟨u, v, hadj⟩
      let H := G.subgraphOfAdj hadj
      have hH : IsCycleOrEdge H.coe := isCycleOrEdge_subgraphOfAdj hadj
      have hlt : (G \ H.spanningCoe).edgeFinset.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨edgeFinset_mono sdiff_le, ?_⟩
        intro heq
        have hmem : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
        rw [← heq, mem_edgeFinset, mem_edgeSet, sdiff_adj] at hmem
        exact hmem.2 (by simp [H, hadj.ne])
      obtain ⟨D', hc', hd', hcard'⟩ := ih _ hlt (G \ H.spanningCoe) (by convert rfl)
      obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_insert_sdiff H hH hc' hd'
      exact ⟨D, hc, hd, by omega⟩

open scoped Classical in
lemma exists_decomposition_isAcyclic [Fintype V] {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V := by
  obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_edges G
  exact ⟨D, hc, hd, hcard.trans (IsAcyclic.card_edgeFinset_le hG)⟩

open scoped Classical in
lemma IsAcyclic.exists_degree_eq_one_of_ne_bot [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ u : V, G.degree u = 1 := by
  have hex : ∃ u' v', G.Adj u' v' := by
    by_contra! h
    apply hne
    ext u v
    simp [h u v]
  rcases hex with ⟨u', v', hadj'⟩
  have : Nonempty V := ⟨u'⟩
  have ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hnil : ¬ p.Nil := by
    intro hnil
    have hlen0 : p.length = 0 := Walk.length_eq_zero_iff.mpr hnil
    have hp' : (Walk.cons hadj' Walk.nil).IsPath := Walk.IsPath.cons (by simp) (by simp [hadj'.ne])
    have hle := hmax u' v' (Walk.cons hadj' Walk.nil) hp'
    simp [hlen0] at hle
  refine ⟨u, ?_⟩
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨_, p.adj_snd hnil, fun w hadj ↦ ?_⟩
  apply hG.eq_snd_of_adj_start hp hadj
  have : ¬(p.cons hadj.symm).IsPath := fun hpath ↦ by
    have := hmax _ _ _ hpath
    simp at this
  grind [hp.cons]

/-- Restrict a subgraph `C : G.Subgraph` to `(G \ F).Subgraph` when `F ≤ G \ C.spanningCoe`. -/
@[simps]
def Subgraph.toSdiff {G F : SimpleGraph V} (C : G.Subgraph) (hF : F ≤ G \ C.spanningCoe) :
    (G \ F).Subgraph where
  verts := C.verts
  Adj := C.Adj
  adj_sub hab := ⟨C.adj_sub hab, fun hF_adj ↦ (hF hF_adj).2 hab⟩
  edge_vert := C.edge_vert
  symm := C.symm

@[simp]
lemma Subgraph.toSdiff_coe {G F : SimpleGraph V} (C : G.Subgraph) (hF : F ≤ G \ C.spanningCoe) :
    (Subgraph.toSdiff C hF).coe = C.coe := rfl

@[simp]
lemma Subgraph.toSdiff_spanningCoe {G F : SimpleGraph V} (C : G.Subgraph)
    (hF : F ≤ G \ C.spanningCoe) :
    (Subgraph.toSdiff C hF).spanningCoe = C.spanningCoe := rfl

open scoped Classical in
lemma exists_decomposition_of_eq [Fintype V] {G₁ G₂ : SimpleGraph V} (heq : G₁ = G₂)
    {D₁ : Finset G₁.Subgraph} (hc₁ : ∀ H ∈ D₁, IsCycleOrEdge H.coe) (hd₁ : IsDecomposition G₁ D₁) :
    ∃ D₂ : Finset G₂.Subgraph,
      (∀ H ∈ D₂, IsCycleOrEdge H.coe) ∧ IsDecomposition G₂ D₂ ∧ D₂.card = D₁.card := by
  subst heq
  exact ⟨D₁, hc₁, hd₁, rfl⟩

open scoped Classical in
lemma degree_sdiff_add_degree [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G) (v : V) :
    (G \ H).degree v + H.degree v = G.degree v := by
  simp only [← card_neighborFinset_eq_degree]
  have hsub : H.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    simp only [mem_neighborFinset] at hw ⊢
    exact hle hw
  have hsdiff : (G \ H).neighborFinset v = G.neighborFinset v \ H.neighborFinset v := by
    ext w
    simp [mem_neighborFinset]
  rw [hsdiff]
  exact Finset.card_sdiff_add_card_eq_card hsub

open scoped Classical in
lemma even_degree_spanningCoe_toSubgraph_of_isCycle [Fintype V] {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) (v : V) :
    Even (p.toSubgraph.spanningCoe.degree v) := by
  have hset : p.toSubgraph.spanningCoe.neighborSet v = p.toSubgraph.neighborSet v := rfl
  rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hset]
  by_cases hv : v ∈ p.support
  · rw [hp.ncard_neighborSet_toSubgraph_eq_two hv]
    decide
  · have hempty : p.toSubgraph.neighborSet v = ∅ := by
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hadj))
    rw [hempty, Set.ncard_empty]
    decide

open scoped Classical in
lemma exists_isAcyclic_le_and_decomposition_sdiff [Fintype V] (G : SimpleGraph V)
    {Q : SimpleGraph V} (hQG : Q ≤ G) (hQ : Q.IsAcyclic) :
    ∃ F ≤ G, F.IsAcyclic ∧
      (∀ v, Even (F.degree v) ↔ Even (G.degree v)) ∧
      ∃ D : Finset (G \ F).Subgraph,
        (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
        IsDecomposition (G \ F) D ∧
        D.card ≤ (G \ Q).edgeFinset.card := by
  suffices ∀ n (G Q : SimpleGraph V), Q ≤ G → Q.IsAcyclic → (G \ Q).edgeFinset.card = n →
      ∃ F ≤ G, F.IsAcyclic ∧
        (∀ v, Even (F.degree v) ↔ Even (G.degree v)) ∧
        ∃ D : Finset (G \ F).Subgraph,
          (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
          IsDecomposition (G \ F) D ∧
          D.card ≤ n from this _ G Q hQG hQ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G Q hQG hQ hn
    by_cases hacyc : G.IsAcyclic
    · refine ⟨G, le_rfl, hacyc, fun _ ↦ Iff.rfl, ?_⟩
      obtain ⟨D₀, hc₀, hd₀, hcard₀⟩ := exists_decomposition_bot (V := V)
      obtain ⟨D, hc, hd, hcard⟩ :=
        exists_decomposition_of_eq (sdiff_self (a := G)).symm hc₀ hd₀
      exact ⟨D, hc, hd, by omega⟩
    · simp only [IsAcyclic, not_forall, Classical.not_not] at hacyc
      rcases hacyc with ⟨u, p, hp⟩
      let C := p.toSubgraph
      have hC : IsCycleOrEdge C.coe := isCycleOrEdge_toSubgraph_of_isCycle hp
      have hex_edge : ∃ e ∈ p.edges, e ∉ Q.edgeSet := by
        by_contra! hsub
        exact hQ (p.transfer Q hsub) (hp.transfer hsub)
      rcases hex_edge with ⟨e, he_p, he_not_Q⟩
      have he_G : e ∈ G.edgeSet := p.edges_subset_edgeSet he_p
      have he_C : e ∈ C.spanningCoe.edgeSet := by
        rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph]
        exact he_p
      let G' := G \ C.spanningCoe
      let Q' := Q \ C.spanningCoe
      have hQ'G' : Q' ≤ G' := sdiff_le_sdiff_right hQG
      have hQ' : Q'.IsAcyclic := hQ.anti sdiff_le
      have hlt : (G' \ Q').edgeFinset.card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [G', Q', mem_edgeFinset] at hx ⊢
          revert hx
          induction x using Sym2.ind with
          | _ a b =>
            simp only [mem_edgeSet, sdiff_adj]
            tauto
        · intro heq
          have hmem : e ∈ (G \ Q).edgeFinset := by
            rw [mem_edgeFinset]
            revert he_G he_not_Q
            induction e using Sym2.ind with
            | _ a b =>
              simp only [mem_edgeSet, sdiff_adj]
              tauto
          rw [← heq, mem_edgeFinset] at hmem
          revert hmem he_C
          induction e using Sym2.ind with
          | _ a b =>
            simp only [G', Q', mem_edgeSet, sdiff_adj]
            tauto
      obtain ⟨F, hFG', hF, hpar', D', hc', hd', hcard'⟩ :=
        ih _ hlt G' Q' hQ'G' hQ' (by convert rfl)
      have hFG : F ≤ G := hFG'.trans sdiff_le
      have hpar : ∀ v, Even (F.degree v) ↔ Even (G.degree v) := by
        intro v
        rw [hpar' v]
        have hdeg : G'.degree v + C.spanningCoe.degree v = G.degree v := by
          convert degree_sdiff_add_degree C.spanningCoe_le v
        have hev : Even (C.spanningCoe.degree v) := by
          convert even_degree_spanningCoe_toSubgraph_of_isCycle hp v
        rw [← hdeg, Nat.even_add]
        exact ⟨fun h ↦ ⟨fun _ ↦ hev, fun _ ↦ by convert h⟩, fun h ↦ by convert h.mpr hev⟩
      let C_GF : (G \ F).Subgraph := Subgraph.toSdiff C hFG'
      have hC_GF : IsCycleOrEdge C_GF.coe := hC
      have hG'F : G' \ F = (G \ F) \ C_GF.spanningCoe := by
        ext a b
        simp only [G', C_GF, sdiff_adj, Subgraph.toSdiff_spanningCoe]
        tauto
      obtain ⟨D'', hc'', hd'', hcard''⟩ := exists_decomposition_of_eq hG'F hc' hd'
      obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_insert_sdiff C_GF hC_GF hc'' hd''
      exact ⟨F, hFG, hF, hpar, D, hc, hd, by omega⟩

open scoped Classical in
/-- **Master Reduction Lemma (Forest + Connector Union)**:
If `Q ≤ G` is acyclic and every vertex in `G` has even degree, then `G` decomposes into at most
`(G \ Q).edgeFinset.card` cycles (and edges). -/
lemma exists_decomposition_of_even_of_isAcyclic_le [Fintype V] {G Q : SimpleGraph V}
    (hQG : Q ≤ G) (hQ : Q.IsAcyclic) (heven : ∀ v, Even (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ (G \ Q).edgeFinset.card := by
  obtain ⟨F, hFG, hF, hpar, D', hc', hd', hcard'⟩ :=
    exists_isAcyclic_le_and_decomposition_sdiff G hQG hQ
  have hF_bot : F = ⊥ := by
    by_contra hne
    obtain ⟨u, hu⟩ := IsAcyclic.exists_degree_eq_one_of_ne_bot hF hne
    have hev : Even (F.degree u) := (hpar u).mpr (heven u)
    rw [hu] at hev
    exact Nat.not_even_one hev
  subst hF_bot
  obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_of_eq (sdiff_bot (a := G)) hc' hd'
  exact ⟨D, hc, hd, by omega⟩

open scoped Classical in
/-- **Even + Forest Decomposition**:
Every finite simple graph `G` has an acyclic subgraph `F ≤ G` such that every vertex of `G \ F`
has even degree. -/
lemma exists_isAcyclic_le_and_even_sdiff [Fintype V] (G : SimpleGraph V) :
    ∃ F ≤ G, F.IsAcyclic ∧ ∀ v, Even ((G \ F).degree v) := by
  obtain ⟨F, hFG, hF, hpar, _⟩ :=
    exists_isAcyclic_le_and_decomposition_sdiff G (bot_le : ⊥ ≤ G) isAcyclic_bot
  refine ⟨F, hFG, hF, fun v ↦ ?_⟩
  have hdeg := degree_sdiff_add_degree hFG v
  have hiff := hpar v
  rw [← hdeg, Nat.even_add] at hiff
  tauto

open scoped Classical in
lemma exists_decomposition_of_isAcyclic_le [Fintype V] {G Q : SimpleGraph V}
    (hQG : Q ≤ G) (hQ : Q.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V + (G \ Q).edgeFinset.card := by
  obtain ⟨F, hFG, hF, _, D₂, hc₂, hd₂, hcard₂⟩ :=
    exists_isAcyclic_le_and_decomposition_sdiff G hQG hQ
  obtain ⟨D₁, hc₁, hd₁, hcard₁⟩ := exists_decomposition_isAcyclic hF
  obtain ⟨D, hc, hd, hcard⟩ := exists_decomposition_le_sdiff hFG hc₁ hd₁ hc₂ hd₂
  exact ⟨D, hc, hd, by omega⟩

open scoped Classical in
lemma card_edgeFinset_sdiff_add_card_edgeFinset [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G) :
    (G \ H).edgeFinset.card + H.edgeFinset.card = G.edgeFinset.card := by
  have hsub : H.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hle
  rw [edgeFinset_sdiff]
  exact Finset.card_sdiff_add_card_eq_card hsub

open scoped Classical in
lemma card_edgeFinset_spanningCoe_toSubgraph_of_isTrail [Fintype V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) :
    p.toSubgraph.spanningCoe.edgeFinset.card = p.length := by
  have heq : p.toSubgraph.spanningCoe.edgeFinset = p.edges.toFinset := by
    ext e
    simp
  rw [heq, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

open scoped Classical in
lemma degree_spanningCoe_toSubgraph_of_isCycle [Fintype V] {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) (v : V) :
    p.toSubgraph.spanningCoe.degree v = if v ∈ p.support then 2 else 0 := by
  have hset : p.toSubgraph.spanningCoe.neighborSet v = p.toSubgraph.neighborSet v := rfl
  rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hset]
  split_ifs with hv
  · exact hp.ncard_neighborSet_toSubgraph_eq_two hv
  · have hempty : p.toSubgraph.neighborSet v = ∅ := by
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hadj))
    rw [hempty, Set.ncard_empty]

open scoped Classical in
/-- **Dirac's Maximal Path Cycle Lemma**:
If `p : G.Walk u v` is a path in `G` containing all neighbors of `u` and `2 ≤ G.degree u`,
then `G` contains a simple cycle `c : G.Walk u u` of length at least `G.degree u + 1`
whose support is contained in `p.support` and contains `u` and all neighbors of `u`. -/
lemma exists_isCycle_of_isPath_of_adj_mem_support [Fintype V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hsub : ∀ w, G.Adj u w → w ∈ p.support)
    (hdeg : 2 ≤ G.degree u) :
    ∃ c : G.Walk u u,
      c.IsCycle ∧
      G.degree u + 1 ≤ c.length ∧
      (∀ w, G.Adj u w → w ∈ c.support) ∧
      ∀ w ∈ c.support, w ∈ p.support := by
  have hne : (G.neighborFinset u).Nonempty := by
    rw [← Finset.card_pos, card_neighborFinset_eq_degree]
    omega
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
    Finset.exists_max_image (G.neighborFinset u) (fun w ↦ p.support.idxOf w) hne
  have hadj₀ : G.Adj u w₀ := (mem_neighborFinset G u w₀).mp hw₀_mem
  have hw₀ : w₀ ∈ p.support := hsub w₀ hadj₀
  let q := p.takeUntil w₀ hw₀
  have hq : q.IsPath := hp.takeUntil hw₀
  have hmem_q : ∀ w, G.Adj u w → w ∈ q.support := by
    intro w hadj
    have hw : w ∈ p.support := hsub w hadj
    have hidx : p.support.idxOf w ≤ p.support.idxOf w₀ :=
      hw₀_max w ((mem_neighborFinset G u w).mpr hadj)
    have hlt_len : p.support.idxOf w < p.support.length := List.idxOf_lt_length_of_mem hw
    change w ∈ (p.takeUntil w₀ hw₀).support
    rw [Walk.takeUntil_eq_take, Walk.support_copy, Walk.support_take, List.mem_take_iff_getElem]
    exact ⟨p.support.idxOf w, by omega, List.getElem_idxOf hlt_len⟩
  have hsub_finset : insert u (G.neighborFinset u) ⊆ q.support.toFinset := by
    intro w hw
    simp only [Finset.mem_insert, mem_neighborFinset, List.mem_toFinset] at hw ⊢
    rcases hw with rfl | hadj
    · exact q.start_mem_support
    · exact hmem_q w hadj
  have hcard_le : G.degree u + 1 ≤ q.length + 1 := by
    have hcard := Finset.card_le_card hsub_finset
    rw [Finset.card_insert_of_notMem (notMem_neighborFinset_self G u),
      card_neighborFinset_eq_degree, List.toFinset_card_of_nodup hq.support_nodup,
      Walk.length_support] at hcard
    omega
  let c : G.Walk u u := Walk.cons hadj₀ q.reverse
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨by simp [c, hq.reverse], ?_⟩
    simp only [c, Walk.length_cons, Walk.length_reverse]
    omega
  · simp only [c, Walk.length_cons, Walk.length_reverse]
    omega
  · intro w hadj
    simp only [c, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
    exact Or.inr (hmem_q w hadj)
  · intro w hw
    simp only [c, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with rfl | hw
    · exact p.start_mem_support
    · exact p.support_takeUntil_subset_support hw₀ hw

open scoped Classical in
lemma exists_isCycle_of_longest_isPath [Fintype V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath)
    (hmax : ∀ u' v' (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ p.length)
    (hdeg : 2 ≤ G.degree u) :
    ∃ c : G.Walk u u,
      c.IsCycle ∧
      G.degree u + 1 ≤ c.length ∧
      (∀ w, G.Adj u w → w ∈ c.support) ∧
      ∀ w ∈ c.support, w ∈ p.support := by
  refine exists_isCycle_of_isPath_of_adj_mem_support hp (fun w hadj ↦ ?_) hdeg
  have : ¬(p.cons hadj.symm).IsPath := fun hpath ↦ by
    have := hmax _ _ _ hpath
    simp at this
  grind [hp.cons]

open scoped Classical in
/-- **Core Peeling Lemma**:
If `S : Finset V` contains all non-isolated vertices of `G` and `d * S.card < G.edgeFinset.card`,
there exists a non-empty subgraph `H ≤ G` in which every non-isolated vertex has degree strictly
greater than `d`. -/
lemma exists_le_and_forall_degree_gt_of_mul_card_lt [Fintype V] {G : SimpleGraph V}
    {S : Finset V} {d : ℕ} (hS : ∀ v, 0 < G.degree v → v ∈ S)
    (hlt : d * S.card < G.edgeFinset.card) :
    ∃ H ≤ G, H ≠ ⊥ ∧ ∀ v, 0 < H.degree v → d < H.degree v := by
  suffices ∀ n (G : SimpleGraph V) (S : Finset V), S.card = n →
      (∀ v, 0 < G.degree v → v ∈ S) →
      d * n < G.edgeFinset.card →
      ∃ H ≤ G, H ≠ ⊥ ∧ ∀ v, 0 < H.degree v → d < H.degree v from
    this _ G S rfl hS hlt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G S hcard hS hlt
    by_cases hdeg : ∀ v, 0 < G.degree v → d < G.degree v
    · refine ⟨G, le_rfl, ?_, hdeg⟩
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < G.edgeFinset.card)
      rintro rfl
      simp at he
    · push Not at hdeg
      rcases hdeg with ⟨x, hx_pos, hx_le⟩
      have hx_mem : x ∈ S := hS x hx_pos
      have hcard' : (S.erase x).card + 1 = n := by
        rw [← hcard]
        exact Finset.card_erase_add_one hx_mem
      have hS' : ∀ v, 0 < (G.deleteIncidenceSet x).degree v → v ∈ S.erase x := by
        intro v hv
        rw [degree_pos_iff_exists_adj] at hv
        rcases hv with ⟨w, hw⟩
        rw [deleteIncidenceSet_adj] at hw
        rw [Finset.mem_erase]
        refine ⟨hw.2.1, hS v ?_⟩
        rw [degree_pos_iff_exists_adj]
        exact ⟨w, hw.1⟩
      have hedge' : (G.deleteIncidenceSet x).edgeFinset.card + G.degree x =
          G.edgeFinset.card := by
        have hsub : G.incidenceFinset x ⊆ G.edgeFinset := G.incidenceFinset_subset x
        have hsdiff : (G.deleteIncidenceSet x).edgeFinset =
            G.edgeFinset \ G.incidenceFinset x := by
          ext e
          simp [edgeSet_deleteIncidenceSet]
        rw [hsdiff, ← G.card_incidenceFinset_eq_degree x]
        exact Finset.card_sdiff_add_card_eq_card hsub
      have hlt' : d * (S.erase x).card < (G.deleteIncidenceSet x).edgeFinset.card := by
        have hmul : d * (S.erase x).card + d * 1 = d * n := by
          rw [← Nat.mul_add, hcard']
        omega
      obtain ⟨H, hHG', hHne, hHdeg⟩ :=
        ih (S.erase x).card (by omega) (G.deleteIncidenceSet x) (S.erase x) rfl
          (by convert hS') (by convert hlt')
      exact ⟨H, hHG'.trans (G.deleteIncidenceSet_le x), hHne, hHdeg⟩

open scoped Classical in
/-- **Erdős-Gallai Circumference Lemma**:
If `1 ≤ d`, `S : Finset V` contains all non-isolated vertices of `G`, and
`d * S.card < G.edgeFinset.card`, then `G` contains a simple cycle of length at least `d + 2`. -/
lemma exists_isCycle_length_ge_of_mul_card_lt [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {d : ℕ} (hd : 1 ≤ d) (hS : ∀ v, 0 < G.degree v → v ∈ S)
    (hlt : d * S.card < G.edgeFinset.card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ d + 2 ≤ c.length := by
  obtain ⟨H, hHG, hHne, hHdeg⟩ := exists_le_and_forall_degree_gt_of_mul_card_lt hS hlt
  have hex : ∃ u' v', H.Adj u' v' := by
    by_contra! h
    apply hHne
    ext u v
    simp [h u v]
  rcases hex with ⟨u', v', hadj'⟩
  have : Nonempty V := ⟨u'⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  have hnil : ¬ p.Nil := by
    intro hnil
    have hlen0 : p.length = 0 := Walk.length_eq_zero_iff.mpr hnil
    have hp' : (Walk.cons hadj' Walk.nil).IsPath := Walk.IsPath.cons (by simp) (by simp [hadj'.ne])
    have hle := hmax u' v' (Walk.cons hadj' Walk.nil) hp'
    simp [hlen0] at hle
  have hu_pos : 0 < H.degree u := by
    rw [degree_pos_iff_exists_adj]
    exact ⟨_, p.adj_snd hnil⟩
  have hu_gt : d < H.degree u := hHdeg u hu_pos
  obtain ⟨c, hc, hclen, _, _⟩ := exists_isCycle_of_longest_isPath hp hmax (by omega)
  exact ⟨u, c.mapLe hHG, hc.mapLe hHG, by simpa using by omega⟩

end Erdos184
