import Submission.EG.Even

/-! # Passing to arbitrary degrees

Take a maximal even-degree spanning subgraph. Its edge complement is a forest:
otherwise a cycle in the complement could be added to the subgraph. It thus
costs at most `n - 1` extra single-edge pieces.
-/

namespace EG184
open SimpleGraph
open scoped Classical

abbrev PieceOK {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem card_coe_edgeFinset (H : G.Subgraph) : H.coe.edgeFinset.card = H.edgeSet.ncard := by
  classical
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map (Subtype.val : H.verts → V) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = _ := congrArg Set.ncard H.image_coe_edgeSet_coe

theorem singleton_decomp (G : SimpleGraph V) : ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧ IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  classical
  have one : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ H : G.Subgraph, H.edgeSet = {e} := by
    intro e
    induction e using Sym2.ind with | h x y =>
      intro he
      exact ⟨G.subgraphOfAdj he, edgeSet_subgraphOfAdj he⟩
  choose H hH using fun e : G.edgeSet => one e.val e.property
  let D := Finset.univ.image H
  have memD (K : G.Subgraph) : K ∈ D ↔ ∃ e, H e = K := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    obtain ⟨e, rfl⟩ := (memD _).1 hK
    rw [card_coe_edgeFinset, hH, Set.ncard_singleton]
  · intro I hI J hJ hIJ
    obtain ⟨e, rfl⟩ := (memD _).1 hI
    obtain ⟨f, rfl⟩ := (memD _).1 hJ
    have hne : e.val ≠ f.val := fun hef ↦ hIJ (congrArg H (Subtype.ext hef))
    change Disjoint (H e).edgeSet (H f).edgeSet
    simpa [hH] using hne
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨K, _, he⟩
      exact K.edgeSet_subset he
    · intro he
      exact ⟨H ⟨e, he⟩, (memD _).2 ⟨_, rfl⟩, by simp [hH]⟩
  · have hinj : Function.Injective H := by
      intro e f h
      exact Subtype.ext (Set.singleton_injective (by rw [← hH e, ← hH f, h]))
    simp [D, Finset.card_image_of_injective _ hinj, edgeFinset_card]

theorem forest_card {G : SimpleGraph V} (h : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [show G = ⊥ from Subsingleton.elim ..]
  · obtain ⟨T, hGT, -, hT⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
        (H := G) (by exact le_top) h
    have := Finset.card_le_card (edgeFinset_mono hGT)
    have := hT.card_edgeFinset
    omega

/-- Remove at most `n-1` singleton edges to obtain an all-even spanning subgraph. -/
theorem even_core (G : SimpleGraph V) : ∃ H ≤ G, (∀ x, Even (H.degree x)) ∧
    (G \ H).IsAcyclic ∧ (G \ H).edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  let Good (H : SimpleGraph V) := H ≤ G ∧ ∀ x, Even (H.degree x)
  have hbot : Good ⊥ := ⟨bot_le, by simp⟩
  obtain ⟨H, -, hm⟩ := Finite.exists_le_maximal hbot
  have hH : H ≤ G ∧ ∀ x, Even (H.degree x) := hm.prop
  have hforest : (G \ H).IsAcyclic := by
    intro u p hp
    let C := p.toSubgraph.spanningCoe
    have hC : C ≤ G \ H := p.toSubgraph.spanningCoe_le
    have hd : Disjoint H C := Disjoint.mono_right hC disjoint_sdiff_self_right
    have c_even (x : V) : Even (C.degree x) := by
      change Even (p.toSubgraph.spanningCoe.degree x)
      rw [Subgraph.degree_spanningCoe]
      by_cases hx : x ∈ p.toSubgraph.verts
      · have h2 := hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)
        simp [Subgraph.degree, h2]
      · simp [Subgraph.degree_of_notMem_verts hx]
    have hsup : Good (H ⊔ C) := by
      refine ⟨sup_le hH.1 (hC.trans sdiff_le), fun x ↦ ?_⟩
      rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, neighborSet_sup,
        Set.ncard_union_eq (disjoint_neighborSet.mpr hd x)]
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
        (hH.2 x).add (c_even x)
    have hCH : C ≤ H := le_sup_right.trans (hm.le_of_ge hsup le_sup_left)
    have he : C.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
    exact (hC he).2 (hCH he)
  refine ⟨H, hH.1, hH.2, hforest, ?_⟩
  simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using forest_card hforest

private def promote {A G : SimpleGraph V} (h : A ≤ G) (K : A.Subgraph) : G.Subgraph where
  verts := K.verts
  Adj := K.Adj
  adj_sub e := h (K.adj_sub e)
  edge_vert := K.edge_vert
  symm := K.symm

private theorem lift_family {A G : SimpleGraph V} (hAG : A ≤ G) {D : Finset A.Subgraph}
    (hd : IsDecomposition A D) (hpieces : ∀ H ∈ D, PieceOK H.coe) :
    ∃ S : Finset G.Subgraph, (∀ H ∈ S, PieceOK H.coe) ∧
      (S : Set G.Subgraph).PairwiseDisjoint (fun H ↦ H.edgeSet) ∧
      (⋃ H ∈ S, H.edgeSet) = A.edgeSet ∧ S.card ≤ D.card := by
  classical
  let promote' := promote hAG
  refine ⟨D.image promote', ?_, ?_, ?_, Finset.card_image_le⟩
  · intro K hK
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
    exact hpieces J hJ
  · intro K hK J hJ hne
    obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨J', hJ', rfl⟩ := Finset.mem_image.mp hJ
    exact hd.1 hK' hJ' (fun heq ↦ hne (congrArg promote' heq))
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨K, hK, he⟩
      obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hK
      exact J.edgeSet_subset he
    · intro he
      rw [← hd.2] at he
      simp only [Set.mem_iUnion, exists_prop] at he
      obtain ⟨K, hK, he⟩ := he
      exact ⟨promote' K, Finset.mem_image_of_mem _ hK, he⟩

/-- A uniform degree-even case of the conjecture suffices; the constant increases by at most one. -/
theorem from_even_bound (G : SimpleGraph V) (C : ℕ)
    (heven : ∀ E : SimpleGraph V, (∀ x, Even (E.degree x)) → ∃ D : Finset E.Subgraph,
        (∀ H ∈ D, PieceOK H.coe) ∧ IsDecomposition E D ∧ D.card ≤ C * Fintype.card V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, PieceOK H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ (C + 1) * Fintype.card V := by
  classical
  obtain ⟨E, hEG, hE, -, hforest⟩ := even_core G
  obtain ⟨DE, goodE, decE, countE⟩ := heven E hE
  obtain ⟨DF, goodF, decF, countF⟩ := singleton_decomp (G \ E)
  obtain ⟨S, goodS, disS, coverS, countS⟩ := lift_family hEG decE goodE
  obtain ⟨T, goodT, disT, coverT, countT⟩ := lift_family (G := G) sdiff_le decF
    (fun J hJ ↦ Or.inr (goodF J hJ))
  refine ⟨S ∪ T, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro J hJ
    exact (Finset.mem_union.mp hJ).elim (goodS J) (goodT J)
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨disS, disT, ?_⟩
    intro I hI J hJ _
    have h1 : I.edgeSet ⊆ E.edgeSet := by
      rw [← coverS]
      exact Set.subset_biUnion_of_mem (s := (S : Set G.Subgraph)) hI
    have h2 : J.edgeSet ⊆ (G \ E).edgeSet := by
      rw [← coverT]
      exact Set.subset_biUnion_of_mem (s := (T : Set G.Subgraph)) hJ
    exact (disjoint_edgeSet.mpr disjoint_sdiff_self_right).mono h1 h2
  · have hu : (⋃ H ∈ S ∪ T, H.edgeSet) = (⋃ H ∈ S, H.edgeSet) ∪ (⋃ H ∈ T, H.edgeSet) := by
      ext e
      simp only [Set.mem_iUnion, exists_prop, Finset.mem_union, Set.mem_union]
      aesop
    rw [hu, coverS, coverT, edgeSet_sdiff, Set.union_sdiff_cancel (edgeSet_mono hEG)]
  · have hF : DF.card ≤ Fintype.card V - 1 := by
      rw [countF]
      simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard] using hforest
    calc
      _ ≤ S.card + T.card := Finset.card_union_le ..
      _ ≤ C * Fintype.card V + (Fintype.card V - 1) := Nat.add_le_add (countS.trans countE) (countT.trans hF)
      _ ≤ _ := by rw [Nat.add_mul, Nat.one_mul]; omega

universe u

/-- Linear bound for cycle and singleton-edge partitions in every finite simple graph. -/
theorem mixed_bound : ∃ c : ℕ, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W),
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, PieceOK H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ c * Fintype.card W := by
  classical
  obtain ⟨C, hC⟩ := even_bound.{u}
  refine ⟨C + 1, ?_⟩
  intro W _ G
  apply from_even_bound G C
  intro E he
  obtain ⟨D, hgood, hdec, hcard⟩ := hC E he
  refine ⟨D, fun H hH => Or.inl ?_, hdec, hcard⟩
  convert hgood H hH using 3

end EG184
