import FormalConjecturesUtil

/-!
# Removing a parity-correcting forest

Every finite simple graph has an acyclic subgraph whose deletion leaves all
vertex degrees even. In particular at most `n - 1` deleted edges suffice.
-/

open scoped Classical

namespace SimpleGraph

variable {V : Type*} [Fintype V]

lemma IsCycles.even_degree {G : SimpleGraph V} (hG : G.IsCycles) (v : V) :
    Even (G.degree v) := by
  classical
  by_cases h : (G.neighborSet v).Nonempty
  · have hd : G.degree v = 2 := by
      simpa [Set.ncard_eq_toFinset_card', degree, neighborFinset] using hG h
    simp [hd]
  · have hd : G.degree v = 0 := by
      simp only [Set.not_nonempty_iff_eq_empty] at h
      simp [degree, neighborFinset, h]
    simp [hd]

lemma degree_sup_of_disjoint {G H : SimpleGraph V} (h : Disjoint G H) (v : V) :
    (G ⊔ H).degree v = G.degree v + H.degree v := by
  classical
  simp only [degree, neighborFinset_sup]
  exact Finset.card_union_of_disjoint (disjoint_neighborFinset_of_disjoint _ _ _ h)

lemma IsAcyclic.card_edgeFinset_le {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
      let := h
      have hGbot : G = ⊥ := Subsingleton.elim _ _
      simp [hGbot]
  | inr h =>
      let := h
      obtain ⟨T, hGT, _, hT⟩ :=
        connected_top.exists_isTree_le_of_le_of_isAcyclic (G := ⊤) le_top hG
      have he : G.edgeFinset.card ≤ T.edgeFinset.card :=
        Finset.card_mono (edgeFinset_mono hGT)
      have ht := hT.card_edgeFinset
      omega

/-- A parity-correcting forest can be removed from any finite graph. -/
theorem exists_isAcyclic_even_sdiff (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
      (∀ v, Even ((G \ F).degree v)) ∧
      F.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  let S : Finset (SimpleGraph V) :=
    Finset.univ.filter (fun F => F ≤ G ∧ ∀ v, Even ((G \ F).degree v))
  have hS : S.Nonempty := by
    refine ⟨G, ?_⟩
    simp [S]
  obtain ⟨F, hF, hmin⟩ := S.exists_min_image (fun F => F.edgeFinset.card) hS
  have hF' : F ≤ G ∧ ∀ v, Even ((G \ F).degree v) := by simpa [S] using hF
  have hacyc : F.IsAcyclic := by
    intro v p hp
    let C : SimpleGraph V := p.toSubgraph.spanningCoe
    have hCF : C ≤ F := p.toSubgraph.spanningCoe_le
    have hCG : C ≤ G := hCF.trans hF'.1
    have hC : ∀ w, Even (C.degree w) :=
      hp.isCycles_spanningCoe_toSubgraph.even_degree
    have hdisj : Disjoint (G \ F) C := by
      apply disjoint_left.mpr
      intro x y hxy hcxy
      exact hxy.2 (hCF hcxy)
    have heq : G \ (F \ C) = (G \ F) ⊔ C := by
      ext x y
      simp only [sdiff_adj, sup_adj]
      constructor
      · intro h
        by_cases hf : F.Adj x y
        · exact Or.inr (Classical.byContradiction (fun hc => h.2 ⟨hf, hc⟩))
        · exact Or.inl ⟨h.1, hf⟩
      · rintro (h | h)
        · exact ⟨h.1, fun hc => h.2 hc.1⟩
        · exact ⟨hCG h, fun hc => hc.2 h⟩
    have hFCmem : F \ C ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨sdiff_le.trans hF'.1, ?_⟩
      intro w
      have hh := (hF'.2 w).add (hC w)
      have hd := degree_sup_of_disjoint hdisj w
      simp only [degree, neighborFinset, Set.toFinset_card,
        ← Nat.card_eq_fintype_card] at hh hd ⊢
      rw [heq, hd]
      exact hh
    have hCne : C.edgeFinset.Nonempty := by
      obtain ⟨e, he⟩ := p.edges.exists_mem_of_ne_nil (by simpa using hp.not_nil)
      refine ⟨e, ?_⟩
      simpa [C, Subgraph.edgeSet_spanningCoe] using he
    have hlt : (F \ C).edgeFinset.card < F.edgeFinset.card := by
      rw [edgeFinset_sdiff]
      exact Finset.card_lt_card (Finset.sdiff_ssubset (edgeFinset_mono hCF) hCne)
    apply (not_lt_of_ge (hmin _ hFCmem))
    simpa only [edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] using hlt
  exact ⟨F, hF'.1, hacyc, hF'.2, hacyc.card_edgeFinset_le⟩

end SimpleGraph
