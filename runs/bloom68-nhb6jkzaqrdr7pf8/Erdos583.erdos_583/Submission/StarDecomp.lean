import Submission.Theorem1

/-!
# Tier 2: Independent-Set and Forest Reductions on `posEvenDegFinset`

This file proves:
1. `exists_decomp_of_independent_posEven`: Every graph `G` (connected or disconnected) in which
   `posEvenDegFinset G` is an independent set has a path decomposition of length `≤ Fintype.card V / 2`.
2. `exists_decomp_of_isForestSet_posEven`: Every graph `G` (connected or disconnected) in which
   `posEvenDegFinset G` satisfies `IsForestSet` (every nonempty subset has a vertex of internal
   degree `≤ 1`) has a path decomposition of length `≤ Fintype.card V / 2`.
3. `exists_cycle_edge_of_not_isForestSet`: If `¬ IsForestSet G A`, there exist `u, v ∈ A` with
   `G.Adj u v` and `(G.deleteEdges {s(u, v)}).Reachable u v`.
-/

open SimpleGraph

namespace Erdos583

universe u

variable {V : Type u}

/- ### Section 1: Degree Lemmas for Star Edge Deletion -/

lemma mem_image_star_iff [DecidableEq V] {u a b : V} {L : Finset V} :
    s(a, b) ∈ L.image (fun y ↦ s(u, y)) ↔ (a = u ∧ b ∈ L) ∨ (b = u ∧ a ∈ L) := by
  simp only [Finset.mem_image, Sym2.eq_iff]
  constructor
  · rintro ⟨y, hyL, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, hyL⟩
    · exact Or.inr ⟨rfl, hyL⟩
  · rintro (⟨rfl, hbL⟩ | ⟨rfl, haL⟩)
    · exact ⟨b, hbL, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨a, haL, Or.inr ⟨rfl, rfl⟩⟩

lemma neighborFinset_deleteEdges_star_leaf [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u y : V} {L : Finset V}
    (hyL : y ∈ L) (huy : G.Adj u y)
    [DecidableRel (G.deleteEdges (L.image (fun z ↦ s(u, z)))).Adj] :
    (G.deleteEdges (L.image (fun z ↦ s(u, z)))).neighborFinset y =
      (G.neighborFinset y).erase u := by
  have hy_ne_u : y ≠ u := (G.ne_of_adj huy).symm
  ext x
  simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_coe, mem_image_star_iff,
    Finset.mem_erase]
  constructor
  · rintro ⟨hadj, hnot⟩
    refine ⟨?_, hadj⟩
    rintro rfl
    exact hnot (Or.inr ⟨rfl, hyL⟩)
  · rintro ⟨hxu, hadj⟩
    refine ⟨hadj, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact hy_ne_u rfl
    · exact hxu rfl

lemma degree_deleteEdges_star_leaf [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u y : V} {L : Finset V}
    (hyL : y ∈ L) (huy : G.Adj u y)
    [DecidableRel (G.deleteEdges (L.image (fun z ↦ s(u, z)))).Adj] :
    (G.deleteEdges (L.image (fun z ↦ s(u, z)))).degree y = G.degree y - 1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdges_star_leaf hyL huy]
  exact Finset.card_erase_of_mem ((mem_neighborFinset G y u).mpr huy.symm)

lemma neighborFinset_deleteEdges_star_other [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} {L : Finset V}
    (hwu : w ≠ u) (hwL : w ∉ L)
    [DecidableRel (G.deleteEdges (L.image (fun z ↦ s(u, z)))).Adj] :
    (G.deleteEdges (L.image (fun z ↦ s(u, z)))).neighborFinset w = G.neighborFinset w := by
  ext x
  simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_coe, mem_image_star_iff]
  constructor
  · exact And.left
  · intro hadj
    refine ⟨hadj, ?_⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, hw⟩)
    · exact hwu rfl
    · exact hwL hw

lemma degree_deleteEdges_star_other [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} {L : Finset V}
    (hwu : w ≠ u) (hwL : w ∉ L)
    [DecidableRel (G.deleteEdges (L.image (fun z ↦ s(u, z)))).Adj] :
    (G.deleteEdges (L.image (fun z ↦ s(u, z)))).degree w = G.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    neighborFinset_deleteEdges_star_other hwu hwL]

lemma card_edgeFinset_deleteEdges_star_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u y0 : V} {L : Finset V}
    (hy0L : y0 ∈ L) (huy0 : G.Adj u y0)
    [DecidableRel (G.deleteEdges (L.image (fun z ↦ s(u, z)))).Adj] :
    (G.deleteEdges (L.image (fun z ↦ s(u, z)))).edgeFinset.card < G.edgeFinset.card := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro e he
    rw [mem_edgeFinset] at he ⊢
    exact (edgeSet_mono (deleteEdges_le _)) he
  · intro hsub
    have hmem : s(u, y0) ∈ G.edgeFinset := by simpa [mem_edgeFinset] using huy0
    have hmem' := hsub hmem
    rw [mem_edgeFinset, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe] at hmem'
    exact hmem'.2 (Finset.mem_image_of_mem _ hy0L)

/- ### Section 2: Tier 2A — Independent `posEvenDegFinset` -/

/-- Every graph `G` (connected or disconnected) whose `posEvenDegFinset G` is an independent set
can be decomposed into at most `Fintype.card V / 2` paths. -/
theorem exists_decomp_of_independent_posEven [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hindep : ∀ x ∈ posEvenDegFinset G, ∀ y ∈ posEvenDegFinset G, ¬ G.Adj x y) :
    ∃ D : List (List V), IsPathListDecomp G D ∧ D.length ≤ Fintype.card V / 2 := by
  have hmain : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m →
      (∀ x ∈ posEvenDegFinset H, ∀ y ∈ posEvenDegFinset H, ¬ H.Adj x y) →
      ∃ D : List (List V), IsPathListDecomp H D ∧ D.length ≤ Fintype.card V / 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H _ hm hindepH
      by_cases hne : (posEvenDegFinset H).Nonempty
      · obtain ⟨y0, hy0⟩ := hne
        have hy0_prop : 0 < H.degree y0 ∧ Even (H.degree y0) := by
          simpa [posEvenDegFinset] using hy0
        have hnb_nonempty : (H.neighborFinset y0).Nonempty := by
          rw [← Finset.card_pos, card_neighborFinset_eq_degree]
          exact hy0_prop.1
        obtain ⟨u, hu_nb⟩ := hnb_nonempty
        have huy0 : H.Adj u y0 := ((mem_neighborFinset H y0 u).mp hu_nb).symm
        let L : Finset V := (posEvenDegFinset H).filter (fun y ↦ H.Adj u y)
        have hy0L : y0 ∈ L := Finset.mem_filter.mpr ⟨hy0, huy0⟩
        have hL_adj : ∀ y ∈ L, H.Adj u y := fun y hy ↦ (Finset.mem_filter.mp hy).2
        have hL_posEven : ∀ y ∈ L, y ∈ posEvenDegFinset H := fun y hy ↦ (Finset.mem_filter.mp hy).1
        let H0 := H.deleteEdges (L.image (fun y ↦ s(u, y)))
        have hdeg_leaf : ∀ y ∈ L, Odd (H0.degree y) := by
          intro y hyL
          have hy_prop : 0 < H.degree y ∧ Even (H.degree y) := by
            simpa [posEvenDegFinset] using hL_posEven y hyL
          have hdeg : H0.degree y = H.degree y - 1 :=
            degree_deleteEdges_star_leaf hyL (hL_adj y hyL)
          rw [hdeg]
          rcases hy_prop.2 with ⟨k, hk⟩
          have hpos := hy_prop.1
          exact ⟨k - 1, by omega⟩
        have hposEven_H0 : posEvenDegFinset H0 ⊆ insert u (posEvenDegFinset H \ L) := by
          intro z hz
          rw [Finset.mem_insert, Finset.mem_sdiff]
          by_cases hzu : z = u
          · exact Or.inl hzu
          · right
            have hz_not_L : z ∉ L := by
              intro hzL
              have hodd := hdeg_leaf z hzL
              simp only [posEvenDegFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              exact Nat.not_even_iff_odd.mpr hodd hz.2
            have hdeg_z : H0.degree z = H.degree z :=
              degree_deleteEdges_star_other hzu hz_not_L
            simp only [posEvenDegFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            rw [← hdeg_z]
            exact ⟨hz, hz_not_L⟩
        have hindep_H0 : ∀ x ∈ posEvenDegFinset H0, ∀ y ∈ posEvenDegFinset H0, ¬ H0.Adj x y := by
          intro x hx y hy hadj0
          have hadj : H.Adj x y := (deleteEdges_adj.mp hadj0).1
          rcases Finset.mem_insert.mp (hposEven_H0 hx) with rfl | hx_sdiff
          · rcases Finset.mem_insert.mp (hposEven_H0 hy) with rfl | hy_sdiff
            · exact H.ne_of_adj hadj rfl
            · rw [Finset.mem_sdiff] at hy_sdiff
              exact hy_sdiff.2 (Finset.mem_filter.mpr ⟨hy_sdiff.1, hadj⟩)
          · rcases Finset.mem_insert.mp (hposEven_H0 hy) with rfl | hy_sdiff
            · rw [Finset.mem_sdiff] at hx_sdiff
              exact hx_sdiff.2 (Finset.mem_filter.mpr ⟨hx_sdiff.1, hadj.symm⟩)
            · rw [Finset.mem_sdiff] at hx_sdiff hy_sdiff
              exact hindepH x hx_sdiff.1 y hy_sdiff.1 hadj
        have hlt : H0.edgeFinset.card < m := by
          rw [← hm]
          exact card_edgeFinset_deleteEdges_star_lt hy0L huy0
        obtain ⟨D0, hD0, hlen0⟩ := ih H0.edgeFinset.card hlt H0 rfl hindep_H0
        have hu_nb_end : ∀ w, H.Adj u w → 1 ≤ decompEndCount D0 w := by
          intro w hadj_uw
          by_cases hwL : w ∈ L
          · exact pos_decompEndCount_of_odd_degree hD0 (hdeg_leaf w hwL)
          · have hwu : w ≠ u := (H.ne_of_adj hadj_uw).symm
            have hw_not_posEven : w ∉ posEvenDegFinset H := by
              intro hw_ev
              exact hwL (Finset.mem_filter.mpr ⟨hw_ev, hadj_uw⟩)
            have hw_odd : Odd (H.degree w) :=
              odd_of_adj_of_not_mem_posEven hadj_uw hw_not_posEven
            have hdeg_w : H0.degree w = H.degree w :=
              degree_deleteEdges_star_other hwu hwL
            rw [← hdeg_w] at hw_odd
            exact pos_decompEndCount_of_odd_degree hD0 hw_odd
        have hL_indep : ∀ y ∈ L, ∀ w, H.Adj y w → w ≠ u → w ∉ L ∧ 1 ≤ decompEndCount D0 w := by
          intro y hyL w hadj_yw hwu
          have hw_not_posEven : w ∉ posEvenDegFinset H :=
            fun hw_ev ↦ hindepH y (hL_posEven y hyL) w hw_ev hadj_yw
          have hw_not_L : w ∉ L := fun hwL ↦ hw_not_posEven (hL_posEven w hwL)
          have hw_odd : Odd (H.degree w) :=
            odd_of_adj_of_not_mem_posEven hadj_yw hw_not_posEven
          have hdeg_w : H0.degree w = H.degree w :=
            degree_deleteEdges_star_other hwu hw_not_L
          rw [← hdeg_w] at hw_odd
          exact ⟨hw_not_L, pos_decompEndCount_of_odd_degree hD0 hw_odd⟩
        obtain ⟨D2, hD2, hlen2⟩ :=
          absorb_independent_star hD0 hL_adj hu_nb_end hL_indep
        exact ⟨D2, hD2, hlen2.symm ▸ hlen0⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hev : (posEvenDegFinset H).card ≤ 1 := by simp [hne]
        exact exists_decomp_le_half_of_card_posEven_le_one H hev
  exact hmain G.edgeFinset.card G rfl hindep

/- ### Section 3: Tier 2B — Forest `posEvenDegFinset` (`IsForestSet`) -/

/-- A vertex subset `A` is a forest set in `G` if every nonempty subset `S ⊆ A` has a vertex with
at most 1 neighbor in `S`. -/
def IsForestSet [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Prop :=
  ∀ S ⊆ A, S.Nonempty → ∃ y ∈ S, (S.filter (fun z ↦ G.Adj y z)).card ≤ 1

/-- Every graph `G` (connected or disconnected) whose `posEvenDegFinset G` satisfies `IsForestSet`
can be decomposed into at most `Fintype.card V / 2` paths. -/
theorem exists_decomp_of_isForestSet_posEven [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hforest : IsForestSet G (posEvenDegFinset G)) :
    ∃ D : List (List V), IsPathListDecomp G D ∧ D.length ≤ Fintype.card V / 2 := by
  have hmain : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m →
      IsForestSet H (posEvenDegFinset H) →
      ∃ D : List (List V), IsPathListDecomp H D ∧ D.length ≤ Fintype.card V / 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H _ hm hforestH
      let S := (posEvenDegFinset H).filter
        (fun y ↦ ((posEvenDegFinset H).filter (fun z ↦ H.Adj y z)).Nonempty)
      by_cases hS : S.Nonempty
      · have hS_sub : S ⊆ posEvenDegFinset H := Finset.filter_subset _ _
        obtain ⟨y0, hy0S, hcard_le⟩ := hforestH S hS_sub hS
        have hy0_ev : y0 ∈ posEvenDegFinset H := hS_sub hy0S
        have hy0_nonempty : ((posEvenDegFinset H).filter (fun z ↦ H.Adj y0 z)).Nonempty :=
          (Finset.mem_filter.mp hy0S).2
        have hfilter_eq :
            (posEvenDegFinset H).filter (fun z ↦ H.Adj y0 z) =
              S.filter (fun z ↦ H.Adj y0 z) := by
          ext z
          simp only [S, Finset.mem_filter]
          constructor
          · rintro ⟨hz_ev, hadj⟩
            refine ⟨⟨hz_ev, ⟨y0, Finset.mem_filter.mpr ⟨hy0_ev, hadj.symm⟩⟩⟩, hadj⟩
          · rintro ⟨⟨hz_ev, _⟩, hadj⟩
            exact ⟨hz_ev, hadj⟩
        rw [← hfilter_eq] at hcard_le
        obtain ⟨u, hu_mem⟩ := hy0_nonempty
        have hu_ev : u ∈ posEvenDegFinset H := (Finset.mem_filter.mp hu_mem).1
        have hy0u : H.Adj y0 u := (Finset.mem_filter.mp hu_mem).2
        have hunique : ∀ z ∈ posEvenDegFinset H, H.Adj y0 z → z = u := by
          intro z hz_ev hadj_y0z
          exact Finset.card_le_one.mp hcard_le z
            (Finset.mem_filter.mpr ⟨hz_ev, hadj_y0z⟩) u hu_mem
        let H' := H.deleteEdges {s(y0, u)}
        have hy0_prop : 0 < H.degree y0 ∧ Even (H.degree y0) := by
          simpa [posEvenDegFinset] using hy0_ev
        have hu_prop : 0 < H.degree u ∧ Even (H.degree u) := by
          simpa [posEvenDegFinset] using hu_ev
        have hy0_odd' : Odd (H'.degree y0) := by
          have hdeg : H'.degree y0 = H.degree y0 - 1 := degree_deleteEdges_singleton_left hy0u
          rw [hdeg]
          rcases hy0_prop.2 with ⟨k, hk⟩
          have hpos := hy0_prop.1
          exact ⟨k - 1, by omega⟩
        have hu_odd' : Odd (H'.degree u) := by
          have hdeg : H'.degree u = H.degree u - 1 := degree_deleteEdges_singleton_right hy0u
          rw [hdeg]
          rcases hu_prop.2 with ⟨k, hk⟩
          have hpos := hu_prop.1
          exact ⟨k - 1, by omega⟩
        have hposEven_sub : posEvenDegFinset H' ⊆ (posEvenDegFinset H \ {y0, u}) := by
          intro z hz
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          simp only [posEvenDegFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          by_cases hzy0 : z = y0
          · subst hzy0
            exact absurd hz.2 (Nat.not_even_iff_odd.mpr hy0_odd')
          · by_cases hzu : z = u
            · subst hzu
              exact absurd hz.2 (Nat.not_even_iff_odd.mpr hu_odd')
            · have hdeg_z : H'.degree z = H.degree z :=
                degree_deleteEdges_singleton_other hzy0 hzu
              rw [hdeg_z] at hz
              exact ⟨hz, by tauto⟩
        have hforest' : IsForestSet H' (posEvenDegFinset H') := by
          intro T hT_sub hT_ne
          have hT_H : T ⊆ posEvenDegFinset H :=
            hT_sub.trans (hposEven_sub.trans (Finset.sdiff_subset))
          obtain ⟨y, hyT, hle⟩ := hforestH T hT_H hT_ne
          refine ⟨y, hyT, ?_⟩
          have hfilter_T : T.filter (fun z ↦ H'.Adj y z) = T.filter (fun z ↦ H.Adj y z) := by
            ext z
            simp only [Finset.mem_filter, H', deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ⟨hzT, hadj, _⟩
              exact ⟨hzT, hadj⟩
            · rintro ⟨hzT, hadj⟩
              have hy_not : y ∉ ({y0, u} : Finset V) :=
                (Finset.mem_sdiff.mp (hposEven_sub (hT_sub hyT))).2
              refine ⟨hzT, hadj, ?_⟩
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hy_not (by simp)
              · exact hy_not (by simp)
          rwa [hfilter_T]
        obtain ⟨hcard_H', hm_pos⟩ := card_edgeFinset_deleteEdges_singleton hy0u
        have hlt : H'.edgeFinset.card < m := by
          change (H.deleteEdges {s(y0, u)}).edgeFinset.card < m
          omega
        obtain ⟨D', hD', hlen'⟩ := ih H'.edgeFinset.card hlt H' rfl hforest'
        have hy0_nb_odd : ∀ w, H'.Adj y0 w → Odd (H'.degree w) := by
          intro w hadj_y0w
          have hadj_H : H.Adj y0 w := (deleteEdges_adj.mp hadj_y0w).1
          have hw_ne_y0 : w ≠ y0 := (H.ne_of_adj hadj_H).symm
          have hw_ne_u : w ≠ u := by
            rintro rfl
            exact (deleteEdges_adj.mp hadj_y0w).2 (Set.mem_singleton _)
          have hw_not_ev : w ∉ posEvenDegFinset H :=
            fun hw_ev ↦ hw_ne_u (hunique w hw_ev hadj_H)
          have hw_odd : Odd (H.degree w) :=
            odd_of_adj_of_not_mem_posEven hadj_H hw_not_ev
          have hdeg_w : H'.degree w = H.degree w :=
            degree_deleteEdges_singleton_other hw_ne_y0 hw_ne_u
          rwa [hdeg_w]
        obtain ⟨D, hD, hlen_eq⟩ := absorb_edge_of_odd_neighbors hD' hy0u hu_odd' hy0_nb_odd
        exact ⟨D, hD, hlen_eq.symm ▸ hlen'⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hindep : ∀ x ∈ posEvenDegFinset H, ∀ y ∈ posEvenDegFinset H, ¬ H.Adj x y := by
          intro x hx y hy hadj
          have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hx, ⟨y, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩⟩
          rw [hS] at hxS
          exact Finset.notMem_empty x hxS
        exact exists_decomp_of_independent_posEven H hindep
  exact hmain G.edgeFinset.card G rfl hforest

/- ### Section 4: Cycle Edge Existence when `¬ IsForestSet G A` -/

lemma reachable_deleteEdges_of_chain [DecidableEq V]
    {G : SimpleGraph V} {x y a : V} {r : List V} {w : V}
    (hchain : (a :: r).IsChain (fun b c ↦ G.Adj b c))
    (hx_not : x ∉ a :: r) (hw : w ∈ a :: r) :
    (G.deleteEdges {s(x, y)}).Reachable a w := by
  induction r generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hw
    subst hw
    exact Reachable.refl w
  | cons b r' ih =>
    rcases List.mem_cons.mp hw with rfl | hwb
    · exact Reachable.refl w
    · have hab : G.Adj a b := List.IsChain.rel hchain
      have hxa : x ≠ a := fun h ↦ hx_not (by simp [h])
      have hxb : x ≠ b := fun h ↦ hx_not (by simp [h])
      have hab' : (G.deleteEdges {s(x, y)}).Adj a b := by
        rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨hab, ?_⟩
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
        · exact hxa rfl
        · exact hxb rfl
      have hreach_bw : (G.deleteEdges {s(x, y)}).Reachable b w :=
        ih (List.IsChain.tail hchain) (fun h ↦ hx_not (List.mem_cons_of_mem a h)) hwb
      exact hab'.reachable.trans hreach_bw

lemma exists_cycle_edge_from_chain [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hdeg : ∀ y ∈ S, 2 ≤ (S.filter (fun z ↦ G.Adj y z)).card) :
    ∀ (rem : ℕ) (u : V) (r : List V),
      (u :: r).Nodup →
      (u :: r).IsChain (fun a b ↦ G.Adj a b) →
      (∀ x ∈ u :: r, x ∈ S) →
      S.card - (u :: r).length ≤ rem →
      ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ (G.deleteEdges {s(a, b)}).Reachable a b := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | h rem ih =>
    intro u r hnodup hchain hmem hrem
    have huS : u ∈ S := hmem u List.mem_cons_self
    have hcard_nb : 2 ≤ (S.filter (fun z ↦ G.Adj u z)).card := hdeg u huS
    by_cases hsub : S.filter (fun z ↦ G.Adj u z) ⊆ (u :: r).toFinset
    · have hsub_r : S.filter (fun z ↦ G.Adj u z) ⊆ r.toFinset := by
        intro z hz
        have hz_mem := hsub hz
        rw [List.toFinset_cons, Finset.mem_insert] at hz_mem
        rcases hz_mem with rfl | hzr
        · exfalso
          exact G.ne_of_adj (Finset.mem_filter.mp hz).2 rfl
        · exact hzr
      rcases r with _ | ⟨v, r'⟩
      · exfalso
        have h0 : (S.filter (fun z ↦ G.Adj u z)).card ≤ ([] : List V).toFinset.card :=
          Finset.card_le_card hsub_r
        simp only [List.toFinset_nil, Finset.card_empty] at h0
        omega
      · have huv : G.Adj u v := List.IsChain.rel hchain
        have hvS : v ∈ S := hmem v (by simp)
        have hcard_erase : 1 ≤ ((S.filter (fun z ↦ G.Adj u z)).erase v).card := by
          have hsub1 : (S.filter (fun z ↦ G.Adj u z)).card - 1 ≤
              ((S.filter (fun z ↦ G.Adj u z)).erase v).card :=
            Finset.pred_card_le_card_erase
          omega
        obtain ⟨w, hw_erase⟩ := Finset.card_pos.mp (by omega : 0 < ((S.filter (fun z ↦ G.Adj u z)).erase v).card)
        have hw_ne_v : w ≠ v := (Finset.mem_erase.mp hw_erase).1
        have hw_filt : w ∈ S.filter (fun z ↦ G.Adj u z) := (Finset.mem_erase.mp hw_erase).2
        have huw : G.Adj u w := (Finset.mem_filter.mp hw_filt).2
        have hw_mem_vr : w ∈ v :: r' := List.mem_toFinset.mp (hsub_r hw_filt)
        have hu_not_vr : u ∉ v :: r' := (List.nodup_cons.mp hnodup).1
        have hreach_vw : (G.deleteEdges {s(u, v)}).Reachable v w :=
          reachable_deleteEdges_of_chain (List.IsChain.tail hchain) hu_not_vr hw_mem_vr
        have huw_del : (G.deleteEdges {s(u, v)}).Adj u w := by
          rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          refine ⟨huw, ?_⟩
          rintro (⟨_, rfl⟩ | ⟨rfl, _⟩)
          · exact hw_ne_v rfl
          · exact (G.ne_of_adj huv) rfl
        exact ⟨u, huS, v, hvS, huv, huw_del.reachable.trans hreach_vw.symm⟩
    · rw [Finset.not_subset] at hsub
      obtain ⟨w, hw_filt, hw_not_fin⟩ := hsub
      have hwS : w ∈ S := (Finset.mem_filter.mp hw_filt).1
      have huw : G.Adj u w := (Finset.mem_filter.mp hw_filt).2
      have hw_not : w ∉ u :: r := fun h ↦ hw_not_fin (List.mem_toFinset.mpr h)
      have hnodup' : (w :: u :: r).Nodup := List.nodup_cons.mpr ⟨hw_not, hnodup⟩
      have hchain' : (w :: u :: r).IsChain (fun a b ↦ G.Adj a b) :=
        List.IsChain.cons_cons huw.symm hchain
      have hmem' : ∀ x ∈ w :: u :: r, x ∈ S := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact hwS
        · exact hmem x hxr
      have htoFinset_sub : (w :: u :: r).toFinset ⊆ S := by
        intro x hx
        exact hmem' x (List.mem_toFinset.mp hx)
      have hlen_le : (w :: u :: r).length ≤ S.card := by
        rw [← List.toFinset_card_of_nodup hnodup']
        exact Finset.card_le_card htoFinset_sub
      simp only [List.length_cons] at hlen_le hrem ⊢
      exact ih (S.card - (r.length + 2)) (by omega) w (u :: r) hnodup' hchain' hmem' le_rfl

/-- If `A` is not a forest set in `G`, then there exists an edge `s(u, v)` with `u, v ∈ A`
such that `u` and `v` remain reachable in `G.deleteEdges {s(u, v)}`. -/
theorem exists_cycle_edge_of_not_isForestSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}
    (hnot : ¬ IsForestSet G A) :
    ∃ u ∈ A, ∃ v ∈ A, G.Adj u v ∧ (G.deleteEdges {s(u, v)}).Reachable u v := by
  unfold IsForestSet at hnot
  push Not at hnot
  obtain ⟨S, hSA, hS_ne, hdeg_lt⟩ := hnot
  have hdeg : ∀ y ∈ S, 2 ≤ (S.filter (fun z ↦ G.Adj y z)).card := by
    intro y hyS
    have h := hdeg_lt y hyS
    omega
  obtain ⟨u0, hu0S⟩ := hS_ne
  obtain ⟨a, haS, b, hbS, hab, hreach⟩ :=
    exists_cycle_edge_from_chain hdeg S.card u0 [] (List.nodup_singleton u0)
      (List.IsChain.singleton u0) (by simp [hu0S]) (by omega)
  exact ⟨a, hSA haS, b, hSA hbS, hab, hreach⟩

/-- Deleting an edge `s(u, v)` whose endpoints remain reachable in `G.deleteEdges {s(u, v)}`
preserves connectivity of `G`. -/
theorem connected_deleteEdges_of_reachable [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    (hG : G.Connected) (hreach : (G.deleteEdges {s(u, v)}).Reachable u v) :
    (G.deleteEdges {s(u, v)}).Connected := by
  have : Nonempty V := hG.nonempty
  refine Connected.mk (fun x y ↦ ?_)
  obtain ⟨p⟩ := hG x y
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj _ ih =>
    have hab_reach : (G.deleteEdges {s(u, v)}).Reachable a b := by
      by_cases he : s(a, b) = s(u, v)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach
        · exact hreach.symm
      · exact (deleteEdges_adj.mpr ⟨hadj, Set.notMem_singleton_iff.mpr he⟩).reachable
    exact hab_reach.trans ih

end Erdos583
