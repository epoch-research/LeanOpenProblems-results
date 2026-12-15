import FormalConjecturesUtil

/-!
# Basic lemmas and bounds for Erdős Problem 1020

This file provides `bddAbove_f_set`, the lower bound constructions (`clique_le_f` and `star_le_f`),
and the `Finset` reduction (`f_le_of_finset_bound`) for Erdős Problem 1020.
-/

namespace Erdos1020

/-- Auxiliary definition of the maximum number of edges in an `r`-uniform hypergraph on `n` vertices
containing no matching of size `k` (definitionally equal to `Erdos1020.f`). -/
noncomputable def fAux (n r k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

theorem bddAbove_f_set (n r k : ℕ) :
    BddAbove {m : ℕ | ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} := by
  refine ⟨(Set.univ : Set (Set (Fin n))).ncard, ?_⟩
  rintro m ⟨H, -, -, -, rfl⟩
  exact Set.ncard_le_ncard (Set.subset_univ H.edgeSet)

theorem card_le_f_of_finset {n r k : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card ≤ fAux n r k := by
  classical
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := (↑) '' (𝓕 : Set (Finset (Fin n)))
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  apply le_csSup (bddAbove_f_set n r k)
  refine ⟨H, rfl, ?_, ?_, ?_⟩
  · rintro e ⟨A, hA, rfl⟩
    rw [Set.ncard_coe_finset]
    exact (Finset.mem_powersetCard.mp (h𝓕 hA)).2
  · rintro ⟨M, hM_sub, hM_card, hM_disj⟩
    apply hM
    let M' : Finset (Finset (Fin n)) := 𝓕.filter (fun A ↦ (A : Set (Fin n)) ∈ M)
    have hM'_img : (↑) '' (M' : Set (Finset (Fin n))) = M := by
      ext e
      simp only [M', Set.mem_image, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨A, ⟨-, hAM⟩, rfl⟩
        exact hAM
      · intro he
        rcases hM_sub he with ⟨A, hA𝓕, rfl⟩
        exact ⟨A, ⟨hA𝓕, he⟩, rfl⟩
    refine ⟨M', Finset.filter_subset _ _, ?_, ?_⟩
    · rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Finset.coe_injective,
        hM'_img, hM_card]
    · intro A hA B hB hAB
      simp only [Finset.mem_coe, Finset.mem_filter, M'] at hA hB
      have h_ne : (A : Set (Fin n)) ≠ (B : Set (Fin n)) := Finset.coe_injective.ne hAB
      have h_disj := hM_disj hA.2 hB.2 h_ne
      exact Finset.disjoint_coe.mp h_disj
  · dsimp [H]
    rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun v : Fin n ↦ v.val < m)).card = m := by
  have h_eq : Finset.univ.filter (fun v : Fin n ↦ v.val < m) =
      Finset.map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ Finset.univ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hv
      exact ⟨⟨v.val, hv⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [h_eq, Finset.card_map, Finset.card_fin]

lemma card_filter_val_ge {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun v : Fin n ↦ m ≤ v.val)).card = n - m := by
  have h_compl : Finset.univ.filter (fun v : Fin n ↦ m ≤ v.val) =
      (Finset.univ.filter (fun v : Fin n ↦ v.val < m))ᶜ := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
  rw [h_compl, Finset.card_compl, Fintype.card_fin, card_filter_val_lt hm]

theorem clique_le_f (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ fAux n r k := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < r * k - 1)
  have hS_card : S.card = r * k - 1 := card_filter_val_lt hrk
  let 𝓕 : Finset (Finset (Fin n)) := S.powersetCard r
  have h𝓕_card : 𝓕.card = (r * k - 1).choose r := by
    rw [Finset.card_powersetCard, hS_card]
  rw [← h𝓕_card]
  apply card_le_f_of_finset 𝓕 (Finset.powersetCard_mono (Finset.subset_univ S))
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  have h_union_sub : M.biUnion id ⊆ S := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨A, hAM, hvA⟩
    exact (Finset.mem_powersetCard.mp (hM_sub hAM)).1 hvA
  have h_union_le : (M.biUnion id).card ≤ r * k - 1 := by
    rw [← hS_card]
    exact Finset.card_le_card h_union_sub
  have h_union_eq : (M.biUnion id).card = k * r := by
    rw [Finset.card_biUnion hM_disj]
    have h_sum : ∑ A ∈ M, (id A).card = ∑ _ ∈ M, r := by
      refine Finset.sum_congr rfl fun A hAM ↦ ?_
      exact (Finset.mem_powersetCard.mp (hM_sub hAM)).2
    rw [h_sum, Finset.sum_const, smul_eq_mul, hM_card]
  have h_rk : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
  have h_comm : r * k = k * r := mul_comm r k
  omega

theorem star_le_f (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ fAux n r k := by
  have hk_n : k ≤ n := by
    have : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
    omega
  have hk_le : k - 1 ≤ n := by omega
  let T : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ k - 1 ≤ v.val)
  let U : Finset (Fin n) := Finset.univ.filter (fun v : Fin n ↦ v.val < k - 1)
  have hU_card : U.card = k - 1 := card_filter_val_lt hk_le
  have hT_card : T.card = n - k + 1 := by
    have hT_eq : T.card = n - (k - 1) := card_filter_val_ge hk_le
    omega
  let 𝓕 : Finset (Finset (Fin n)) := (Finset.univ.powersetCard r) \ (T.powersetCard r)
  have hT_sub : T.powersetCard r ⊆ Finset.univ.powersetCard r :=
    Finset.powersetCard_mono (Finset.subset_univ T)
  have h𝓕_card : 𝓕.card = n.choose r - (n - k + 1).choose r := by
    dsimp [𝓕]
    rw [Finset.card_sdiff_of_subset hT_sub, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_fin, hT_card]
  rw [← h𝓕_card]
  apply card_le_f_of_finset 𝓕 Finset.sdiff_subset
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  have h_disj_U : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun A ↦ A ∩ U) := by
    intro A hA B hB hAB
    exact (hM_disj hA hB hAB).mono Finset.inter_subset_left Finset.inter_subset_left
  have h_sub_U : M.biUnion (fun A ↦ A ∩ U) ⊆ U := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨A, -, hvAU⟩
    exact (Finset.mem_inter.mp hvAU).2
  have h_le_U : (M.biUnion (fun A ↦ A ∩ U)).card ≤ k - 1 := by
    rw [← hU_card]
    exact Finset.card_le_card h_sub_U
  have h_ge_k : k ≤ (M.biUnion (fun A ↦ A ∩ U)).card := by
    rw [Finset.card_biUnion h_disj_U]
    have h_sum : ∑ _ ∈ M, 1 ≤ ∑ A ∈ M, (A ∩ U).card := by
      refine Finset.sum_le_sum fun A hAM ↦ ?_
      have hA𝓕 := hM_sub hAM
      simp only [𝓕, Finset.mem_sdiff, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA𝓕
      have h_not_sub : ¬ A ⊆ T := fun hAT ↦ hA𝓕.2 ⟨hAT, hA𝓕.1⟩
      rcases Finset.not_subset.mp h_not_sub with ⟨v, hvA, hvT⟩
      have hvU : v ∈ U := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvT
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hvT
      exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvA, hvU⟩⟩
    simpa [hM_card] using h_sum
  omega

theorem f_le_of_finset_bound {n r k B : ℕ}
    (hB : ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ Finset.univ.powersetCard r →
      (¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) →
      𝓕.card ≤ B) :
    fAux n r k ≤ B := by
  classical
  unfold fAux
  apply csSup_le'
  rintro m ⟨H, -, h_unif, h_no_match, rfl⟩
  let 𝓕 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun A : Finset (Fin n) ↦ (A : Set (Fin n)) ∈ H.edgeSet)
  have h𝓕_img : (↑) '' (𝓕 : Set (Finset (Fin n))) = H.edgeSet := by
    ext e
    simp only [𝓕, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact hA
    · intro he
      exact ⟨e.toFinset, by simpa using he, Set.coe_toFinset e⟩
  have h𝓕_card : H.edgeSet.ncard = 𝓕.card := by
    rw [← h𝓕_img, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  rw [h𝓕_card]
  apply hB 𝓕
  · intro A hA
    simp only [𝓕, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ A, ?_⟩
    rw [← Set.ncard_coe_finset]
    exact h_unif A hA
  · rintro ⟨M', hM'_sub, hM'_card, hM'_disj⟩
    apply h_no_match
    let M : Set (Set (Fin n)) := (↑) '' (M' : Set (Finset (Fin n)))
    refine ⟨M, ?_, ?_, ?_⟩
    · rw [← h𝓕_img]
      exact Set.image_mono (Finset.coe_subset.mpr hM'_sub)
    · dsimp [M]
      rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset, hM'_card]
    · rintro e₁ ⟨A₁, hA₁, rfl⟩ e₂ ⟨A₂, hA₂, rfl⟩ hne
      have hA_ne : A₁ ≠ A₂ := fun h ↦ hne (h ▸ rfl)
      have h_disj := hM'_disj hA₁ hA₂ hA_ne
      exact Finset.disjoint_coe.mpr h_disj

end Erdos1020
