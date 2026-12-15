import Submission.FranklBound

/-!
# Case B and Base Reductions (`s = 1`, `r = 2`, and `B_core` / `C_core` Bounds)

This module proves:
1. `no_matching_B_core`: `B_core r s j 𝓕` has no `(s + 1)`-matching.
2. `exists_lt_mul_card_filter_of_mem_B_core`: Every `B ∈ B_core r s j 𝓕` satisfies
   `∃ ℓ ≤ r * s + j, ℓ < (s + 1) * (B.filter (< ℓ)).card`.
3. Base case `s = 1` (`k = 2`): For `n ≤ 2 * r`, `𝓕.card ≤ (2 * r - 1).choose r = aVal r 1`
   via the complement injection on `Fin (2 * r)`.
-/

namespace Erdos1020

/- ## 1. `no_matching_B_core` and Prefix Density of `B_core` -/

/-- `B_core r s j 𝓕` cannot contain `s + 1` pairwise disjoint sets. -/
theorem no_matching_B_core {n r s j : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ¬ ∃ M ⊆ B_core r s j 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  have _ := hr
  have _ := hs
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  let e : M ≃ Fin (s + 1) := M.equivFinOfCardEq hM_card
  let B : Fin (s + 1) → Finset (Fin n) := fun i ↦ (e.symm i).val
  have hB_mem : ∀ i : Fin (s + 1), B i ∈ B_core r s j 𝓕 :=
    fun i ↦ hM_sub (e.symm i).prop
  have hB_sub_j : ∀ i : Fin (s + 1), B i ⊆ initFinset n (r * s + j) := by
    intro i
    have h := hB_mem i
    simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at h
    exact h.1.1.trans (initFinset_mono (by omega))
  have hB_card : ∀ i : Fin (s + 1), (B i).card = j := by
    intro i
    have h := hB_mem i
    simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at h
    exact h.1.2
  let F : Fin (s + 1) → Finset (Fin n) := fun i ↦ F_ext n r s j (B i)
  have hF_all : ∀ i : Fin (s + 1), F i ∈ 𝓕 := by
    intro i
    have h := hB_mem i
    simp only [B_core, Finset.mem_filter] at h
    exact h.2
  rcases shifted_matching_prefix_bound (by omega : 0 < r) 𝓕 h𝓕 hShift hM F hF_all
    with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  let G : Fin (s + 1) → Finset (Fin n) := fun i ↦ (B i).filter (fun v : Fin n ↦ v.val < ℓ)
  have hG_disj : ((Finset.univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint G := by
    intro i₁ _ i₂ _ hi
    have hB_ne : B i₁ ≠ B i₂ := fun h_eq ↦ hi (e.symm.injective (Subtype.ext h_eq))
    have h_disj_B : Disjoint (B i₁) (B i₂) := hM_disj (e.symm i₁).prop (e.symm i₂).prop hB_ne
    exact h_disj_B.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h_sum_G_le_ℓ : ∑ i : Fin (s + 1), (G i).card ≤ ℓ := by
    rw [← Finset.card_biUnion hG_disj]
    have h_sub : Finset.univ.biUnion G ⊆ initFinset n ℓ := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, -, hvi⟩
      exact mem_initFinset.mpr (Finset.mem_filter.mp hvi).2
    calc (Finset.univ.biUnion G).card
      _ ≤ (initFinset n ℓ).card := Finset.card_le_card h_sub
      _ = ℓ := card_initFinset (by omega)
  by_cases hℓ_le : ℓ ≤ r * s + j
  · have hF_eq : ∑ i : Fin (s + 1), ((F i).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        ∑ i : Fin (s + 1), (G i).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [F, G]
      rw [card_filter_F_ext_lt hn (hB_sub_j i)]
      have h_min_zero : min (r * s + r) ℓ - (r * s + j) = 0 := by omega
      rw [h_min_zero, add_zero]
    omega
  · have h_rsr : r * (s + 1) = r * s + r := by ring
    have hF_eq : ∑ i : Fin (s + 1), ((F i).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        (s + 1) * (ℓ - r * s) := by
      have h_each : ∀ i : Fin (s + 1),
          ((F i).filter (fun v : Fin n ↦ v.val < ℓ)).card = ℓ - r * s := by
        intro i
        dsimp [F]
        rw [card_filter_F_ext_lt hn (hB_sub_j i),
          filter_lt_eq_self_of_subset_initFinset (hB_sub_j i) (by omega), hB_card i]
        omega
      rw [Finset.sum_congr rfl (fun i _ ↦ h_each i), Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [hF_eq] at hℓ_lt
    let d : ℕ := ℓ - r * s
    let r' : ℕ := r - d
    have hr_eq : r = r' + d := by omega
    have hℓ_eq : ℓ = r * s + d := by omega
    rw [hr_eq] at hℓ_eq
    have h_alg : (s + 1) * d ≤ ℓ := by nlinarith
    exact not_le_of_gt hℓ_lt h_alg

/-- Every `B ∈ B_core r s j 𝓕` has a prefix `ℓ ≤ r * s + j` with `ℓ < (s + 1) * (B.filter (< ℓ)).card`. -/
theorem exists_lt_mul_card_filter_of_mem_B_core {n r s j : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    {B : Finset (Fin n)} (hB : B ∈ B_core r s j 𝓕) :
    ∃ ℓ : ℕ, ℓ ≤ r * s + j ∧ ℓ < (s + 1) * (B.filter (fun v : Fin n ↦ v.val < ℓ)).card := by
  have _ := hr
  have _ := hs
  simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at hB
  rcases hB with ⟨⟨hB_sub_m1, hB_card⟩, hF_ext_B⟩
  have hB_sub_j : B ⊆ initFinset n (r * s + j) :=
    hB_sub_m1.trans (initFinset_mono (by omega))
  let F : Fin (s + 1) → Finset (Fin n) := fun _ ↦ F_ext n r s j B
  have hF_all : ∀ i : Fin (s + 1), F i ∈ 𝓕 := fun _ ↦ hF_ext_B
  rcases shifted_matching_prefix_bound (by omega : 0 < r) 𝓕 h𝓕 hShift hM F hF_all
    with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  dsimp [F] at hℓ_lt
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hℓ_lt
  by_cases hℓ_le : ℓ ≤ r * s + j
  · refine ⟨ℓ, hℓ_le, ?_⟩
    rw [card_filter_F_ext_lt hn hB_sub_j] at hℓ_lt
    have h_min_zero : min (r * s + r) ℓ - (r * s + j) = 0 := by omega
    rw [h_min_zero, add_zero] at hℓ_lt
    exact hℓ_lt
  · exfalso
    have h_rsr : r * (s + 1) = r * s + r := by ring
    have hF_eq : ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card = ℓ - r * s := by
      rw [card_filter_F_ext_lt hn hB_sub_j,
        filter_lt_eq_self_of_subset_initFinset hB_sub_j (by omega), hB_card]
      omega
    rw [hF_eq] at hℓ_lt
    let d : ℕ := ℓ - r * s
    let r' : ℕ := r - d
    have hr_eq : r = r' + d := by omega
    have hℓ_eq : ℓ = r * s + d := by omega
    rw [hr_eq] at hℓ_eq
    have h_alg : (s + 1) * d ≤ ℓ := by nlinarith
    exact not_le_of_gt hℓ_lt h_alg

/- ## 2. Base Case `s = 1` (`k = 2`) -/

/-- For `n = 2 * r`, any `r`-uniform family `𝓕` on `Fin n` with no `2` disjoint edges
has `2 * 𝓕.card ≤ (2 * r).choose r`, hence `𝓕.card ≤ (2 * r - 1).choose r = aVal r 1`. -/
theorem card_le_aVal_of_s_eq_one_two_mul {n r : ℕ} (hr : 1 ≤ r) (hn : n = 2 * r)
    (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = 2 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card ≤ aVal r 1 := by
  let P : Finset (Finset (Fin n)) := Finset.univ.powersetCard r
  let complMap : Finset (Fin n) ↪ Finset (Fin n) :=
    ⟨fun E ↦ Finset.univ \ E, fun E₁ E₂ h ↦ by
      dsimp at h
      rw [← Finset.compl_eq_univ_sdiff, ← Finset.compl_eq_univ_sdiff] at h
      exact compl_injective h⟩
  have h_map_sub : 𝓕.map complMap ⊆ P \ 𝓕 := by
    intro A hA
    rcases Finset.mem_map.mp hA with ⟨E, hE, rfl⟩
    have hE_pow := h𝓕 hE
    have hE_card : E.card = r := (Finset.mem_powersetCard.mp hE_pow).2
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · simp only [P, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      change (Finset.univ \ E).card = r
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, Fintype.card_fin,
        hE_card]
      omega
    · intro h_compl_mem
      have h_disj : Disjoint E (Finset.univ \ E) := disjoint_sdiff_self_right
      have h_ne : E ≠ Finset.univ \ E := by
        intro h_eq
        have h_d : Disjoint E E := by
          convert h_disj using 2
        have h_emp : E = ∅ := disjoint_self.mp h_d
        rw [h_emp, Finset.card_empty] at hE_card
        omega
      refine hM ⟨{E, Finset.univ \ E}, ?_, ?_, ?_⟩
      · intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl
        · exact hE
        · exact h_compl_mem
      · exact Finset.card_pair h_ne
      · intro X hX Y hY hXY
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hXY rfl).elim
        · exact h_disj
        · exact h_disj.symm
        · exact (hXY rfl).elim
  have h_card_map : (𝓕.map complMap).card ≤ (P \ 𝓕).card := Finset.card_le_card h_map_sub
  rw [Finset.card_map, Finset.card_sdiff_of_subset h𝓕] at h_card_map
  have hP_card : P.card = (2 * r).choose r := by
    simp [P, hn]
  have h_two_mul : (2 * r).choose r = 2 * (2 * r - 1).choose r := by
    have h_pascal := Nat.choose_succ_succ (2 * r - 1) (r - 1)
    simp only [Nat.succ_eq_add_one] at h_pascal
    have h1 : 2 * r - 1 + 1 = 2 * r := by omega
    have h2 : r - 1 + 1 = r := by omega
    rw [h1, h2] at h_pascal
    have h_symm : (2 * r - 1).choose (r - 1) = (2 * r - 1).choose r := by
      have h_sub : 2 * r - 1 - r = r - 1 := by omega
      rw [← h_sub]
      exact Nat.choose_symm (by omega : r ≤ 2 * r - 1)
    omega
  have h_aVal : aVal r 1 = (2 * r - 1).choose r := by
    unfold aVal
    rw [show r * (1 + 1) = 2 * r by ring]
  change 𝓕.card ≤ P.card - 𝓕.card at h_card_map
  omega

/- ## 3. Unconditional Step Bounds (`p = 1`, `s = 1`, `r = 2`, and `n ≥ n_1`) -/

/-- Stepping `bVal` in both `n` and `s`:
`bVal n r s = (n - 1).choose (r - 1) + bVal (n - 1) r (s - 1)`. -/
theorem bVal_step_s {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r * (s + 1) - 1 ≤ n) :
    bVal n r s = (n - 1).choose (r - 1) + bVal (n - 1) r (s - 1) := by
  have hrs : s + 1 ≤ r * (s + 1) := Nat.le_mul_of_pos_left (s + 1) hr
  rw [bVal_eq_sum n r s hr (by omega), bVal_eq_sum (n - 1) r (s - 1) hr (by omega)]
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_cancel]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 1
  omega

/-- For `m₁ = r * (s₁ + 1) - 1` and `k ≤ r - 1`,
`(m₁ + s₁).choose k ≤ (k + 1) * m₁.choose k`. -/
lemma choose_add_le_mul_choose {r s₁ k : ℕ} (hk : k ≤ r - 1) :
    (r * (s₁ + 1) - 1 + s₁).choose k ≤ (k + 1) * (r * (s₁ + 1) - 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ r - 1 := by omega
    have ih' := ih hk_le
    let m₁ := r * (s₁ + 1) - 1
    change (m₁ + s₁).choose (k + 1) ≤ (k + 2) * m₁.choose (k + 1)
    change (m₁ + s₁).choose k ≤ (k + 1) * m₁.choose k at ih'
    have hr_pos : 2 ≤ r := by omega
    have hm₁_ge : k + 1 ≤ m₁ := by
      dsimp [m₁]
      have : r * 1 ≤ r * (s₁ + 1) := Nat.mul_le_mul_left r (by omega)
      omega
    have h1 : (m₁ + s₁).choose (k + 1) * (k + 1) = (m₁ + s₁ - k) * (m₁ + s₁).choose k := by
      have h := Nat.choose_succ_right_eq (m₁ + s₁) k
      linarith
    have h2 : m₁.choose (k + 1) * (k + 1) = (m₁ - k) * m₁.choose k := by
      have h := Nat.choose_succ_right_eq m₁ k
      linarith
    have h_alg : (m₁ + s₁ - k) * (k + 1) ≤ (k + 2) * (m₁ - k) := by
      have h_sub1 : m₁ + s₁ - k = m₁ - k + s₁ := by omega
      have h_sub2 : (k + 1) * s₁ ≤ m₁ - k := by
        have hk_r : k + 1 ≤ r - 1 := hk
        have h_mul : (k + 1) * (s₁ + 1) ≤ (r - 1) * (s₁ + 1) :=
          Nat.mul_le_mul_right (s₁ + 1) hk_r
        have h_exp : r * (s₁ + 1) = (r - 1) * (s₁ + 1) + (s₁ + 1) := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr1]
          ring
        have h_exp2 : (k + 1) * (s₁ + 1) = (k + 1) * s₁ + (k + 1) := by ring
        dsimp [m₁]
        omega
      rw [h_sub1]
      nlinarith
    have h_step : (m₁ + s₁).choose (k + 1) * (k + 1) ≤
        ((k + 2) * m₁.choose (k + 1)) * (k + 1) := by
      calc (m₁ + s₁).choose (k + 1) * (k + 1)
        _ = (m₁ + s₁ - k) * (m₁ + s₁).choose k := h1
        _ ≤ (m₁ + s₁ - k) * ((k + 1) * m₁.choose k) := Nat.mul_le_mul_left _ ih'
        _ = ((m₁ + s₁ - k) * (k + 1)) * m₁.choose k := by ring
        _ ≤ ((k + 2) * (m₁ - k)) * m₁.choose k := Nat.mul_le_mul_right _ h_alg
        _ = (k + 2) * ((m₁ - k) * m₁.choose k) := by ring
        _ = (k + 2) * (m₁.choose (k + 1) * (k + 1)) := by rw [← h2]
        _ = ((k + 2) * m₁.choose (k + 1)) * (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_right h_step (Nat.succ_pos k)

/-- `aVal r s₁ + r * (r * (s₁ + 1) - 1).choose (r - 1) ≤ aVal r (s₁ + 1)`. -/
lemma aVal_add_mul_choose_le_aVal_succ {r s₁ : ℕ} (hr : 1 ≤ r) :
    aVal r s₁ + r * (r * (s₁ + 1) - 1).choose (r - 1) ≤ aVal r (s₁ + 1) := by
  let m₁ := r * (s₁ + 1) - 1
  have hm₂ : r * (s₁ + 1 + 1) - 1 = m₁ + r := by
    dsimp [m₁]
    have h_pos : 1 ≤ r * (s₁ + 1) := Nat.mul_pos hr (Nat.succ_pos s₁)
    have h_mul : r * (s₁ + 1 + 1) = r * (s₁ + 1) + r := by ring
    omega
  unfold aVal
  rw [hm₂]
  change m₁.choose r + r * m₁.choose (r - 1) ≤ (m₁ + r).choose r
  suffices ∀ d : ℕ, m₁.choose r + d * m₁.choose (r - 1) ≤ (m₁ + d).choose r from this r
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hr1 : r = (r - 1) + 1 := by omega
    have h_pascal : (m₁ + (d + 1)).choose r =
        (m₁ + d).choose r + (m₁ + d).choose (r - 1) := by
      rw [show m₁ + (d + 1) = (m₁ + d) + 1 by omega]
      conv_lhs => rw [hr1]
      rw [Nat.choose_succ_succ' (m₁ + d) (r - 1), ← hr1, add_comm]
    have h_mono : m₁.choose (r - 1) ≤ (m₁ + d).choose (r - 1) :=
      Nat.choose_le_choose (r - 1) (by omega)
    rw [h_pascal, Nat.succ_mul]
    omega

/-- Unconditional inequality for Case `p = 1`:
`(n - 1).choose (r - 1) + max (aVal r (s - 1)) (bVal (n - 1) r (s - 1)) ≤ max (aVal r s) (bVal n r s)`. -/
theorem choose_add_max_aVal_bVal_le {n r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hn : r * (s + 1) - 1 ≤ n) :
    (n - 1).choose (r - 1) + max (aVal r (s - 1)) (bVal (n - 1) r (s - 1)) ≤
      max (aVal r s) (bVal n r s) := by
  by_cases h_le : aVal r (s - 1) ≤ bVal (n - 1) r (s - 1)
  · rw [max_eq_right h_le, ← bVal_step_s (by omega) (by omega) hn]
    exact le_max_right _ _
  · rw [max_eq_left (le_of_not_ge h_le)]
    refine le_trans ?_ (le_max_left (aVal r s) (bVal n r s))
    let s₁ := s - 1
    have hs_eq : s = s₁ + 1 := by omega
    have h_lt_n : n - 1 < r * (s₁ + 1) - 1 + (s₁ / 2 + 1) := by
      by_contra h_ge
      have h_ge' : r * (s₁ + 1) - 1 + (s₁ / 2 + 1) ≤ n - 1 := by omega
      exact h_le (aVal_le_bVal_of_ge (n - 1) r s₁ (by omega) h_ge')
    have hn_le : n - 1 ≤ r * (s₁ + 1) - 1 + s₁ := by omega
    have h_ch1 : (n - 1).choose (r - 1) ≤ (r * (s₁ + 1) - 1 + s₁).choose (r - 1) :=
      Nat.choose_le_choose (r - 1) hn_le
    have h_ch2 : (r * (s₁ + 1) - 1 + s₁).choose (r - 1) ≤
        r * (r * (s₁ + 1) - 1).choose (r - 1) := by
      have h := choose_add_le_mul_choose (s₁ := s₁) (le_rfl : r - 1 ≤ r - 1)
      have hr1 : r - 1 + 1 = r := by omega
      rwa [hr1] at h
    have h_ch3 : aVal r s₁ + r * (r * (s₁ + 1) - 1).choose (r - 1) ≤ aVal r s := by
      rw [hs_eq]
      exact aVal_add_mul_choose_le_aVal_succ (s₁ := s₁) (by omega : 1 ≤ r)
    change (n - 1).choose (r - 1) + aVal r s₁ ≤ aVal r s
    omega

/-- At `n = r * (s + 1) - 1`, any `r`-uniform family `𝓕` on `Fin n` has `𝓕.card ≤ aVal r s`. -/
theorem card_le_aVal_of_eq {n r s : ℕ} (hn : n = r * (s + 1) - 1)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) :
    𝓕.card ≤ aVal r s := by
  calc 𝓕.card
    _ ≤ (Finset.univ.powersetCard r : Finset (Finset (Fin n))).card :=
        Finset.card_le_card h𝓕
    _ = n.choose r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ = aVal r s := by rw [hn, aVal]

/-- Case `p = 1`: If `(B_core r s 1 𝓕).Nonempty` and the bound holds for `(n - 1, r, s - 1)`,
then `𝓕.card ≤ max (aVal r s) (bVal n r s)`. -/
theorem card_le_max_of_B_core_one_nonempty {n r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hn : r * (s + 1) ≤ n) {𝓕 : Finset (Finset (Fin n))}
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hB1 : (B_core r s 1 𝓕).Nonempty)
    (ih_s : ∀ 𝓖 : Finset (Finset (Fin (n - 1))),
      𝓖 ⊆ Finset.univ.powersetCard r → IsShifted 𝓖 →
      (¬ ∃ M ⊆ 𝓖, M.card = s ∧ (M : Set (Finset (Fin (n - 1)))).PairwiseDisjoint id) →
      𝓖.card ≤ max (aVal r (s - 1)) (bVal (n - 1) r (s - 1))) :
    𝓕.card ≤ max (aVal r s) (bVal n r s) := by
  have h_del_no := no_matching_delFirst_of_B_core_one_nonempty hr (by omega) hn h𝓕 hShift hM hB1
  have h_del_le := ih_s (delFirst 𝓕) (delFirst_subset_powersetCard h𝓕)
    (isShifted_delFirst hShift) h_del_no
  have h_card := card_le_choose_add_card_delFirst (by omega : 1 ≤ r) h𝓕
  have h_step := choose_add_max_aVal_bVal_le hr hs (by omega : r * (s + 1) - 1 ≤ n)
  omega

/-- Base case `r = 1`: `𝓕.card ≤ max (aVal 1 s) (bVal n 1 s)` for all `1 ≤ s` and `s ≤ n`. -/
theorem card_le_max_of_r_eq_one {n s : ℕ} (hs : 1 ≤ s) (_hn : s ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard 1)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card ≤ max (aVal 1 s) (bVal n 1 s) := by
  have h_le : 𝓕.card ≤ s := by
    have h := card_le_of_powersetCard_one (Nat.succ_pos s) 𝓕 h𝓕 hM
    omega
  have ha : aVal 1 s = s := by
    unfold aVal
    simp
  omega

/-- Stepping `n - 1 → n` via `delLast` and `linkLast`: if `(delLast 𝓕).card ≤ max (aVal r s) (bVal (n - 1) r s)`
and `aVal r s ≤ bVal (n - 1) r s`, then `𝓕.card ≤ max (aVal r s) (bVal n r s)`. -/
theorem card_le_max_step_n {n r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hb_ge : aVal r s ≤ bVal (n - 1) r s)
    (ih_n : (delLast 𝓕).card ≤ max (aVal r s) (bVal (n - 1) r s))
    (ih_r : ∀ 𝓖 : Finset (Finset (Fin (n - 1))),
      𝓖 ⊆ Finset.univ.powersetCard (r - 1) → IsShifted 𝓖 →
      (¬ ∃ M ⊆ 𝓖, M.card = s + 1 ∧ (M : Set (Finset (Fin (n - 1)))).PairwiseDisjoint id) →
      𝓖.card ≤ max (aVal (r - 1) s) (bVal (n - 1) (r - 1) s)) :
    𝓕.card ≤ max (aVal r s) (bVal n r s) := by
  have hn0 : 0 < n := by nlinarith
  have h_split := card_eq_card_delLast_add_card_linkLast 𝓕 hn0
  have h_link_no := no_matching_linkLast (by omega) (by omega) hn h𝓕 hShift hM hn0
  have h_link_le := ih_r (linkLast 𝓕 hn0) (linkLast_subset_powersetCard (by omega) h𝓕 hn0)
    (isShifted_linkLast hShift hn0) h_link_no
  have h_ab_r1 : aVal (r - 1) s ≤ bVal (n - 1) (r - 1) s := by
    apply aVal_le_bVal_of_ge (n - 1) (r - 1) s (by omega)
    have : r * (s + 1) = (r - 1) * (s + 1) + (s + 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1]
      ring
    omega
  rw [max_eq_right hb_ge] at ih_n
  rw [max_eq_right h_ab_r1] at h_link_le
  have h_pascal : bVal n r s = bVal (n - 1) r s + bVal (n - 1) (r - 1) s := by
    apply bVal_pascal n r s hr
    have : 2 * (s + 1) ≤ r * (s + 1) := Nat.mul_le_mul_right (s + 1) hr
    omega
  refine le_trans ?_ (le_max_right (aVal r s) (bVal n r s))
  omega

/-- Base case `s = 1`: `𝓕.card ≤ max (aVal r 1) (bVal n r 1)` for all `2 ≤ r` and `2 * r - 1 ≤ n`. -/
theorem card_le_max_of_s_eq_one {n r : ℕ} (hr : 2 ≤ r) (hn : r * (1 + 1) - 1 ≤ n)
    (ih_r : ∀ m : ℕ, (r - 1) * (1 + 1) - 1 ≤ m → ∀ 𝓖 : Finset (Finset (Fin m)),
      𝓖 ⊆ Finset.univ.powersetCard (r - 1) → IsShifted 𝓖 →
      (¬ ∃ M ⊆ 𝓖, M.card = 2 ∧ (M : Set (Finset (Fin m))).PairwiseDisjoint id) →
      𝓖.card ≤ max (aVal (r - 1) 1) (bVal m (r - 1) 1))
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = 2 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card ≤ max (aVal r 1) (bVal n r 1) := by
  induction n with
  | zero => omega
  | succ n' ih =>
    rcases eq_or_lt_of_le hn with h_eq | hn_gt
    · exact le_trans (card_le_aVal_of_eq h_eq.symm h𝓕) (le_max_left _ _)
    · rcases eq_or_lt_of_le (by omega : 2 * r ≤ n' + 1) with h_eq2 | hn_gt2
      · exact le_trans (card_le_aVal_of_s_eq_one_two_mul (by omega) h_eq2.symm 𝓕 h𝓕 hM) (le_max_left _ _)
      · have hn_ge : r * (1 + 1) ≤ n' + 1 := by omega
        have h_del_le := ih (by omega) (delLast_subset_powersetCard h𝓕) (isShifted_delLast hShift)
          (no_matching_delLast hM)
        have hb_ge : aVal r 1 ≤ bVal n' r 1 := by
          apply aVal_le_bVal_of_ge n' r 1 (by omega)
          omega
        exact card_le_max_step_n hr le_rfl hn_ge h𝓕 hShift hM hb_ge h_del_le
          (ih_r n' (by omega))

/-- Case `r = 2`: `𝓕.card ≤ max (aVal 2 s) (bVal n 2 s)` for all `1 ≤ s` and `2 * (s + 1) - 1 ≤ n`. -/
theorem card_le_max_of_r_eq_two {n s : ℕ} (hs : 1 ≤ s) (hn : 2 * (s + 1) - 1 ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard 2)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card ≤ max (aVal 2 s) (bVal n 2 s) := by
  induction s generalizing n with
  | zero => omega
  | succ s' ih_s =>
    rcases eq_or_lt_of_le hs with h_s1 | hs2
    · have hs0 : s' = 0 := by omega
      subst hs0
      refine card_le_max_of_s_eq_one le_rfl hn ?_ h𝓕 hShift hM
      intro m hm 𝓖 h𝓖 _ hM_𝓖
      exact card_le_max_of_r_eq_one le_rfl (by omega) h𝓖 hM_𝓖
    · rcases eq_or_lt_of_le hn with h_eq | hn_gt
      · exact le_trans (card_le_aVal_of_eq h_eq.symm h𝓕) (le_max_left _ _)
      · by_cases hB1 : (B_core 2 (s' + 1) 1 𝓕).Nonempty
        · refine card_le_max_of_B_core_one_nonempty le_rfl hs2 (by omega) h𝓕 hShift hM hB1 ?_
          intro 𝓖 h𝓖 hShift_𝓖 hM_𝓖
          exact ih_s (by omega) (by omega) h𝓖 hShift_𝓖 hM_𝓖
        · rw [Finset.not_nonempty_iff_eq_empty] at hB1
          have h_decomp := core_decomposition_le le_rfl hs (by omega : 2 * (s' + 1 + 1) ≤ n) 𝓕 h𝓕 hShift hM
          have h_Ico : Finset.Ico 1 2 = {1} := rfl
          rw [h_Ico, Finset.sum_singleton, hB1, Finset.card_empty, zero_mul, add_zero] at h_decomp
          have h_aVal : (2 * (s' + 1 + 1) - 1).choose 2 = aVal 2 (s' + 1) := rfl
          rw [h_aVal] at h_decomp
          refine le_trans ?_ (le_max_left (aVal 2 (s' + 1)) (bVal n 2 (s' + 1)))
          omega

/- ## 5. Partition-Free Kleitman Bound and Exact Bound at `n = r * (s + 1)` -/

lemma choose_mul_eq_mul_choose (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (r * k).choose r = k * (r * k - 1).choose (r - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · simp [Nat.choose_self]
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk'1 : 1 ≤ k' := by omega
    have hrk : r ≤ r * (k' + 1) := by nlinarith
    have h_pascal := Nat.choose_succ_succ (r * (k' + 1) - 1) (r - 1)
    simp only [Nat.succ_eq_add_one] at h_pascal
    have h1 : r * (k' + 1) - 1 + 1 = r * (k' + 1) := by omega
    have h2 : r - 1 + 1 = r := by omega
    rw [h1, h2] at h_pascal
    rw [h_pascal, choose_mul_succ_sub_one r k' hr]
    ring

/-- Partition-free Kleitman theorem by induction on `k`: for any `U : Finset α` of size `r * k`
and any family `𝓖` with no `k`-matching inside `U.powersetCard r`, at least
`(r * k - 1).choose (r - 1)` `r`-subsets of `U` are missing from `𝓖`. -/
theorem card_sdiff_powersetCard_ge_of_no_matching {α : Type*} [DecidableEq α]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) {U : Finset α} (hU : U.card = r * k)
    (𝓖 : Finset (Finset α))
    (hM : ¬ ∃ M ⊆ U.powersetCard r ∩ 𝓖, M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id) :
    (r * k - 1).choose (r - 1) ≤ (U.powersetCard r \ 𝓖).card := by
  induction k generalizing U with
  | zero => omega
  | succ k' ih =>
    let P := U.powersetCard r
    let 𝓖_U := P ∩ 𝓖
    let 𝓒_U := P \ 𝓖
    have h_part : 𝓖_U.card + 𝓒_U.card = P.card :=
      Finset.card_inter_add_card_sdiff P 𝓖
    have hP_card : P.card = (k' + 1) * (r * (k' + 1) - 1).choose (r - 1) := by
      dsimp [P]
      rw [Finset.card_powersetCard, hU, choose_mul_eq_mul_choose r (k' + 1) hr (by omega)]
    rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · have h𝓖_emp : 𝓖_U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro E hE
        refine hM ⟨{E}, ?_, Finset.card_singleton E, ?_⟩
        · intro X hX
          rw [Finset.mem_singleton] at hX
          exact hX ▸ hE
        · simp [Set.pairwiseDisjoint_singleton]
      rw [h𝓖_emp, Finset.card_empty, zero_add] at h_part
      change (r * (0 + 1) - 1).choose (r - 1) ≤ 𝓒_U.card
      omega
    · have h_row_lb : ∀ E ∈ 𝓖_U,
          (r * k' - 1).choose (r - 1) ≤ (𝓒_U.filter (fun F ↦ Disjoint E F)).card := by
        intro E hE
        have hE_P : E ∈ P := (Finset.mem_inter.mp hE).1
        have hE_sub : E ⊆ U := (Finset.mem_powersetCard.mp hE_P).1
        have hE_card : E.card = r := (Finset.mem_powersetCard.mp hE_P).2
        have hUE_card : (U \ E).card = r * k' := by
          rw [Finset.card_sdiff_of_subset hE_sub, hU, hE_card]
          have : r * (k' + 1) = r * k' + r := by ring
          omega
        have hUE_no_M : ¬ ∃ M' ⊆ (U \ E).powersetCard r ∩ 𝓖,
            M'.card = k' ∧ (M' : Set (Finset α)).PairwiseDisjoint id := by
          rintro ⟨M', hM'_sub, hM'_card, hM'_disj⟩
          have hE_disj_M' : ∀ F ∈ M', Disjoint E F := by
            intro F hF
            have hF_UE : F ⊆ U \ E :=
              (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (hM'_sub hF)).1).1
            rw [Finset.subset_sdiff] at hF_UE
            exact hF_UE.2.symm
          have hE_notMem : E ∉ M' := by
            intro hE_in
            have h_d := hE_disj_M' E hE_in
            have h_emp : E = ∅ := disjoint_self.mp h_d
            rw [h_emp, Finset.card_empty] at hE_card
            omega
          refine hM ⟨insert E M', ?_, ?_, ?_⟩
          · intro X hX
            rcases Finset.mem_insert.mp hX with rfl | hX'
            · exact hE
            · have hX_UE := hM'_sub hX'
              rw [Finset.mem_inter, Finset.mem_powersetCard] at hX_UE ⊢
              exact ⟨⟨hX_UE.1.1.trans Finset.sdiff_subset, hX_UE.1.2⟩, hX_UE.2⟩
          · rw [Finset.card_insert_of_notMem hE_notMem, hM'_card]
          · rw [Finset.coe_insert]
            refine hM'_disj.insert fun F hF _ ↦ hE_disj_M' F hF
        have h_ih := ih hk' hUE_card hUE_no_M
        refine le_trans h_ih (Finset.card_le_card ?_)
        intro F hF
        simp only [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.subset_sdiff] at hF
        simp only [𝓒_U, P, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard]
        exact ⟨⟨⟨hF.1.1.1, hF.1.2⟩, hF.2⟩, hF.1.1.2.symm⟩
      have h_col_ub : ∀ F ∈ 𝓒_U,
          (𝓖_U.filter (fun E ↦ Disjoint E F)).card ≤ k' * (r * k' - 1).choose (r - 1) := by
        intro F hF
        have hF_P : F ∈ P := (Finset.mem_sdiff.mp hF).1
        have hF_sub : F ⊆ U := (Finset.mem_powersetCard.mp hF_P).1
        have hF_card : F.card = r := (Finset.mem_powersetCard.mp hF_P).2
        have hUF_card : (U \ F).card = r * k' := by
          rw [Finset.card_sdiff_of_subset hF_sub, hU, hF_card]
          have : r * (k' + 1) = r * k' + r := by ring
          omega
        have h_sub : 𝓖_U.filter (fun E ↦ Disjoint E F) ⊆ (U \ F).powersetCard r := by
          intro E hE
          simp only [𝓖_U, P, Finset.mem_filter, Finset.mem_inter, Finset.mem_powersetCard] at hE ⊢
          exact ⟨Finset.subset_sdiff.mpr ⟨hE.1.1.1, hE.2⟩, hE.1.1.2⟩
        calc (𝓖_U.filter (fun E ↦ Disjoint E F)).card
          _ ≤ ((U \ F).powersetCard r).card := Finset.card_le_card h_sub
          _ = (r * k').choose r := by rw [Finset.card_powersetCard, hUF_card]
          _ = k' * (r * k' - 1).choose (r - 1) := choose_mul_eq_mul_choose r k' hr hk'
      have h_sum_swap :
          (∑ E ∈ 𝓖_U, (𝓒_U.filter (fun F ↦ Disjoint E F)).card) =
          ∑ F ∈ 𝓒_U, (𝓖_U.filter (fun E ↦ Disjoint E F)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have h_lb_sum :
          𝓖_U.card * (r * k' - 1).choose (r - 1) ≤
          ∑ E ∈ 𝓖_U, (𝓒_U.filter (fun F ↦ Disjoint E F)).card := by
        calc 𝓖_U.card * (r * k' - 1).choose (r - 1)
          _ = ∑ _ ∈ 𝓖_U, (r * k' - 1).choose (r - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ E ∈ 𝓖_U, (𝓒_U.filter (fun F ↦ Disjoint E F)).card :=
            Finset.sum_le_sum h_row_lb
      have h_ub_sum :
          (∑ F ∈ 𝓒_U, (𝓖_U.filter (fun E ↦ Disjoint E F)).card) ≤
          𝓒_U.card * (k' * (r * k' - 1).choose (r - 1)) := by
        calc (∑ F ∈ 𝓒_U, (𝓖_U.filter (fun E ↦ Disjoint E F)).card)
          _ ≤ ∑ _ ∈ 𝓒_U, k' * (r * k' - 1).choose (r - 1) :=
            Finset.sum_le_sum h_col_ub
          _ = 𝓒_U.card * (k' * (r * k' - 1).choose (r - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
      have h_c_pos : 0 < (r * k' - 1).choose (r - 1) := by
        apply Nat.choose_pos
        have : r * 1 ≤ r * k' := Nat.mul_le_mul_left r hk'
        omega
      have h_mul_le : 𝓖_U.card * (r * k' - 1).choose (r - 1) ≤
          (k' * 𝓒_U.card) * (r * k' - 1).choose (r - 1) := by
        calc 𝓖_U.card * (r * k' - 1).choose (r - 1)
          _ ≤ 𝓒_U.card * (k' * (r * k' - 1).choose (r - 1)) := by
            omega
          _ = (k' * 𝓒_U.card) * (r * k' - 1).choose (r - 1) := by ring
      have h_𝓖_le : 𝓖_U.card ≤ k' * 𝓒_U.card :=
        Nat.le_of_mul_le_mul_right h_mul_le h_c_pos
      have h_tot_le : (k' + 1) * (r * (k' + 1) - 1).choose (r - 1) ≤ (k' + 1) * 𝓒_U.card := by
        calc (k' + 1) * (r * (k' + 1) - 1).choose (r - 1)
          _ = 𝓖_U.card + 𝓒_U.card := by rw [h_part, hP_card]
          _ ≤ k' * 𝓒_U.card + 𝓒_U.card := Nat.add_le_add_right h_𝓖_le _
          _ = (k' + 1) * 𝓒_U.card := by ring
      exact Nat.le_of_mul_le_mul_left h_tot_le (by omega)

/-- For `n = r * (s + 1)`, any `r`-uniform family `𝓕` on `Fin n` with no `(s + 1)`-matching
has `𝓕.card ≤ aVal r s` (unconditionally for all `1 ≤ r` and `1 ≤ s`, without needing shiftedness). -/
theorem card_le_aVal_of_eq_mul {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : n = r * (s + 1))
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card ≤ aVal r s := by
  have hU : (Finset.univ : Finset (Fin n)).card = r * (s + 1) := by
    rw [Finset.card_univ, Fintype.card_fin, hn]
  have hM' : ¬ ∃ M ⊆ (Finset.univ : Finset (Fin n)).powersetCard r ∩ 𝓕,
      M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
    rintro ⟨M, hM_sub, hM_card, hM_disj⟩
    exact hM ⟨M, hM_sub.trans Finset.inter_subset_right, hM_card, hM_disj⟩
  have h_sdiff := card_sdiff_powersetCard_ge_of_no_matching hr (by omega) hU 𝓕 hM'
  have h_add := Finset.card_sdiff_add_card_eq_card h𝓕
  have h_univ : ((Finset.univ : Finset (Fin n)).powersetCard r).card = (r * (s + 1)).choose r := by
    rw [Finset.card_powersetCard, hU]
  have h_pascal := Nat.choose_succ_succ (r * (s + 1) - 1) (r - 1)
  simp only [Nat.succ_eq_add_one] at h_pascal
  have h1 : r * (s + 1) - 1 + 1 = r * (s + 1) := by
    have : 1 ≤ r * (s + 1) := by nlinarith
    omega
  have h2 : r - 1 + 1 = r := by omega
  rw [h1, h2] at h_pascal
  unfold aVal
  omega

/- ## 6. `PrefixDom` Closure of `B_core`, 2-Case `no_matching_sdiff_of_prefix_bound`, and `U_j` Matching Bound -/

/-- `B_core r s j 𝓕` is downward-closed under `PrefixDom` inside `(initFinset n (r * s + j - 1)).powersetCard j`. -/
theorem mem_B_core_of_prefixDom {n r s j : ℕ} (hj : j ≤ r) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (hShift : IsShifted 𝓕)
    {B B' : Finset (Fin n)} (hB : B ∈ B_core r s j 𝓕)
    (hB'_sub : B' ⊆ initFinset n (r * s + j - 1)) (hB'_card : B'.card = j)
    (hDom : PrefixDom B' B) :
    B' ∈ B_core r s j 𝓕 := by
  simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at hB ⊢
  rcases hB with ⟨⟨hB_sub, hB_card⟩, hF_ext⟩
  have hB_sub_j : B ⊆ initFinset n (r * s + j) :=
    hB_sub.trans (initFinset_mono (by omega))
  have hB'_sub_j : B' ⊆ initFinset n (r * s + j) :=
    hB'_sub.trans (initFinset_mono (by omega))
  refine ⟨⟨hB'_sub, hB'_card⟩, ?_⟩
  apply mem_of_prefixDom hShift hF_ext
  · rw [card_F_ext hj hn hB'_sub_j hB'_card, card_F_ext hj hn hB_sub_j hB_card]
  · intro ℓ
    rw [card_filter_F_ext_lt hn hB_sub_j, card_filter_F_ext_lt hn hB'_sub_j]
    have h_le := hDom ℓ
    omega

/-- 2-Case General Prefix Complement No-Matching Theorem:
For any `1 ≤ t ≤ s`, any `B : Fin t → Finset (Fin n)` in `B_core r s j 𝓕`, and any `D : Finset (Fin n)`
such that `∀ ℓ ≤ r * s + j, ∑ i, ((B i).filter (< ℓ)).card ≤ (D.filter (< ℓ)).card`,
on any `U : Finset (Fin n)` disjoint from `D`, `𝓕` has no `(s + 1 - t)`-matching. -/
theorem no_matching_sdiff_of_prefix_bound {n r s j t : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (ht : 1 ≤ t ∧ t ≤ s) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (B : Fin t → Finset (Fin n)) (hB : ∀ i : Fin t, B i ∈ B_core r s j 𝓕)
    (D U : Finset (Fin n)) (hUD : Disjoint U D)
    (hD : ∀ ℓ ≤ r * s + j,
      ∑ i : Fin t, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤
        (D.filter (fun v : Fin n ↦ v.val < ℓ)).card ∨
      ∑ i : Fin t, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card + (s + 1 - t) * r ≤ ℓ) :
    ¬ ∃ M ⊆ U.powersetCard r ∩ 𝓕,
      M.card = s + 1 - t ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  have _ := hr
  have _ := hs
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  let s' : ℕ := s + 1 - t
  have h_ts : t + s' = s + 1 := by omega
  let eM : M ≃ Fin s' := M.equivFinOfCardEq hM_card
  let E : Fin s' → Finset (Fin n) := fun i ↦ (eM.symm i).val
  have hE_mem : ∀ i : Fin s', E i ∈ U.powersetCard r ∩ 𝓕 :=
    fun i ↦ hM_sub (eM.symm i).prop
  have hE_sub_U : ∀ i : Fin s', E i ⊆ U :=
    fun i ↦ (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (hE_mem i)).1).1
  have hE_card : ∀ i : Fin s', (E i).card = r :=
    fun i ↦ (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (hE_mem i)).1).2
  have hE_in_𝓕 : ∀ i : Fin s', E i ∈ 𝓕 :=
    fun i ↦ (Finset.mem_inter.mp (hE_mem i)).2
  have hB_sub_j : ∀ i : Fin t, B i ⊆ initFinset n (r * s + j) := by
    intro i
    have h := hB i
    simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at h
    exact h.1.1.trans (initFinset_mono (by omega))
  have hB_card : ∀ i : Fin t, (B i).card = j := by
    intro i
    have h := hB i
    simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at h
    exact h.1.2
  have hF_ext_in_𝓕 : ∀ i : Fin t, F_ext n r s j (B i) ∈ 𝓕 := by
    intro i
    have h := hB i
    simp only [B_core, Finset.mem_filter] at h
    exact h.2
  let eSum : Fin t ⊕ Fin s' ≃ Fin (s + 1) :=
    finSumFinEquiv.trans (finCongr h_ts)
  let F₀ : Fin t ⊕ Fin s' → Finset (Fin n) :=
    Sum.elim (fun i ↦ F_ext n r s j (B i)) E
  let F : Fin (s + 1) → Finset (Fin n) := F₀ ∘ eSum.symm
  have hF_all : ∀ k : Fin (s + 1), F k ∈ 𝓕 := by
    intro k
    dsimp [F, F₀]
    rcases eSum.symm k with i | i
    · exact hF_ext_in_𝓕 i
    · exact hE_in_𝓕 i
  rcases shifted_matching_prefix_bound (by omega : 0 < r) 𝓕 h𝓕 hShift hM F hF_all
    with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  have h_sum_split : ∑ k : Fin (s + 1), ((F k).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      (∑ i : Fin t, ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card) +
      (∑ i : Fin s', ((E i).filter (fun v : Fin n ↦ v.val < ℓ)).card) := by
    rw [← eSum.sum_comp]
    simp only [F, Function.comp_apply, eSum.symm_apply_apply, Fintype.sum_sum_type, F₀,
      Sum.elim_inl, Sum.elim_inr]
  rw [h_sum_split] at hℓ_lt
  have h_E_le : ∑ i : Fin s', ((E i).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ s' * r := by
    calc ∑ i : Fin s', ((E i).filter (fun v : Fin n ↦ v.val < ℓ)).card
      _ ≤ ∑ _i : Fin s', r := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← hE_card i]
        exact Finset.card_filter_le _ _
      _ = s' * r := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  by_cases hℓ_le : ℓ ≤ r * s + j
  · have h_B_eq : ∑ i : Fin t, ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        ∑ i : Fin t, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [card_filter_F_ext_lt hn (hB_sub_j i)]
      have h_min_zero : min (r * s + r) ℓ - (r * s + j) = 0 := by omega
      rw [h_min_zero, add_zero]
    let GE : Fin s' → Finset (Fin n) := fun i ↦ (E i).filter (fun v : Fin n ↦ v.val < ℓ)
    have hGE_disj : ((Finset.univ : Finset (Fin s')) : Set (Fin s')).PairwiseDisjoint GE := by
      intro i₁ _ i₂ _ hi
      have hE_ne : E i₁ ≠ E i₂ := fun h_eq ↦ hi (eM.symm.injective (Subtype.ext h_eq))
      have h_disj_E : Disjoint (E i₁) (E i₂) := hM_disj (eM.symm i₁).prop (eM.symm i₂).prop hE_ne
      exact h_disj_E.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h_disj_D_GE : Disjoint (D.filter (fun v : Fin n ↦ v.val < ℓ)) (Finset.univ.biUnion GE) := by
      rw [Finset.disjoint_biUnion_right]
      intro i _
      exact (hUD.symm.mono_right (hE_sub_U i)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h_union_sub : D.filter (fun v : Fin n ↦ v.val < ℓ) ∪ Finset.univ.biUnion GE ⊆
        initFinset n ℓ := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvD | hvE
      · exact mem_initFinset.mpr (Finset.mem_filter.mp hvD).2
      · rcases Finset.mem_biUnion.mp hvE with ⟨i, -, hvi⟩
        exact mem_initFinset.mpr (Finset.mem_filter.mp hvi).2
    have h_sum_le_ℓ : (D.filter (fun v : Fin n ↦ v.val < ℓ)).card +
        ∑ i : Fin s', (GE i).card ≤ ℓ := by
      rw [← Finset.card_biUnion hGE_disj, ← Finset.card_union_of_disjoint h_disj_D_GE]
      calc (D.filter (fun v : Fin n ↦ v.val < ℓ) ∪ Finset.univ.biUnion GE).card
        _ ≤ (initFinset n ℓ).card := Finset.card_le_card h_union_sub
        _ = ℓ := card_initFinset (by omega)
    have hD_ℓ : ∑ i : Fin t, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤
          (D.filter (fun v : Fin n ↦ v.val < ℓ)).card ∨
        ∑ i : Fin t, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card + s' * r ≤ ℓ :=
      hD ℓ hℓ_le
    dsimp [GE] at h_sum_le_ℓ
    omega
  · have h_rsr : r * (s + 1) = r * s + r := by ring
    have h_B_eq : ∑ i : Fin t, ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        t * (ℓ - r * s) := by
      have h_each : ∀ i : Fin t,
          ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card = ℓ - r * s := by
        intro i
        rw [card_filter_F_ext_lt hn (hB_sub_j i),
          filter_lt_eq_self_of_subset_initFinset (hB_sub_j i) (by omega), hB_card i]
        omega
      rw [Finset.sum_congr rfl (fun i _ ↦ h_each i), Finset.sum_const, Finset.card_fin, smul_eq_mul]
    let d : ℕ := r * s + r - ℓ
    have hd_ℓ : ℓ = r * s + r - d := by omega
    have h_sub_rs : ℓ - r * s = r - d := by omega
    have h_alg : t * (ℓ - r * s) + s' * r ≤ ℓ := by
      rw [h_sub_rs]
      have h_le_r : d ≤ r := by omega
      have h_mul : t * (r - d) + s' * r = (t + s') * r - t * d := by
        rw [Nat.add_mul, Nat.mul_sub_left_distrib]
        have : t * d ≤ t * r := Nat.mul_le_mul_left t h_le_r
        omega
      have h_td : d ≤ t * d := Nat.le_mul_of_pos_left d ht.1
      have h_sr : (s + 1) * r = r * s + r := by ring
      rw [h_ts, h_sr] at h_mul
      omega
    omega

/-- When `Z_jm1 n r s j ∈ 𝓕`, `B_core r s j 𝓕` has no `s`-matching in `IcoFinset n (j - 1) (r * s + j - 1)`. -/
theorem no_matching_B_core_Ico_of_Z_jm1_mem {n r s j : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hZ : Z_jm1 n r s j ∈ 𝓕) :
    ¬ ∃ M ⊆ (IcoFinset n (j - 1) (r * s + j - 1)).powersetCard j ∩ B_core r s j 𝓕,
      M.card = s ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  have _ := hr
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  let eM : M ≃ Fin s := M.equivFinOfCardEq hM_card
  let B : Fin s → Finset (Fin n) := fun i ↦ (eM.symm i).val
  have hB_mem : ∀ i : Fin s, B i ∈ (IcoFinset n (j - 1) (r * s + j - 1)).powersetCard j ∩ B_core r s j 𝓕 :=
    fun i ↦ hM_sub (eM.symm i).prop
  have hB_sub_Ico : ∀ i : Fin s, B i ⊆ IcoFinset n (j - 1) (r * s + j - 1) :=
    fun i ↦ (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (hB_mem i)).1).1
  have hB_card : ∀ i : Fin s, (B i).card = j :=
    fun i ↦ (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (hB_mem i)).1).2
  have hB_in_core : ∀ i : Fin s, B i ∈ B_core r s j 𝓕 :=
    fun i ↦ (Finset.mem_inter.mp (hB_mem i)).2
  have hB_sub_j : ∀ i : Fin s, B i ⊆ initFinset n (r * s + j) := by
    intro i
    have h := hB_in_core i
    simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at h
    exact h.1.1.trans (initFinset_mono (by omega))
  have hF_ext_in_𝓕 : ∀ i : Fin s, F_ext n r s j (B i) ∈ 𝓕 := by
    intro i
    have h := hB_in_core i
    simp only [B_core, Finset.mem_filter] at h
    exact h.2
  have h_1s : 1 + s = s + 1 := by omega
  let eSum : Fin 1 ⊕ Fin s ≃ Fin (s + 1) :=
    finSumFinEquiv.trans (finCongr h_1s)
  let F₀ : Fin 1 ⊕ Fin s → Finset (Fin n) :=
    Sum.elim (fun _ ↦ Z_jm1 n r s j) (fun i ↦ F_ext n r s j (B i))
  let F : Fin (s + 1) → Finset (Fin n) := F₀ ∘ eSum.symm
  have hF_all : ∀ k : Fin (s + 1), F k ∈ 𝓕 := by
    intro k
    dsimp [F, F₀]
    rcases eSum.symm k with _ | i
    · exact hZ
    · exact hF_ext_in_𝓕 i
  rcases shifted_matching_prefix_bound (by omega : 0 < r) 𝓕 h𝓕 hShift hM F hF_all
    with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  have h_sum_split : ∑ k : Fin (s + 1), ((F k).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card +
      (∑ i : Fin s, ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card) := by
    rw [← eSum.sum_comp]
    simp only [F, Function.comp_apply, eSum.symm_apply_apply, Fintype.sum_sum_type, F₀,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
  rw [h_sum_split] at hℓ_lt
  by_cases hℓ_le : ℓ ≤ r * s + j
  · have h_B_eq : ∑ i : Fin s, ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        ∑ i : Fin s, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [card_filter_F_ext_lt hn (hB_sub_j i)]
      have h_min_zero : min (r * s + r) ℓ - (r * s + j) = 0 := by omega
      rw [h_min_zero, add_zero]
    rw [h_B_eq] at hℓ_lt
    by_cases hℓ_mid : ℓ ≤ (s + 1) * j - 1
    · have hZ_eq : ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card = min (j - 1) ℓ := by
        rw [card_filter_Z_jm1_lt hs hj hn]
        omega
      let GB : Fin s → Finset (Fin n) := fun i ↦ (B i).filter (fun v : Fin n ↦ v.val < ℓ)
      have hGB_disj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint GB := by
        intro i₁ _ i₂ _ hi
        have hB_ne : B i₁ ≠ B i₂ := fun h_eq ↦ hi (eM.symm.injective (Subtype.ext h_eq))
        have h_disj_B : Disjoint (B i₁) (B i₂) := hM_disj (eM.symm i₁).prop (eM.symm i₂).prop hB_ne
        exact h_disj_B.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h_sub_Ico : Finset.univ.biUnion GB ⊆ IcoFinset n (j - 1) ℓ := by
        intro v hv
        rcases Finset.mem_biUnion.mp hv with ⟨i, -, hvi⟩
        rcases Finset.mem_filter.mp hvi with ⟨hvB, hvℓ⟩
        have hv_Ico := mem_IcoFinset.mp (hB_sub_Ico i hvB)
        exact mem_IcoFinset.mpr ⟨hv_Ico.1, hvℓ⟩
      have h_sum_GB : ∑ i : Fin s, (GB i).card ≤ ℓ - (j - 1) := by
        rw [← Finset.card_biUnion hGB_disj]
        calc (Finset.univ.biUnion GB).card
          _ ≤ (IcoFinset n (j - 1) ℓ).card := Finset.card_le_card h_sub_Ico
          _ = ℓ - (j - 1) := card_IcoFinset (by omega)
      dsimp [GB] at h_sum_GB
      omega
    · have h_mul : (s + 1) * j = j * s + j := by ring
      have h_js : 1 ≤ j * s := Nat.mul_pos hj.1 hs
      have hZ_le : ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ ℓ - j * s := by
        rw [card_filter_Z_jm1_lt hs hj hn]
        omega
      have hB_le : ∑ i : Fin s, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ j * s := by
        calc ∑ i : Fin s, ((B i).filter (fun v : Fin n ↦ v.val < ℓ)).card
          _ ≤ ∑ _i : Fin s, j := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [← hB_card i]
            exact Finset.card_filter_le _ _
          _ = j * s := by
            rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]
      omega
  · have hZ_le_r : ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ r := by
      calc ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card
        _ ≤ (Z_jm1 n r s j).card := Finset.card_filter_le _ _
        _ = r := card_Z_jm1 hs hj hn
    have h_rsr : r * (s + 1) = r * s + r := by ring
    have h_B_eq : ∑ i : Fin s, ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        s * (ℓ - r * s) := by
      have h_each : ∀ i : Fin s,
          ((F_ext n r s j (B i)).filter (fun v : Fin n ↦ v.val < ℓ)).card = ℓ - r * s := by
        intro i
        rw [card_filter_F_ext_lt hn (hB_sub_j i),
          filter_lt_eq_self_of_subset_initFinset (hB_sub_j i) (by omega), hB_card i]
        omega
      rw [Finset.sum_congr rfl (fun i _ ↦ h_each i), Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [h_B_eq] at hℓ_lt
    let d : ℕ := ℓ - r * s
    let r' : ℕ := r - d
    have hr_eq : r = r' + d := by omega
    have hℓ_eq : ℓ = r * s + d := by omega
    rw [hr_eq] at hℓ_eq
    have h_alg : r + s * d ≤ ℓ := by nlinarith
    exact not_le_of_gt hℓ_lt (le_trans (Nat.add_le_add_right hZ_le_r _) h_alg)

/-- General partition-free Kleitman inequality by induction on `k`: for any `U : Finset α` with
`r * k ≤ U.card` and any family `𝓖` with no `k`-matching inside `U.powersetCard r`, we have
`U.card.choose r ≤ k * (U.powersetCard r \ 𝓖).card`. -/
theorem choose_le_mul_card_sdiff_powersetCard_of_no_matching {α : Type*} [DecidableEq α]
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) {U : Finset α} (hU : r * k ≤ U.card)
    (𝓖 : Finset (Finset α))
    (hM : ¬ ∃ M ⊆ U.powersetCard r ∩ 𝓖, M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id) :
    U.card.choose r ≤ k * (U.powersetCard r \ 𝓖).card := by
  induction k generalizing U with
  | zero => omega
  | succ k' ih =>
    let P := U.powersetCard r
    let 𝓖_U := P ∩ 𝓖
    let 𝓒_U := P \ 𝓖
    have h_part : 𝓖_U.card + 𝓒_U.card = P.card :=
      Finset.card_inter_add_card_sdiff P 𝓖
    have hP_card : P.card = U.card.choose r := Finset.card_powersetCard r U
    rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · have h𝓖_emp : 𝓖_U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro E hE
        refine hM ⟨{E}, ?_, Finset.card_singleton E, ?_⟩
        · intro X hX
          rw [Finset.mem_singleton] at hX
          exact hX ▸ hE
        · simp [Set.pairwiseDisjoint_singleton]
      rw [h𝓖_emp, Finset.card_empty, zero_add] at h_part
      change U.card.choose r ≤ (0 + 1) * 𝓒_U.card
      omega
    · have h_row_lb : ∀ E ∈ 𝓖_U,
          (U.card - r).choose r ≤ k' * (𝓒_U.filter (fun F ↦ Disjoint E F)).card := by
        intro E hE
        have hE_P : E ∈ P := (Finset.mem_inter.mp hE).1
        have hE_sub : E ⊆ U := (Finset.mem_powersetCard.mp hE_P).1
        have hE_card : E.card = r := (Finset.mem_powersetCard.mp hE_P).2
        have hUE_card_eq : (U \ E).card = U.card - r := by
          rw [Finset.card_sdiff_of_subset hE_sub, hE_card]
        have hUE_card : r * k' ≤ (U \ E).card := by
          rw [hUE_card_eq]
          have : r * (k' + 1) = r * k' + r := by ring
          omega
        have hUE_no_M : ¬ ∃ M' ⊆ (U \ E).powersetCard r ∩ 𝓖,
            M'.card = k' ∧ (M' : Set (Finset α)).PairwiseDisjoint id := by
          rintro ⟨M', hM'_sub, hM'_card, hM'_disj⟩
          have hE_disj_M' : ∀ F ∈ M', Disjoint E F := by
            intro F hF
            have hF_UE : F ⊆ U \ E :=
              (Finset.mem_powersetCard.mp (Finset.mem_inter.mp (hM'_sub hF)).1).1
            rw [Finset.subset_sdiff] at hF_UE
            exact hF_UE.2.symm
          have hE_notMem : E ∉ M' := by
            intro hE_in
            have h_d := hE_disj_M' E hE_in
            have h_emp : E = ∅ := disjoint_self.mp h_d
            rw [h_emp, Finset.card_empty] at hE_card
            omega
          refine hM ⟨insert E M', ?_, ?_, ?_⟩
          · intro X hX
            rcases Finset.mem_insert.mp hX with rfl | hX'
            · exact hE
            · have hX_UE := hM'_sub hX'
              rw [Finset.mem_inter, Finset.mem_powersetCard] at hX_UE ⊢
              exact ⟨⟨hX_UE.1.1.trans Finset.sdiff_subset, hX_UE.1.2⟩, hX_UE.2⟩
          · rw [Finset.card_insert_of_notMem hE_notMem, hM'_card]
          · rw [Finset.coe_insert]
            refine hM'_disj.insert fun F hF _ ↦ hE_disj_M' F hF
        have h_ih := ih hk' hUE_card hUE_no_M
        rw [hUE_card_eq] at h_ih
        refine le_trans h_ih (Nat.mul_le_mul_left k' (Finset.card_le_card ?_))
        intro F hF
        simp only [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.subset_sdiff] at hF
        simp only [𝓒_U, P, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_powersetCard]
        exact ⟨⟨⟨hF.1.1.1, hF.1.2⟩, hF.2⟩, hF.1.1.2.symm⟩
      have h_col_ub : ∀ F ∈ 𝓒_U,
          (𝓖_U.filter (fun E ↦ Disjoint E F)).card ≤ (U.card - r).choose r := by
        intro F hF
        have hF_P : F ∈ P := (Finset.mem_sdiff.mp hF).1
        have hF_sub : F ⊆ U := (Finset.mem_powersetCard.mp hF_P).1
        have hF_card : F.card = r := (Finset.mem_powersetCard.mp hF_P).2
        have h_sub : 𝓖_U.filter (fun E ↦ Disjoint E F) ⊆ (U \ F).powersetCard r := by
          intro E hE
          simp only [𝓖_U, P, Finset.mem_filter, Finset.mem_inter, Finset.mem_powersetCard] at hE ⊢
          exact ⟨Finset.subset_sdiff.mpr ⟨hE.1.1.1, hE.2⟩, hE.1.1.2⟩
        calc (𝓖_U.filter (fun E ↦ Disjoint E F)).card
          _ ≤ ((U \ F).powersetCard r).card := Finset.card_le_card h_sub
          _ = (U.card - r).choose r := by
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hF_sub, hF_card]
      have h_sum_swap :
          (∑ E ∈ 𝓖_U, (𝓒_U.filter (fun F ↦ Disjoint E F)).card) =
          ∑ F ∈ 𝓒_U, (𝓖_U.filter (fun E ↦ Disjoint E F)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have h_lb_sum :
          𝓖_U.card * (U.card - r).choose r ≤
          k' * ∑ E ∈ 𝓖_U, (𝓒_U.filter (fun F ↦ Disjoint E F)).card := by
        calc 𝓖_U.card * (U.card - r).choose r
          _ = ∑ _ ∈ 𝓖_U, (U.card - r).choose r := by
            rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ E ∈ 𝓖_U, k' * (𝓒_U.filter (fun F ↦ Disjoint E F)).card :=
            Finset.sum_le_sum h_row_lb
          _ = k' * ∑ E ∈ 𝓖_U, (𝓒_U.filter (fun F ↦ Disjoint E F)).card := by
            rw [Finset.mul_sum]
      have h_ub_sum :
          (∑ F ∈ 𝓒_U, (𝓖_U.filter (fun E ↦ Disjoint E F)).card) ≤
          𝓒_U.card * (U.card - r).choose r := by
        calc (∑ F ∈ 𝓒_U, (𝓖_U.filter (fun E ↦ Disjoint E F)).card)
          _ ≤ ∑ _ ∈ 𝓒_U, (U.card - r).choose r :=
            Finset.sum_le_sum h_col_ub
          _ = 𝓒_U.card * (U.card - r).choose r := by
            rw [Finset.sum_const, smul_eq_mul]
      have h_c_pos : 0 < (U.card - r).choose r := by
        apply Nat.choose_pos
        have : r * 1 ≤ r * k' := Nat.mul_le_mul_left r hk'
        have : r * (k' + 1) = r * k' + r := by ring
        omega
      have h_mul_le : 𝓖_U.card * (U.card - r).choose r ≤
          (k' * 𝓒_U.card) * (U.card - r).choose r := by
        calc 𝓖_U.card * (U.card - r).choose r
          _ ≤ k' * (𝓒_U.card * (U.card - r).choose r) := by
            refine le_trans h_lb_sum ?_
            rw [h_sum_swap]
            exact Nat.mul_le_mul_left k' h_ub_sum
          _ = (k' * 𝓒_U.card) * (U.card - r).choose r := by ring
      have h_𝓖_le : 𝓖_U.card ≤ k' * 𝓒_U.card :=
        Nat.le_of_mul_le_mul_right h_mul_le h_c_pos
      change U.card.choose r ≤ (k' + 1) * 𝓒_U.card
      have : (k' + 1) * 𝓒_U.card = k' * 𝓒_U.card + 𝓒_U.card := by ring
      omega

/-- Hockey-stick identity in subtraction-free form:
`∑ j ∈ range (r + 1), (a + j).choose j = (a + 1 + r).choose r`. -/
theorem sum_choose_add_range (a r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (a + j).choose j = (a + 1 + r).choose r := by
  induction r with
  | zero => simp
  | succ r' ih =>
    rw [Finset.sum_range_succ, ih]
    have h_eq : a + 1 + (r' + 1) = (a + 1 + r') + 1 := by omega
    have h_eq2 : a + (r' + 1) = a + 1 + r' := by omega
    rw [h_eq, h_eq2, Nat.choose_succ_succ, add_comm]

/-- Subtraction-free Raney/Pascal convolution identity: for all `a, r, d : ℕ`,
`∑ j ∈ range (r + 1), (a + j).choose j * (r - j + d).choose (r - j) = (a + 1 + r + d).choose r`. -/
theorem sum_choose_add_mul_choose_sub_add (a r d : ℕ) :
    ∑ j ∈ Finset.range (r + 1), (a + j).choose j * (r - j + d).choose (r - j) =
      (a + 1 + r + d).choose r := by
  induction r generalizing d with
  | zero => simp
  | succ r' ih_r =>
    induction d with
    | zero =>
      have h_simp : ∑ j ∈ Finset.range (r' + 1 + 1),
          (a + j).choose j * (r' + 1 - j + 0).choose (r' + 1 - j) =
          ∑ j ∈ Finset.range (r' + 1 + 1), (a + j).choose j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [add_zero, Nat.choose_self, mul_one]
      rw [h_simp, sum_choose_add_range, add_zero]
    | succ d' ih_d =>
      rw [Finset.sum_range_succ]
      have h_last : (a + (r' + 1)).choose (r' + 1) * (r' + 1 - (r' + 1) + (d' + 1)).choose (r' + 1 - (r' + 1)) =
          (a + (r' + 1)).choose (r' + 1) * (r' + 1 - (r' + 1) + d').choose (r' + 1 - (r' + 1)) := by
        simp
      have h_split : ∑ x ∈ Finset.range (r' + 1),
          (a + x).choose x * (r' + 1 - x + (d' + 1)).choose (r' + 1 - x) =
          (∑ x ∈ Finset.range (r' + 1), (a + x).choose x * (r' - x + (d' + 1)).choose (r' - x)) +
          ∑ x ∈ Finset.range (r' + 1), (a + x).choose x * (r' + 1 - x + d').choose (r' + 1 - x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx_le : x ≤ r' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        have h1 : r' + 1 - x + (d' + 1) = (r' - x + (d' + 1)) + 1 := by omega
        have h2 : r' + 1 - x = (r' - x) + 1 := by omega
        have h3 : r' + 1 - x + d' = r' - x + (d' + 1) := by omega
        rw [h1, h2, Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        rw [← h2, h3, mul_add]
      rw [h_split, h_last, add_assoc]
      have h_recomb : (∑ x ∈ Finset.range (r' + 1), (a + x).choose x * (r' + 1 - x + d').choose (r' + 1 - x)) +
          (a + (r' + 1)).choose (r' + 1) * (r' + 1 - (r' + 1) + d').choose (r' + 1 - (r' + 1)) =
          ∑ x ∈ Finset.range (r' + 1 + 1), (a + x).choose x * (r' + 1 - x + d').choose (r' + 1 - x) :=
        (Finset.sum_range_succ _ (r' + 1)).symm
      rw [h_recomb, ih_r (d' + 1), ih_d]
      have h_top : a + 1 + (r' + 1) + (d' + 1) = (a + 1 + r' + (d' + 1)) + 1 := by omega
      have h_top2 : a + 1 + (r' + 1) + d' = a + 1 + r' + (d' + 1) := by omega
      rw [h_top, h_top2, Nat.choose_succ_succ]

/-- Splitting `sum_choose_add_mul_choose_sub_add` into `j = 0`, `j = 1`, `2 ≤ j < r`, and `j = r`
for `2 ≤ r`. -/
theorem choose_add_one_add_r_add_d {a r d : ℕ} (hr : 2 ≤ r) :
    (a + 1 + r + d).choose r =
      (r + d).choose r + (a + 1) * (r - 1 + d).choose (r - 1) +
      (∑ j ∈ Finset.Ico 2 r, (a + j).choose j * (r - j + d).choose (r - j)) +
      (a + r).choose r := by
  rw [← sum_choose_add_mul_choose_sub_add a r d, Finset.sum_range_succ,
    ← Finset.sum_range_add_sum_Ico _ hr]
  have h_r2 : (2 : ℕ) = 1 + 1 := rfl
  rw [h_r2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [add_zero, Nat.choose_zero_right, one_mul, tsub_zero, Nat.choose_one_right,
    tsub_self, zero_add, mul_one]

/-- Exact core decomposition of `bVal n r t`:
`bVal n r t = ((r * (s + 1) - 1).choose r - (r * (s + 1) - 1 - t).choose r) + t * (n - r * s - 1).choose (r - 1) + ∑ j ∈ Ico 2 r, bVal (r * s + j - 1) j t * (n - r * s - j).choose (r - j)`. -/
theorem bVal_eq_core_sum {n r s t : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (ht : t ≤ s)
    (hn : r * (s + 1) ≤ n) :
    bVal n r t =
      ((r * (s + 1) - 1).choose r - (r * (s + 1) - 1 - t).choose r) +
      t * (n - r * s - 1).choose (r - 1) +
      ∑ j ∈ Finset.Ico 2 r, bVal (r * s + j - 1) j t * (n - r * s - j).choose (r - j) := by
  have h_t_lt : t < r * s := by
    calc t ≤ s := ht
      _ < 2 * s := by omega
      _ ≤ r * s := Nat.mul_le_mul_right s hr
  have h_rs_r : r * (s + 1) = r * s + r := by ring
  let d : ℕ := n - r * (s + 1)
  have h1 := choose_add_one_add_r_add_d (a := r * s - 1) (r := r) (d := d) hr
  have h2 := choose_add_one_add_r_add_d (a := r * s - 1 - t) (r := r) (d := d) hr
  have hn1 : r * s - 1 + 1 + r + d = n := by omega
  have hn2 : r * s - 1 - t + 1 + r + d = n - t := by omega
  have hrd : r + d = n - r * s := by omega
  have hr1d : r - 1 + d = n - r * s - 1 := by omega
  have ha1 : r * s - 1 + 1 = r * s := by omega
  have ha2 : r * s - 1 - t + 1 = r * s - t := by omega
  have har1 : r * s - 1 + r = r * (s + 1) - 1 := by omega
  have har2 : r * s - 1 - t + r = r * (s + 1) - 1 - t := by omega
  rw [hn1, hrd, hr1d, ha1, har1] at h1
  rw [hn2, hrd, hr1d, ha2, har2] at h2
  have h_sum_diff :
      (∑ j ∈ Finset.Ico 2 r, (r * s - 1 - t + j).choose j * (r - j + d).choose (r - j)) +
      (∑ j ∈ Finset.Ico 2 r, bVal (r * s + j - 1) j t * (n - r * s - j).choose (r - j)) =
      ∑ j ∈ Finset.Ico 2 r, (r * s - 1 + j).choose j * (r - j + d).choose (r - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < r := (Finset.mem_Ico.mp hj).2
    have h_j1 : r * s - 1 + j = r * s + j - 1 := by omega
    have h_j2 : r * s - 1 - t + j = r * s + j - 1 - t := by omega
    have h_jd : r - j + d = n - r * s - j := by omega
    rw [h_j1, h_j2, h_jd]
    dsimp [bVal]
    rw [← add_mul, Nat.add_sub_of_le (Nat.choose_le_choose j (by omega))]
  have h_mid_diff :
      (r * s - t) * (n - r * s - 1).choose (r - 1) + t * (n - r * s - 1).choose (r - 1) =
      (r * s) * (n - r * s - 1).choose (r - 1) := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have h_top_le : (r * (s + 1) - 1 - t).choose r ≤ (r * (s + 1) - 1).choose r :=
    Nat.choose_le_choose r (by omega)
  change n.choose r - (n - t).choose r = _
  omega

end Erdos1020
