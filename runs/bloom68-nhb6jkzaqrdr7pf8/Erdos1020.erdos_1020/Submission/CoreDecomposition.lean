import Submission.Reductions

/-!
# Core Decomposition and Case A / Case B Reductions for Erdős Problem 1020

This file establishes the core decomposition framework on `[0, r * (s + 1) - 1)` for shifted
`r`-uniform hypergraphs with no `(s + 1)`-matching:
1. **Core Definitions**: `initFinset`, `IcoFinset`, `C_core`, `F_ext`, `B_core`.
2. **Nonempty Intersection with `[0, r * s)`**: `one_le_card_filter_lt_mul`.
3. **Core Decomposition Inequality**: `core_decomposition_le`.
4. **Case `p = 1` Link**: `no_matching_delFirst_of_B_core_one_nonempty`.
5. **True Case A (`Z_jm1 ∉ 𝓕 → 𝓕 ⊆ A_frankl`)**: `subset_A_frankl_of_Z_jm1_not_mem`.
6. **True Case B Witness Lemmas**: `isSurvB_of_mem_B_core`, `mem_C_core_of_inUpCone`, and
   `exists_mem_C_core_of_disjoint_W1`.
-/

namespace Erdos1020

variable {n : ℕ}

/- ## 1. Core Definitions and Basic Interval Lemmas -/

/-- The initial segment `[0, M)` in `Fin n`. -/
def initFinset (n M : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n ↦ v.val < M)

/-- The half-open interval `[a, b)` in `Fin n`. -/
def IcoFinset (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n ↦ a ≤ v.val ∧ v.val < b)

/-- Missing `r`-subsets of the core `[0, r * (s + 1) - 1)`. -/
def C_core {n : ℕ} (r s : ℕ) (𝓕 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((initFinset n (r * (s + 1) - 1)).powersetCard r) \ 𝓕

/-- Canonical extension of a `j`-element prefix `B` by `[r * s + j, r * s + r)`. -/
def F_ext (n r s j : ℕ) (B : Finset (Fin n)) : Finset (Fin n) :=
  B ∪ IcoFinset n (r * s + j) (r * s + r)

/-- Surviving `j`-element prefixes `B ⊆ [0, r * s + j - 1)` whose canonical extension lies in `𝓕`. -/
def B_core {n : ℕ} (r s j : ℕ) (𝓕 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  ((initFinset n (r * s + j - 1)).powersetCard j).filter (fun B ↦ F_ext n r s j B ∈ 𝓕)

@[simp]
lemma mem_initFinset {n M : ℕ} {v : Fin n} :
    v ∈ initFinset n M ↔ v.val < M := by
  simp [initFinset]

@[simp]
lemma mem_IcoFinset {n a b : ℕ} {v : Fin n} :
    v ∈ IcoFinset n a b ↔ a ≤ v.val ∧ v.val < b := by
  simp [IcoFinset]

lemma card_initFinset {n M : ℕ} (hM : M ≤ n) :
    (initFinset n M).card = M :=
  card_filter_val_lt hM

lemma initFinset_mono {n M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    initFinset n M₁ ⊆ initFinset n M₂ := by
  intro v hv
  rw [mem_initFinset] at hv ⊢
  omega

lemma card_IcoFinset {n a b : ℕ} (hb : b ≤ n) :
    (IcoFinset n a b).card = b - a := by
  by_cases hab : a ≤ b
  · have h_split := card_filter_val_lt_split (Finset.univ : Finset (Fin n)) hab
    change (initFinset n b).card = (initFinset n a).card + (IcoFinset n a b).card at h_split
    rw [card_initFinset hb, card_initFinset (hab.trans hb)] at h_split
    omega
  · have h_emp : IcoFinset n a b = ∅ := by
      rw [IcoFinset, Finset.filter_eq_empty_iff]
      intro v _
      omega
    rw [h_emp, Finset.card_empty]
    omega

lemma filter_initFinset_lt (n M ℓ : ℕ) :
    (initFinset n M).filter (fun v : Fin n ↦ v.val < ℓ) = initFinset n (min M ℓ) := by
  ext v
  simp only [Finset.mem_filter, mem_initFinset, lt_min_iff]

lemma card_filter_initFinset_lt {n M : ℕ} (hM : M ≤ n) (ℓ : ℕ) :
    ((initFinset n M).filter (fun v : Fin n ↦ v.val < ℓ)).card = min M ℓ := by
  rw [filter_initFinset_lt, card_initFinset (le_trans (min_le_left M ℓ) hM)]

lemma filter_IcoFinset_lt (n a b ℓ : ℕ) :
    (IcoFinset n a b).filter (fun v : Fin n ↦ v.val < ℓ) = IcoFinset n a (min b ℓ) := by
  ext v
  simp only [Finset.mem_filter, mem_IcoFinset, lt_min_iff, and_assoc]

lemma card_filter_IcoFinset_lt {n a b : ℕ} (hb : b ≤ n) (ℓ : ℕ) :
    ((IcoFinset n a b).filter (fun v : Fin n ↦ v.val < ℓ)).card = min b ℓ - a := by
  rw [filter_IcoFinset_lt, card_IcoFinset (le_trans (min_le_left b ℓ) hb)]

lemma disjoint_of_subset_initFinset_IcoFinset {n a b : ℕ} {X : Finset (Fin n)}
    (hX : X ⊆ initFinset n a) :
    Disjoint X (IcoFinset n a b) := by
  rw [Finset.disjoint_left]
  intro v hvX hvI
  have h1 := mem_initFinset.mp (hX hvX)
  have h2 := (mem_IcoFinset.mp hvI).1
  omega

lemma filter_lt_eq_self_of_subset_initFinset {n M ℓ : ℕ} {X : Finset (Fin n)}
    (hX : X ⊆ initFinset n M) (hM : M ≤ ℓ) :
    X.filter (fun v : Fin n ↦ v.val < ℓ) = X := by
  rw [Finset.filter_eq_self]
  intro v hv
  have hvM := mem_initFinset.mp (hX hv)
  omega

lemma card_filter_lt_le_add_sub {n a ℓ : ℕ} (X : Finset (Fin n)) (haℓ : a ≤ ℓ) (hℓn : ℓ ≤ n) :
    (X.filter (fun v : Fin n ↦ v.val < ℓ)).card ≤
      (X.filter (fun v : Fin n ↦ v.val < a)).card + (ℓ - a) := by
  rw [card_filter_val_lt_split X haℓ]
  have h_sub : X.filter (fun v : Fin n ↦ a ≤ v.val ∧ v.val < ℓ) ⊆ IcoFinset n a ℓ := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    exact mem_IcoFinset.mpr hv.2
  have h_le := Finset.card_le_card h_sub
  rw [card_IcoFinset hℓn] at h_le
  omega

lemma card_F_ext {n r s j : ℕ} (hj : j ≤ r) (hn : r * (s + 1) ≤ n) {B : Finset (Fin n)}
    (hB_sub : B ⊆ initFinset n (r * s + j)) (hB_card : B.card = j) :
    (F_ext n r s j B).card = r := by
  unfold F_ext
  have h_disj := disjoint_of_subset_initFinset_IcoFinset hB_sub (b := r * s + r)
  have h_rn : r * s + r ≤ n := by nlinarith
  rw [Finset.card_union_of_disjoint h_disj, hB_card, card_IcoFinset h_rn]
  omega

lemma card_filter_F_ext_lt {n r s j : ℕ} (hn : r * (s + 1) ≤ n) {B : Finset (Fin n)}
    (hB_sub : B ⊆ initFinset n (r * s + j)) (ℓ : ℕ) :
    ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      (B.filter (fun v : Fin n ↦ v.val < ℓ)).card + (min (r * s + r) ℓ - (r * s + j)) := by
  unfold F_ext
  have h_disj := (disjoint_of_subset_initFinset_IcoFinset hB_sub (b := r * s + r)).mono
    (Finset.filter_subset (fun v : Fin n ↦ v.val < ℓ) B)
    (Finset.filter_subset (fun v : Fin n ↦ v.val < ℓ) _)
  have h_rn : r * s + r ≤ n := by nlinarith
  rw [Finset.filter_union, Finset.card_union_of_disjoint h_disj, card_filter_IcoFinset_lt h_rn]

lemma false_of_mem_of_pairwiseDisjoint {n r k : ℕ} (hr : 1 ≤ r)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (E : Fin k → Finset (Fin n)) (hE : ∀ t, E t ∈ 𝓕)
    (hDisj : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (E t₁) (E t₂)) : False := by
  have h_inj : Function.Injective E := by
    intro a b hab_eq
    by_contra hab_ne
    have h_d : Disjoint (E a) (E a) := hab_eq ▸ hDisj a b hab_ne
    have h_emp : E a = ∅ := disjoint_self.mp h_d
    have h_card : (E a).card = r := (Finset.mem_powersetCard.mp (h𝓕 (hE a))).2
    rw [h_emp, Finset.card_empty] at h_card
    omega
  refine hM ⟨Finset.univ.image E, ?_, ?_, ?_⟩
  · intro A hA
    rcases Finset.mem_image.mp hA with ⟨t, -, rfl⟩
    exact hE t
  · rw [Finset.card_image_of_injective _ h_inj, Finset.card_fin]
  · rintro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
    rcases hA with ⟨a, rfl⟩
    rcases hB with ⟨b, rfl⟩
    exact hDisj a b (fun h ↦ hAB (h ▸ rfl))

/- ## 2. Nonempty Intersection with `[0, r * s)` -/

/-- In a shifted `r`-uniform family `𝓕` with no `(s + 1)`-matching (for `r * (s + 1) ≤ n`),
every edge `F ∈ 𝓕` has at least one vertex in `[0, r * s)`. -/
theorem one_le_card_filter_lt_mul {n r s : ℕ} (hr : 1 ≤ r) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    {F : Finset (Fin n)} (hF : F ∈ 𝓕) :
    1 ≤ (F.filter (fun v : Fin n ↦ v.val < r * s)).card := by
  by_contra h_lt
  have h_zero : (F.filter (fun v : Fin n ↦ v.val < r * s)).card = 0 := by omega
  have hF_card : F.card = r := (Finset.mem_powersetCard.mp (h𝓕 hF)).2
  have hF_le_zero : ∀ ℓ ≤ r * s, (F.filter (fun v : Fin n ↦ v.val < ℓ)).card = 0 := by
    intro ℓ hℓ
    have h_sub : F.filter (fun v : Fin n ↦ v.val < ℓ) ⊆
        F.filter (fun v : Fin n ↦ v.val < r * s) := by
      intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, by omega⟩
    have h_le := Finset.card_le_card h_sub
    omega
  let E : Fin (s + 1) → Finset (Fin n) := fun t ↦ IcoFinset n (t.val * r) ((t.val + 1) * r)
  have hE_bound : ∀ t : Fin (s + 1), (t.val + 1) * r ≤ n := by
    intro t
    have ht : t.val + 1 ≤ s + 1 := Nat.succ_le_of_lt t.isLt
    calc (t.val + 1) * r ≤ (s + 1) * r := Nat.mul_le_mul_right r ht
      _ = r * (s + 1) := mul_comm _ _
      _ ≤ n := hn
  have hE_mem : ∀ t : Fin (s + 1), E t ∈ 𝓕 := by
    intro t
    have h_step_r : (t.val + 1) * r = t.val * r + r := by ring
    apply mem_of_prefixDom hShift hF
    · dsimp [E]
      rw [card_IcoFinset (hE_bound t), hF_card]
      omega
    · intro ℓ
      dsimp [E]
      rw [card_filter_IcoFinset_lt (hE_bound t)]
      have hF_le_r : (F.filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ r := by
        rw [← hF_card]
        exact Finset.card_filter_le F _
      by_cases ht : t.val < s
      · have htr : (t.val + 1) * r ≤ r * s := by
          calc (t.val + 1) * r ≤ s * r := Nat.mul_le_mul_right r ht
            _ = r * s := mul_comm _ _
        by_cases hℓ : ℓ ≤ r * s
        · rw [hF_le_zero ℓ hℓ]
          omega
        · omega
      · have hts : t.val = s := by omega
        have h_start : t.val * r = r * s := by rw [hts, mul_comm]
        have h_end : (t.val + 1) * r = r * (s + 1) := by rw [hts, mul_comm]
        have h_rsr : r * (s + 1) = r * s + r := by ring
        rw [h_start, h_end]
        by_cases hℓ1 : ℓ ≤ r * s
        · rw [hF_le_zero ℓ hℓ1]
          omega
        · by_cases hℓ2 : ℓ ≤ r * (s + 1)
          · have h_step := card_filter_lt_le_add_sub F (by omega : r * s ≤ ℓ) (by omega)
            rw [h_zero] at h_step
            omega
          · omega
  have hE_disj : ∀ t₁ t₂ : Fin (s + 1), t₁ ≠ t₂ → Disjoint (E t₁) (E t₂) := by
    intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [E, mem_IcoFinset] at hv₁ hv₂
    have h_ne_val : t₁.val ≠ t₂.val := Fin.val_ne_of_ne hne
    rcases lt_or_gt_of_ne h_ne_val with hlt | hgt
    · have : (t₁.val + 1) * r ≤ t₂.val * r := Nat.mul_le_mul_right r hlt
      omega
    · have : (t₂.val + 1) * r ≤ t₁.val * r := Nat.mul_le_mul_right r hgt
      omega
  exact false_of_mem_of_pairwiseDisjoint hr h𝓕 hM E hE_mem hE_disj

/- ## 3. Core Decomposition Inequality -/

lemma exists_crossing_index {c : ℕ → ℕ} {r : ℕ} (hr : 2 ≤ r)
    (h1 : 1 ≤ c 1) (hr_lt : c r < r)
    (hmono : ∀ j, 1 ≤ j → c j ≤ c (j + 1))
    (hstep : ∀ j, 1 ≤ j → c (j + 1) ≤ c j + 1) :
    ∃ j ∈ Finset.Ico 1 r, c j = j ∧ c (j + 1) = j := by
  have h_ind : ∀ k : ℕ, 1 ≤ k → k ≤ c k ∨ ∃ j ∈ Finset.Ico 1 k, c j = j ∧ c (j + 1) = j := by
    intro k
    induction k with
    | zero =>
      intro h
      omega
    | succ k ih =>
      intro hk1
      by_cases hk0 : k = 0
      · subst hk0
        exact Or.inl h1
      · rcases ih (by omega) with h_ge | ⟨j, hj_mem, hj1, hj2⟩
        · by_cases h_next : k + 1 ≤ c (k + 1)
          · exact Or.inl h_next
          · have h_m := hmono k (by omega)
            have h_s := hstep k (by omega)
            exact Or.inr ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
        · rw [Finset.mem_Ico] at hj_mem
          exact Or.inr ⟨j, Finset.mem_Ico.mpr ⟨hj_mem.1, by omega⟩, hj1, hj2⟩
  rcases h_ind r (by omega) with h_ge | h_ex
  · omega
  · exact h_ex

/-- The Core Decomposition Inequality bounding `𝓕.card + (C_core r s 𝓕).card` by the core size
plus the extensions of surviving prefix sets `B_core r s j 𝓕`. -/
theorem core_decomposition_le {n r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : r * (s + 1) ≤ n)
    (𝓕 : Finset (Finset (Fin n))) (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card + (C_core r s 𝓕).card ≤
      (r * (s + 1) - 1).choose r +
      ∑ j ∈ Finset.Ico 1 r, (B_core r s j 𝓕).card * (n - r * s - j).choose (r - j) := by
  have _ := hs
  let P_core : Finset (Finset (Fin n)) := (initFinset n (r * (s + 1) - 1)).powersetCard r
  let 𝓕_in : Finset (Finset (Fin n)) := 𝓕.filter (fun F ↦ F ∈ P_core)
  let 𝓕_out : Finset (Finset (Fin n)) := 𝓕.filter (fun F ↦ F ∉ P_core)
  have h_split_𝓕 : 𝓕.card = 𝓕_in.card + 𝓕_out.card :=
    (Finset.card_filter_add_card_filter_not (fun F ↦ F ∈ P_core)).symm
  have h_in_union : 𝓕_in ∪ C_core r s 𝓕 = P_core := by
    ext F
    simp only [𝓕_in, C_core, P_core, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    by_cases hF : F ∈ 𝓕 <;> simp [hF]
  have h_in_disj : Disjoint 𝓕_in (C_core r s 𝓕) := by
    rw [Finset.disjoint_left]
    intro F hF1 hF2
    simp only [𝓕_in, Finset.mem_filter] at hF1
    simp only [C_core, Finset.mem_sdiff] at hF2
    exact hF2.2 hF1.1
  have h_core_card : 𝓕_in.card + (C_core r s 𝓕).card = (r * (s + 1) - 1).choose r := by
    rw [← Finset.card_union_of_disjoint h_in_disj, h_in_union]
    dsimp [P_core]
    rw [Finset.card_powersetCard, card_initFinset (by omega)]
  let S : ℕ → Finset (Finset (Fin n)) := fun j ↦
    (B_core r s j 𝓕 ×ˢ (IcoFinset n (r * s + j) n).powersetCard (r - j)).image
      (fun p ↦ p.1 ∪ p.2)
  have h_out_sub : 𝓕_out ⊆ (Finset.Ico 1 r).biUnion S := by
    intro F hF_out
    simp only [𝓕_out, P_core, Finset.mem_filter, Finset.mem_powersetCard] at hF_out
    rcases hF_out with ⟨hF, hF_not_core⟩
    have hF_card : F.card = r := (Finset.mem_powersetCard.mp (h𝓕 hF)).2
    have hF_not_sub : ¬ F ⊆ initFinset n (r * (s + 1) - 1) :=
      fun h_sub ↦ hF_not_core ⟨h_sub, hF_card⟩
    let c : ℕ → ℕ := fun j ↦ (F.filter (fun v : Fin n ↦ v.val < r * s + j - 1)).card
    have hc1 : 1 ≤ c 1 := by
      dsimp [c]
      exact one_le_card_filter_lt_mul (by omega) hn h𝓕 hShift hM hF
    have hcr : c r < r := by
      dsimp [c]
      have h_eq : r * s + r - 1 = r * (s + 1) - 1 := by
        have : r * (s + 1) = r * s + r := by ring
        omega
      simp only [h_eq]
      by_contra h_ge
      have h_eq_F : F.filter (fun v : Fin n ↦ v.val < r * (s + 1) - 1) = F :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
      apply hF_not_sub
      intro v hv
      rw [← h_eq_F, Finset.mem_filter] at hv
      exact mem_initFinset.mpr hv.2
    have hc_mono : ∀ j, 1 ≤ j → c j ≤ c (j + 1) := by
      intro j _
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, by omega⟩
    have hc_step : ∀ j, 1 ≤ j → c (j + 1) ≤ c j + 1 := by
      intro j hj
      dsimp [c]
      have h_f_eq : F.filter (fun v : Fin n ↦ v.val < r * s + j) =
          F.filter (fun v : Fin n ↦ v.val < (r * s + j - 1) + 1) := by
        ext v
        simp only [Finset.mem_filter]
        exact and_congr_right fun _ ↦ by omega
      rw [h_f_eq, card_filter_val_lt_succ, card_filter_val_eq]
      split_ifs <;> omega
    rcases exists_crossing_index hr hc1 hcr hc_mono hc_step with ⟨j, hj_mem, hcj, hcj1⟩
    have hj_bounds : 1 ≤ j ∧ j < r := Finset.mem_Ico.mp hj_mem
    have hcj1' : (F.filter (fun v : Fin n ↦ v.val < r * s + j)).card = j := hcj1
    let B : Finset (Fin n) := F.filter (fun v : Fin n ↦ v.val < r * s + j - 1)
    let D : Finset (Fin n) := F.filter (fun v : Fin n ↦ r * s + j ≤ v.val)
    have hB_card : B.card = j := hcj
    have hB_eq_lt : B = F.filter (fun v : Fin n ↦ v.val < r * s + j) := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        simp only [B, Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, by omega⟩
      · rw [hB_card, hcj1']
    have hBD_union : B ∪ D = F := by
      rw [hB_eq_lt]
      ext v
      simp only [D, Finset.mem_union, Finset.mem_filter]
      by_cases hv : v ∈ F <;> simp [hv]
      omega
    have hBD_disj : Disjoint B D := by
      rw [hB_eq_lt, Finset.disjoint_filter]
      intro v _ h1 h2
      omega
    have hD_card : D.card = r - j := by
      have h_u := Finset.card_union_of_disjoint hBD_disj
      rw [hBD_union, hF_card, hB_card] at h_u
      omega
    have hB_sub_m1 : B ⊆ initFinset n (r * s + j - 1) := by
      intro v hv
      simp only [B, Finset.mem_filter] at hv
      exact mem_initFinset.mpr hv.2
    have hB_sub_j : B ⊆ initFinset n (r * s + j) :=
      hB_sub_m1.trans (initFinset_mono (by omega))
    have hF_ext_mem : F_ext n r s j B ∈ 𝓕 := by
      apply mem_of_prefixDom hShift hF
      · rw [card_F_ext (by omega) hn hB_sub_j hB_card, hF_card]
      · intro ℓ
        rw [card_filter_F_ext_lt hn hB_sub_j]
        by_cases hℓ1 : ℓ ≤ r * s + j
        · have h_eq_B : B.filter (fun v : Fin n ↦ v.val < ℓ) =
              F.filter (fun v : Fin n ↦ v.val < ℓ) := by
            rw [hB_eq_lt, Finset.filter_filter]
            congr 1
            ext v
            simp only [and_iff_right_iff_imp]
            omega
          rw [h_eq_B]
          omega
        · have hB_all : (B.filter (fun v : Fin n ↦ v.val < ℓ)).card = j := by
            rw [filter_lt_eq_self_of_subset_initFinset hB_sub_j (by omega), hB_card]
          rw [hB_all]
          by_cases hℓ2 : ℓ ≤ r * s + r
          · have h_step := card_filter_lt_le_add_sub F (by omega : r * s + j ≤ ℓ) (by nlinarith)
            rw [hcj1'] at h_step
            omega
          · have h_le_r : (F.filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ r := by
              rw [← hF_card]
              exact Finset.card_filter_le F _
            omega
    have hB_core : B ∈ B_core r s j 𝓕 := by
      simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨hB_sub_m1, hB_card⟩, hF_ext_mem⟩
    have hD_pow : D ∈ (IcoFinset n (r * s + j) n).powersetCard (r - j) := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, hD_card⟩
      intro v hv
      simp only [D, Finset.mem_filter] at hv
      exact mem_IcoFinset.mpr ⟨hv.2, v.isLt⟩
    rw [Finset.mem_biUnion]
    refine ⟨j, hj_mem, ?_⟩
    simp only [S, Finset.mem_image, Finset.mem_product]
    exact ⟨(B, D), ⟨hB_core, hD_pow⟩, hBD_union⟩
  have h_out_le : 𝓕_out.card ≤
      ∑ j ∈ Finset.Ico 1 r, (B_core r s j 𝓕).card * (n - r * s - j).choose (r - j) := by
    calc 𝓕_out.card
      _ ≤ ((Finset.Ico 1 r).biUnion S).card := Finset.card_le_card h_out_sub
      _ ≤ ∑ j ∈ Finset.Ico 1 r, (S j).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Ico 1 r,
            (B_core r s j 𝓕).card * (n - r * s - j).choose (r - j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_bounds : 1 ≤ j ∧ j < r := Finset.mem_Ico.mp hj
        calc (S j).card
          _ ≤ (B_core r s j 𝓕 ×ˢ (IcoFinset n (r * s + j) n).powersetCard (r - j)).card :=
            Finset.card_image_le
          _ = (B_core r s j 𝓕).card *
              ((IcoFinset n (r * s + j) n).powersetCard (r - j)).card :=
            Finset.card_product _ _
          _ = (B_core r s j 𝓕).card * (n - r * s - j).choose (r - j) := by
            rw [Finset.card_powersetCard, card_IcoFinset le_rfl]
            have h_sub_eq : n - (r * s + j) = n - r * s - j := by omega
            rw [h_sub_eq]
  omega

/- ## 4. Case `p = 1` Link (`B_core r s 1 𝓕 ≠ ∅ → delFirst 𝓕` has no `s`-matching) -/

/-- If `B_core r s 1 𝓕` is nonempty, then `delFirst 𝓕` has no `s`-matching. -/
theorem no_matching_delFirst_of_B_core_one_nonempty {n r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hn : r * (s + 1) ≤ n) {𝓕 : Finset (Finset (Fin n))}
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hB1 : (B_core r s 1 𝓕).Nonempty) :
    ¬ ∃ M ⊆ delFirst 𝓕, M.card = s ∧ (M : Set (Finset (Fin (n - 1)))).PairwiseDisjoint id := by
  have _ := hs
  have hn0 : 0 < n := by nlinarith
  rcases hB1 with ⟨B, hB⟩
  simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at hB
  rcases hB with ⟨⟨hB_sub, hB_card⟩, hF_ext_B⟩
  have hB_sub1 : B ⊆ initFinset n (r * s + 1) :=
    hB_sub.trans (initFinset_mono (by omega))
  let F₀ : Finset (Fin n) := F_ext n r s 1 {firstV hn0}
  have h_first_sub : ({firstV hn0} : Finset (Fin n)) ⊆ initFinset n (r * s + 1) := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    rw [mem_initFinset, val_firstV]
    omega
  have hF₀_mem : F₀ ∈ 𝓕 := by
    apply mem_of_prefixDom hShift hF_ext_B
    · dsimp [F₀]
      rw [card_F_ext (by omega) hn h_first_sub (Finset.card_singleton _),
        card_F_ext (by omega) hn hB_sub1 hB_card]
    · intro ℓ
      dsimp [F₀]
      rw [card_filter_F_ext_lt hn h_first_sub, card_filter_F_ext_lt hn hB_sub1]
      have hB_le_1 : (B.filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ 1 := by
        rw [← hB_card]
        exact Finset.card_filter_le B _
      by_cases hℓ0 : ℓ = 0
      · subst hℓ0
        simp
      · have h_first_in :
            (({firstV hn0} : Finset (Fin n)).filter (fun v : Fin n ↦ v.val < ℓ)).card = 1 := by
          rw [Finset.filter_eq_self.mpr, Finset.card_singleton]
          intro v hv
          rw [Finset.mem_singleton] at hv
          subst hv
          rw [val_firstV]
          omega
        omega
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  let e : M ≃ Fin s := M.equivFinOfCardEq hM_card
  let A : Fin s → Finset (Fin (n - 1)) := fun i ↦ (e.symm i).val
  let F : Fin (s + 1) → Finset (Fin n) := Fin.cons F₀ (fun i : Fin s ↦ (A i).map embTail)
  have hF_all : ∀ t : Fin (s + 1), F t ∈ 𝓕 := by
    intro t
    refine Fin.cases ?_ ?_ t
    · exact hF₀_mem
    · intro i
      dsimp [F]
      exact mem_delFirst.mp (hM_sub (e.symm i).prop)
  rcases shifted_matching_prefix_bound (by omega : 0 < r) 𝓕 h𝓕 hShift hM F hF_all
    with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  rw [Fin.sum_univ_succ] at hℓ_lt
  dsimp [F] at hℓ_lt
  let G : Fin s → Finset (Fin n) := fun i ↦ ((A i).map embTail).filter (fun v : Fin n ↦ v.val < ℓ)
  have hG_disj : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint G := by
    intro i₁ _ i₂ _ hi
    have hA_ne : A i₁ ≠ A i₂ := fun h_eq ↦ hi (e.symm.injective (Subtype.ext h_eq))
    have h_disj_A : Disjoint (A i₁) (A i₂) := hM_disj (e.symm i₁).prop (e.symm i₂).prop hA_ne
    have h_disj_map : Disjoint ((A i₁).map embTail) ((A i₂).map embTail) := by
      rw [Finset.disjoint_left]
      rintro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨v₂, hv₂, h_eq⟩
      rcases embTail.injective h_eq with rfl
      exact Finset.disjoint_left.mp h_disj_A hv₁ hv₂
    exact h_disj_map.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h_sum_G_eq : ∑ i : Fin s, (G i).card = (Finset.univ.biUnion G).card :=
    (Finset.card_biUnion hG_disj).symm
  have h_biUnion_sub : Finset.univ.biUnion G ⊆ IcoFinset n 1 ℓ := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, -, hvi⟩
    simp only [G, Finset.mem_filter, Finset.mem_map] at hvi
    rcases hvi with ⟨⟨u, -, rfl⟩, huℓ⟩
    rw [mem_IcoFinset, val_embTail]
    exact ⟨by omega, huℓ⟩
  have h_sum_le_ℓ1 : ∑ i : Fin s, (G i).card ≤ ℓ - 1 := by
    rw [h_sum_G_eq]
    calc (Finset.univ.biUnion G).card
      _ ≤ (IcoFinset n 1 ℓ).card := Finset.card_le_card h_biUnion_sub
      _ = ℓ - 1 := card_IcoFinset (by omega)
  have h_sum_le_rs : ∑ i : Fin s, (G i).card ≤ r * s := by
    have h_le : ∑ i : Fin s, (G i).card ≤ ∑ _ : Fin s, r := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hAi_mem : (A i).map embTail ∈ 𝓕 := mem_delFirst.mp (hM_sub (e.symm i).prop)
      have hAi_card : ((A i).map embTail).card = r :=
        (Finset.mem_powersetCard.mp (h𝓕 hAi_mem)).2
      rw [← hAi_card]
      exact Finset.card_filter_le _ _
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm] at h_le
    exact h_le
  have hF₀_filter : (F₀.filter (fun v : Fin n ↦ v.val < ℓ)).card =
      (({firstV hn0} : Finset (Fin n)).filter (fun v : Fin n ↦ v.val < ℓ)).card +
      (min (r * s + r) ℓ - (r * s + 1)) :=
    card_filter_F_ext_lt hn h_first_sub ℓ
  change ℓ < (F₀.filter (fun v : Fin n ↦ v.val < ℓ)).card + ∑ i : Fin s, (G i).card at hℓ_lt
  rw [hF₀_filter] at hℓ_lt
  have h_rsr : r * (s + 1) = r * s + r := by ring
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    simp at hℓ_lt
    omega
  · have h_first_le :
        (({firstV hn0} : Finset (Fin n)).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ 1 := by
      rw [← Finset.card_singleton (firstV hn0)]
      exact Finset.card_filter_le _ _
    omega

/- ## 5. True Case A (`Z_jm1 ∉ 𝓕 → 𝓕 ⊆ A_frankl`) -/

/-- The critical barrier edge `[0, j - 1) ∪ [(s + 1) * j - 1, j * s + r)`. -/
def Z_jm1 (n r s j : ℕ) : Finset (Fin n) :=
  initFinset n (j - 1) ∪ IcoFinset n ((s + 1) * j - 1) (j * s + r)

/-- The Frankl cone `A_frankl`: `r`-edges having at least `j` vertices in `[0, (s + 1) * j - 1)`. -/
def A_frankl (n r s j : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard r).filter (fun F ↦
    j ≤ (F.filter (fun v : Fin n ↦ v.val < (s + 1) * j - 1)).card)

lemma card_Z_jm1 {n r s j : ℕ} (hs : 1 ≤ s) (hj : 1 ≤ j ∧ j < r) (hn : r * (s + 1) ≤ n) :
    (Z_jm1 n r s j).card = r := by
  unfold Z_jm1
  have h_mul : (s + 1) * j = j * s + j := by ring
  have h_js : 1 ≤ j * s := Nat.mul_pos hj.1 hs
  have h_le1 : j - 1 ≤ (s + 1) * j - 1 := by omega
  have h_le2 : (s + 1) * j - 1 ≤ j * s + r := by omega
  have h_le3 : j * s + r ≤ n := by nlinarith
  have h_disj := disjoint_of_subset_initFinset_IcoFinset
    (initFinset_mono (n := n) h_le1) (b := j * s + r)
  rw [Finset.card_union_of_disjoint h_disj, card_initFinset (by omega), card_IcoFinset h_le3]
  omega

lemma card_filter_Z_jm1_lt {n r s j : ℕ} (hs : 1 ≤ s) (hj : 1 ≤ j ∧ j < r)
    (hn : r * (s + 1) ≤ n) (ℓ : ℕ) :
    ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      min (j - 1) ℓ + (min (j * s + r) ℓ - ((s + 1) * j - 1)) := by
  unfold Z_jm1
  have h_mul : (s + 1) * j = j * s + j := by ring
  have h_js : 1 ≤ j * s := Nat.mul_pos hj.1 hs
  have h_le1 : j - 1 ≤ (s + 1) * j - 1 := by omega
  have h_le3 : j * s + r ≤ n := by nlinarith
  have h_disj := (disjoint_of_subset_initFinset_IcoFinset
    (initFinset_mono (n := n) h_le1) (b := j * s + r)).mono
    (Finset.filter_subset (fun v : Fin n ↦ v.val < ℓ) _)
    (Finset.filter_subset (fun v : Fin n ↦ v.val < ℓ) _)
  rw [Finset.filter_union, Finset.card_union_of_disjoint h_disj,
    card_filter_initFinset_lt (by omega), card_filter_IcoFinset_lt h_le3]

/-- True Case A: If `Z_jm1 n r s j ∉ 𝓕`, then `𝓕 ⊆ A_frankl n r s j`. -/
theorem subset_A_frankl_of_Z_jm1_not_mem {n r s j : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (hn : r * (s + 1) ≤ n) {𝓕 : Finset (Finset (Fin n))}
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) (hShift : IsShifted 𝓕)
    (hZ : Z_jm1 n r s j ∉ 𝓕) :
    𝓕 ⊆ A_frankl n r s j := by
  have _ := hr
  intro F hF
  have hF_pow := h𝓕 hF
  have hF_card : F.card = r := (Finset.mem_powersetCard.mp hF_pow).2
  simp only [A_frankl, Finset.mem_filter]
  refine ⟨hF_pow, ?_⟩
  by_contra h_lt
  have h_le_jm1 : (F.filter (fun v : Fin n ↦ v.val < (s + 1) * j - 1)).card ≤ j - 1 := by omega
  apply hZ
  apply mem_of_prefixDom hShift hF
  · rw [card_Z_jm1 hs hj hn, hF_card]
  · intro ℓ
    rw [card_filter_Z_jm1_lt hs hj hn]
    have h_mul : (s + 1) * j = j * s + j := by ring
    have h_js : 1 ≤ j * s := Nat.mul_pos hj.1 hs
    have h_le1 : j - 1 ≤ (s + 1) * j - 1 := by omega
    have h_le3 : j * s + r ≤ n := by nlinarith
    by_cases hℓ1 : ℓ ≤ j - 1
    · have h_sub : F.filter (fun v : Fin n ↦ v.val < ℓ) ⊆ initFinset n ℓ := by
        intro v hv
        exact mem_initFinset.mpr (Finset.mem_filter.mp hv).2
      have h_le := Finset.card_le_card h_sub
      rw [card_initFinset (by omega)] at h_le
      omega
    · by_cases hℓ2 : ℓ ≤ (s + 1) * j - 1
      · have h_sub : F.filter (fun v : Fin n ↦ v.val < ℓ) ⊆
            F.filter (fun v : Fin n ↦ v.val < (s + 1) * j - 1) := by
          intro v hv
          simp only [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, by omega⟩
        have h_le := Finset.card_le_card h_sub
        omega
      · by_cases hℓ3 : ℓ ≤ j * s + r
        · have h_step := card_filter_lt_le_add_sub F
            (by omega : (s + 1) * j - 1 ≤ ℓ) (by omega)
          omega
        · have h_le_r : (F.filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ r := by
            rw [← hF_card]
            exact Finset.card_filter_le F _
          omega

/- ## 6. True Case B Witness Lemmas (`IsSurvB`, `InUpCone`, and `W1`) -/

/-- The surviving prefix condition on `B` when `Z_jm1 n r s j ∈ 𝓕`. -/
def IsSurvB {n : ℕ} (r s j : ℕ) (B : Finset (Fin n)) : Prop :=
  ∃ ℓ : ℕ, ℓ ≤ r * s + j ∧
    ℓ < ((Z_jm1 n r s j).filter (fun v ↦ v.val < ℓ)).card +
      s * (B.filter (fun v ↦ v.val < ℓ)).card

/-- The upward-cone condition on `E` relative to `B` at parameter `t`. -/
def InUpCone {n : ℕ} (r s j t : ℕ) (B E : Finset (Fin n)) : Prop :=
  ∀ ℓ : ℕ, ℓ ≤ r * s + j →
    (s + 1 - t) * (E.filter (fun v ↦ v.val < ℓ)).card +
      t * (B.filter (fun v ↦ v.val < ℓ)).card ≤ ℓ

lemma sum_fin_ite_lt {N k : ℕ} (hk : k ≤ N) (a b : ℕ) :
    (∑ i : Fin N, if i.val < k then a else b) = k * a + (N - k) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    card_filter_val_lt hk]
  have h_ge : (Finset.univ.filter (fun x : Fin N ↦ ¬ x.val < k)).card = N - k := by
    have h_eq : Finset.univ.filter (fun x : Fin N ↦ ¬ x.val < k) =
        Finset.univ.filter (fun x : Fin N ↦ k ≤ x.val) := by
      ext x
      simp
    rw [h_eq, card_filter_val_ge hk]
  rw [h_ge]

/-- If `Z_jm1 n r s j ∈ 𝓕` and `B ∈ B_core r s j 𝓕`, then `IsSurvB r s j B` holds. -/
theorem isSurvB_of_mem_B_core {n r s j : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (hn : r * (s + 1) ≤ n) {𝓕 : Finset (Finset (Fin n))}
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hZ : Z_jm1 n r s j ∈ 𝓕) {B : Finset (Fin n)} (hB : B ∈ B_core r s j 𝓕) :
    IsSurvB r s j B := by
  simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at hB
  rcases hB with ⟨⟨hB_sub_m1, hB_card⟩, hF_ext_B⟩
  have hB_sub_j : B ⊆ initFinset n (r * s + j) :=
    hB_sub_m1.trans (initFinset_mono (by omega))
  let F : Fin (s + 1) → Finset (Fin n) :=
    fun i ↦ if i.val < 1 then Z_jm1 n r s j else F_ext n r s j B
  have hF_all : ∀ i : Fin (s + 1), F i ∈ 𝓕 := by
    intro i
    dsimp [F]
    split_ifs
    · exact hZ
    · exact hF_ext_B
  rcases shifted_matching_prefix_bound (by omega : 0 < r) 𝓕 h𝓕 hShift hM F hF_all
    with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  have h_sum_eq : ∑ i : Fin (s + 1), ((F i).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card +
      s * ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card := by
    have h_ite : (∑ i : Fin (s + 1), ((F i).filter (fun v : Fin n ↦ v.val < ℓ)).card) =
        ∑ i : Fin (s + 1), (if i.val < 1 then
          ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card
        else
          ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [F]
      split_ifs <;> rfl
    rw [h_ite, sum_fin_ite_lt (by omega : 1 ≤ s + 1), one_mul, Nat.add_sub_cancel]
  rw [h_sum_eq] at hℓ_lt
  by_cases hℓ_le : ℓ ≤ r * s + j
  · refine ⟨ℓ, hℓ_le, ?_⟩
    rw [card_filter_F_ext_lt hn hB_sub_j] at hℓ_lt
    have h_min_zero : min (r * s + r) ℓ - (r * s + j) = 0 := by omega
    rw [h_min_zero, add_zero] at hℓ_lt
    exact hℓ_lt
  · exfalso
    have hZ_le_r : ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ r := by
      calc ((Z_jm1 n r s j).filter (fun v : Fin n ↦ v.val < ℓ)).card
        _ ≤ (Z_jm1 n r s j).card := Finset.card_filter_le _ _
        _ = r := card_Z_jm1 hs hj hn
    have h_rsr : r * (s + 1) = r * s + r := by ring
    have hF_ext_eq : ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        ℓ - r * s := by
      rw [card_filter_F_ext_lt hn hB_sub_j,
        filter_lt_eq_self_of_subset_initFinset hB_sub_j (by omega), hB_card]
      omega
    rw [hF_ext_eq] at hℓ_lt
    let d : ℕ := ℓ - r * s
    let r' : ℕ := r - d
    have hr_eq : r = r' + d := by omega
    have hℓ_eq : ℓ = r * s + d := by omega
    rw [hr_eq] at hℓ_eq
    have h_alg : r + s * d ≤ ℓ := by nlinarith
    exact not_le_of_gt hℓ_lt (le_trans (Nat.add_le_add_right hZ_le_r _) h_alg)

/-- If `B ∈ B_core r s j 𝓕`, `1 ≤ t ≤ s`, `E ∈ (initFinset n (r * (s + 1) - 1)).powersetCard r`,
and `InUpCone r s j t B E`, then `E ∈ C_core r s 𝓕`. -/
theorem mem_C_core_of_inUpCone {n r s j t : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (ht : 1 ≤ t ∧ t ≤ s) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    {B E : Finset (Fin n)} (hB : B ∈ B_core r s j 𝓕)
    (hE : E ∈ (initFinset n (r * (s + 1) - 1)).powersetCard r)
    (hCone : InUpCone r s j t B E) :
    E ∈ C_core r s 𝓕 := by
  have _ := hs
  rw [C_core, Finset.mem_sdiff]
  refine ⟨hE, ?_⟩
  intro hE_mem
  simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at hB
  rcases hB with ⟨⟨hB_sub_m1, hB_card⟩, hF_ext_B⟩
  have hB_sub_j : B ⊆ initFinset n (r * s + j) :=
    hB_sub_m1.trans (initFinset_mono (by omega))
  have hE_card : E.card = r := (Finset.mem_powersetCard.mp hE).2
  let F : Fin (s + 1) → Finset (Fin n) :=
    fun i ↦ if i.val < s + 1 - t then E else F_ext n r s j B
  have hF_all : ∀ i : Fin (s + 1), F i ∈ 𝓕 := by
    intro i
    dsimp [F]
    split_ifs
    · exact hE_mem
    · exact hF_ext_B
  rcases shifted_matching_prefix_bound (by omega : 0 < r) 𝓕 h𝓕 hShift hM F hF_all
    with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  have h_sum_eq : ∑ i : Fin (s + 1), ((F i).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      (s + 1 - t) * (E.filter (fun v : Fin n ↦ v.val < ℓ)).card +
      t * ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card := by
    have h_ite : (∑ i : Fin (s + 1), ((F i).filter (fun v : Fin n ↦ v.val < ℓ)).card) =
        ∑ i : Fin (s + 1), (if i.val < s + 1 - t then
          (E.filter (fun v : Fin n ↦ v.val < ℓ)).card
        else
          ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [F]
      split_ifs <;> rfl
    rw [h_ite, sum_fin_ite_lt (by omega : s + 1 - t ≤ s + 1)]
    have h_sub_t : s + 1 - (s + 1 - t) = t := by omega
    rw [h_sub_t]
  rw [h_sum_eq] at hℓ_lt
  by_cases hℓ_le : ℓ ≤ r * s + j
  · rw [card_filter_F_ext_lt hn hB_sub_j] at hℓ_lt
    have h_min_zero : min (r * s + r) ℓ - (r * s + j) = 0 := by omega
    rw [h_min_zero, add_zero] at hℓ_lt
    have h_cone := hCone ℓ hℓ_le
    omega
  · have hE_le_r : (E.filter (fun v : Fin n ↦ v.val < ℓ)).card ≤ r := by
      rw [← hE_card]
      exact Finset.card_filter_le E (fun v : Fin n ↦ v.val < ℓ)
    have h_rsr : r * (s + 1) = r * s + r := by ring
    have hF_ext_eq : ((F_ext n r s j B).filter (fun v : Fin n ↦ v.val < ℓ)).card =
        ℓ - r * s := by
      rw [card_filter_F_ext_lt hn hB_sub_j,
        filter_lt_eq_self_of_subset_initFinset hB_sub_j (by omega), hB_card]
      omega
    rw [hF_ext_eq] at hℓ_lt
    have h_E_mul : (s + 1 - t) * (E.filter (fun v : Fin n ↦ v.val < ℓ)).card ≤
        (s + 1 - t) * r := Nat.mul_le_mul_left _ hE_le_r
    let d : ℕ := ℓ - r * s
    let r' : ℕ := r - d
    let s' : ℕ := s + 1 - t
    have hr_eq : r = r' + d := by omega
    have h_st : s' + t = s + 1 := by omega
    have hℓ_eq : ℓ = r * s + d := by omega
    rw [hr_eq] at hℓ_eq
    have h_alg : s' * r + t * d ≤ ℓ := by nlinarith
    exact not_le_of_gt hℓ_lt (le_trans (Nat.add_le_add_right h_E_mul _) h_alg)

/-- `W1` witness lemma: Given `s` pairwise disjoint `r`-subsets `E i ⊆ [0, r * s + j) \ B`
for `B ∈ B_core r s j 𝓕`, at least one `E i` belongs to `C_core r s 𝓕`. -/
theorem exists_mem_C_core_of_disjoint_W1 {n r s j : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (hj : 1 ≤ j ∧ j < r) (hn : r * (s + 1) ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = s + 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    {B : Finset (Fin n)} (hB : B ∈ B_core r s j 𝓕)
    (E : Fin s → Finset (Fin n))
    (hE_sub : ∀ i : Fin s, E i ⊆ initFinset n (r * s + j) \ B)
    (hE_card : ∀ i : Fin s, (E i).card = r)
    (hE_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → Disjoint (E i₁) (E i₂)) :
    ∃ i : Fin s, E i ∈ C_core r s 𝓕 := by
  have _ := hs
  have _ := hn
  have _ := hShift
  by_contra h_none
  push Not at h_none
  simp only [B_core, Finset.mem_filter, Finset.mem_powersetCard] at hB
  rcases hB with ⟨-, hF_ext_B⟩
  have hE_mem : ∀ i : Fin s, E i ∈ 𝓕 := by
    intro i
    have h_not_C := h_none i
    simp only [C_core, Finset.mem_sdiff, Finset.mem_powersetCard, not_and, not_not] at h_not_C
    apply h_not_C
    refine ⟨?_, hE_card i⟩
    have h_rsr : r * (s + 1) = r * s + r := by ring
    exact (hE_sub i).trans (Finset.sdiff_subset.trans (initFinset_mono (by omega)))
  have hE_disj_F : ∀ i : Fin s, Disjoint (E i) (F_ext n r s j B) := by
    intro i
    rw [Finset.disjoint_left]
    intro v hvE hvF
    have hv_sub := hE_sub i hvE
    simp only [Finset.mem_sdiff, mem_initFinset] at hv_sub
    simp only [F_ext, Finset.mem_union, mem_IcoFinset] at hvF
    rcases hvF with hvB | hvIco
    · exact hv_sub.2 hvB
    · omega
  let F : Fin (s + 1) → Finset (Fin n) := Fin.cons (F_ext n r s j B) E
  have hF_all : ∀ t : Fin (s + 1), F t ∈ 𝓕 := by
    intro t
    refine Fin.cases ?_ ?_ t
    · exact hF_ext_B
    · intro i
      exact hE_mem i
  have hF_disj : ∀ t₁ t₂ : Fin (s + 1), t₁ ≠ t₂ → Disjoint (F t₁) (F t₂) := by
    intro t₁ t₂ hne
    rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨i₁, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨i₂, rfl⟩
      · exact (hne rfl).elim
      · exact (hE_disj_F i₂).symm
    · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨i₂, rfl⟩
      · exact hE_disj_F i₁
      · exact hE_disj i₁ i₂ (fun h ↦ hne (h ▸ rfl))
  exact false_of_mem_of_pairwiseDisjoint (by omega) h𝓕 hM F hF_all hF_disj

end Erdos1020
