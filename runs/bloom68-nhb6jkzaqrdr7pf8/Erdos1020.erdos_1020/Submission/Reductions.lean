import Submission.Shifting

/-!
# Foundational Reductions for Erdős Problem 1020

This file establishes four foundational reduction tools for shifted hypergraphs:
1. **Prefix Count Domination (`PrefixDom`)**: `mem_of_prefixDom`, showing that shifted families are
   closed under coordinatewise/prefix domination of equal-sized sets.
2. **Base Cases (`k = 1` and `r = 1`)**: Exact bounds when `k = 1` or `r = 1`.
3. **Universal Monotonicity via Last-Vertex Link (`n ≥ r * k`)**: Decomposition of `𝓕` into
   `delLast 𝓕` and `linkLast 𝓕`, preservation of shiftedness, and the key theorem that `linkLast 𝓕`
   has no `k`-matching whenever `n ≥ r * k`.
4. **First-Vertex Link (`0 ∈ F` vs `0 ∉ F`)**: Decomposition at vertex `0` via `delFirst 𝓕` and
   the degree bound `(n - 1).choose (r - 1)`.
-/

namespace Erdos1020

variable {n : ℕ}

/- ## 1. Prefix Count Domination -/

/-- `A` prefix-dominates `B` if for every threshold `ℓ`, `A` has at least as many elements `< ℓ`
as `B` does. -/
def PrefixDom {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  ∀ ℓ : ℕ, (B.filter (fun v ↦ v.val < ℓ)).card ≤ (A.filter (fun v ↦ v.val < ℓ)).card

lemma card_filter_val_lt_split (X : Finset (Fin n)) {ℓ m : ℕ} (hℓm : ℓ ≤ m) :
    (X.filter (fun v : Fin n ↦ v.val < m)).card =
      (X.filter (fun v : Fin n ↦ v.val < ℓ)).card +
      (X.filter (fun v : Fin n ↦ ℓ ≤ v.val ∧ v.val < m)).card := by
  have h_union : X.filter (fun v : Fin n ↦ v.val < m) =
      X.filter (fun v : Fin n ↦ v.val < ℓ) ∪
      X.filter (fun v : Fin n ↦ ℓ ≤ v.val ∧ v.val < m) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hv : v ∈ X <;> simp [hv]
    omega
  have h_disj : Disjoint (X.filter (fun v : Fin n ↦ v.val < ℓ))
      (X.filter (fun v : Fin n ↦ ℓ ≤ v.val ∧ v.val < m)) := by
    rw [Finset.disjoint_filter]
    intro v _ h1 h2
    omega
  rw [h_union, Finset.card_union_of_disjoint h_disj]

/-- In a shifted family `𝓕`, if `B ∈ 𝓕`, `A.card = B.card`, and `PrefixDom A B`, then `A ∈ 𝓕`. -/
theorem mem_of_prefixDom {n : ℕ} {𝓕 : Finset (Finset (Fin n))} (hShift : IsShifted 𝓕)
    {A B : Finset (Fin n)} (hB : B ∈ 𝓕) (hcard : A.card = B.card) (hDom : PrefixDom A B) :
    A ∈ 𝓕 := by
  suffices ∀ m : ℕ, ∀ B : Finset (Fin n),
      edgePotential B = m → B ∈ 𝓕 → A.card = B.card → PrefixDom A B → A ∈ 𝓕 by
    exact this (edgePotential B) B rfl hB hcard hDom
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B hm hB hcard hDom
    by_cases hAB : A = B
    · exact hAB ▸ hB
    · have hBA_nonempty : (B \ A).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hAB (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      let w : Fin n := (B \ A).min' hBA_nonempty
      have hw_mem : w ∈ B \ A := Finset.min'_mem (B \ A) hBA_nonempty
      rcases Finset.mem_sdiff.mp hw_mem with ⟨hwB, hwA⟩
      have hB_succ : (B.filter (fun v : Fin n ↦ v.val < w.val + 1)).card =
          (B.filter (fun v : Fin n ↦ v.val < w.val)).card + 1 := by
        rw [card_filter_val_lt_succ, card_filter_val_eq, if_pos ⟨w, hwB, rfl⟩]
      have hA_succ : (A.filter (fun v : Fin n ↦ v.val < w.val + 1)).card =
          (A.filter (fun v : Fin n ↦ v.val < w.val)).card := by
        have h_no : ¬ ∃ v ∈ A, v.val = w.val := by
          rintro ⟨v, hvA, hvw⟩
          exact hwA (Fin.ext hvw ▸ hvA)
        rw [card_filter_val_lt_succ, card_filter_val_eq, if_neg h_no, add_zero]
      have h_lt_w : (B.filter (fun v : Fin n ↦ v.val < w.val)).card + 1 ≤
          (A.filter (fun v : Fin n ↦ v.val < w.val)).card := by
        have h_dom_w := hDom (w.val + 1)
        omega
      let S : Finset (Fin n) := (A \ B).filter (fun v : Fin n ↦ v.val < w.val)
      have hS_nonempty : S.Nonempty := by
        by_contra hS_emp
        rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
        have h_sub : A.filter (fun v : Fin n ↦ v.val < w.val) ⊆
            B.filter (fun v : Fin n ↦ v.val < w.val) := by
          intro v hv
          simp only [Finset.mem_filter] at hv ⊢
          refine ⟨?_, hv.2⟩
          by_contra hvB
          have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvB⟩, hv.2⟩
          rw [hS_emp] at hvS
          exact Finset.notMem_empty v hvS
        have h_le := Finset.card_le_card h_sub
        omega
      let u : Fin n := S.max' hS_nonempty
      have hu_mem : u ∈ S := Finset.max'_mem S hS_nonempty
      simp only [S, Finset.mem_filter, Finset.mem_sdiff] at hu_mem
      rcases hu_mem with ⟨⟨huA, huB⟩, huw_val⟩
      have huw : u < w := huw_val
      have h_between_sub : ∀ ℓ : ℕ, u.val < ℓ → ℓ ≤ w.val →
          A.filter (fun v : Fin n ↦ ℓ ≤ v.val ∧ v.val < w.val) ⊆
          B.filter (fun v : Fin n ↦ ℓ ≤ v.val ∧ v.val < w.val) := by
        intro ℓ huℓ hℓw v hv
        simp only [Finset.mem_filter] at hv ⊢
        refine ⟨?_, hv.2⟩
        by_contra hvB
        have hvS : v ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hv.1, hvB⟩, hv.2.2⟩
        have hvu : v ≤ u := Finset.le_max' S v hvS
        have hvu_val : v.val ≤ u.val := hvu
        omega
      have h_dom_between : ∀ ℓ : ℕ, u.val < ℓ → ℓ ≤ w.val →
          (B.filter (fun v : Fin n ↦ v.val < ℓ)).card + 1 ≤
          (A.filter (fun v : Fin n ↦ v.val < ℓ)).card := by
        intro ℓ huℓ hℓw
        have hA_split := card_filter_val_lt_split A hℓw
        have hB_split := card_filter_val_lt_split B hℓw
        have h_tail := Finset.card_le_card (h_between_sub ℓ huℓ hℓw)
        omega
      let B' : Finset (Fin n) := shiftEdge u w B
      have hB'_mem : B' ∈ 𝓕 := hShift u w huw B hB
      have hB'_card : A.card = B'.card := by
        dsimp [B']
        rw [card_shiftEdge, hcard]
      have hB'_pot : edgePotential B' < m := by
        rw [← hm]
        exact edgePotential_shiftEdge_lt huw ⟨hwB, huB⟩
      have hB'_dom : PrefixDom A B' := by
        intro ℓ
        by_cases h1 : ℓ ≤ u.val
        · dsimp [B']
          rw [filter_shiftEdge_eq_of_le huw hwB huB h1]
          exact hDom ℓ
        · by_cases h2 : w.val < ℓ
          · dsimp [B']
            rw [card_filter_shiftEdge_eq_of_gt huw hwB huB h2]
            exact hDom ℓ
          · dsimp [B']
            rw [card_filter_shiftEdge_eq_of_between hwB huB (by omega) (by omega)]
            exact h_dom_between ℓ (by omega) (by omega)
      exact ih (edgePotential B') hB'_pot B' rfl hB'_mem hB'_card hB'_dom

/- ## 2. Base Cases (`k = 1` and `r = 1`) -/

/-- Any family `𝓕` with no `1`-matching is empty. -/
theorem card_eq_zero_of_no_one_matching {n : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = 1 ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card = 0 := by
  rw [Finset.card_eq_zero]
  by_contra hne
  rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨A, hA⟩
  exact hM ⟨{A}, Finset.singleton_subset_iff.mpr hA, Finset.card_singleton A, by simp⟩

/-- Distinct `1`-element subsets are pairwise disjoint. -/
lemma pairwiseDisjoint_of_subset_powersetCard_one {n : ℕ} {M : Finset (Finset (Fin n))}
    (hM : M ⊆ Finset.univ.powersetCard 1) :
    (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro A hA B hB hAB
  have hA1 : A.card = 1 := (Finset.mem_powersetCard.mp (hM hA)).2
  have hB1 : B.card = 1 := (Finset.mem_powersetCard.mp (hM hB)).2
  rcases Finset.card_eq_one.mp hA1 with ⟨a, rfl⟩
  rcases Finset.card_eq_one.mp hB1 with ⟨b, rfl⟩
  change Disjoint {a} {b}
  rw [Finset.disjoint_singleton]
  rintro rfl
  exact hAB rfl

/-- For `r = 1` and `0 < k`, any `1`-uniform family `𝓕` with no `k`-matching has
`𝓕.card ≤ k - 1`. -/
theorem card_le_of_powersetCard_one {n k : ℕ} (hk : 0 < k) (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard 1)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝓕.card ≤ k - 1 := by
  by_contra h_gt
  have hk_le : k ≤ 𝓕.card := by omega
  rcases Finset.exists_subset_card_eq hk_le with ⟨M, hM_sub, hM_card⟩
  exact hM ⟨M, hM_sub, hM_card, pairwiseDisjoint_of_subset_powersetCard_one (hM_sub.trans h𝓕)⟩

/- ## 3. Universal Monotonicity via Last-Vertex Link (`n ≥ r * k`) -/

/-- The last vertex `n - 1` in `Fin n` (for `0 < n`). -/
def lastV {n : ℕ} (hn : 0 < n := by first | omega | nlinarith) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- The canonical embedding `Fin (n - 1) ↪ Fin n` mapping `v` to `v.val`. -/
def embInit {n : ℕ} : Fin (n - 1) ↪ Fin n :=
  ⟨fun v ↦ ⟨v.val, by omega⟩, fun a b h ↦ by
    injection h with hval
    exact Fin.ext hval⟩

/-- The link of the last vertex `n - 1` in `𝓕`, viewed as a family on `Fin (n - 1)`. -/
def linkLast {n : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (hn : 0 < n := by first | omega | nlinarith) :
    Finset (Finset (Fin (n - 1))) :=
  (Finset.univ.powerset).filter (fun A ↦ A.map embInit ∪ {lastV hn} ∈ 𝓕)

/-- The deletion of the last vertex `n - 1` from `𝓕`, viewed as a family on `Fin (n - 1)`. -/
def delLast {n : ℕ} (𝓕 : Finset (Finset (Fin n))) : Finset (Finset (Fin (n - 1))) :=
  (Finset.univ.powerset).filter (fun A ↦ A.map embInit ∈ 𝓕)

/-- Pullback of a subset of `Fin n` along `embInit`. -/
def pullInit {n : ℕ} (E : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun v ↦ embInit v ∈ E)

@[simp]
lemma val_lastV {n : ℕ} (hn : 0 < n) : (lastV hn).val = n - 1 := rfl

@[simp]
lemma val_embInit {n : ℕ} (v : Fin (n - 1)) : (embInit v).val = v.val := rfl

lemma embInit_ne_lastV {n : ℕ} (hn : 0 < n) (v : Fin (n - 1)) : embInit v ≠ lastV hn := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_embInit, val_lastV] at hval
  omega

lemma lastV_notMem_map_embInit {n : ℕ} (hn : 0 < n) (A : Finset (Fin (n - 1))) :
    lastV hn ∉ A.map embInit := by
  simp [embInit_ne_lastV hn]

@[simp]
lemma mem_delLast {n : ℕ} {𝓕 : Finset (Finset (Fin n))} {A : Finset (Fin (n - 1))} :
    A ∈ delLast 𝓕 ↔ A.map embInit ∈ 𝓕 := by
  simp [delLast]

@[simp]
lemma mem_linkLast {n : ℕ} {𝓕 : Finset (Finset (Fin n))} {hn : 0 < n}
    {A : Finset (Fin (n - 1))} :
    A ∈ linkLast 𝓕 hn ↔ A.map embInit ∪ {lastV hn} ∈ 𝓕 := by
  simp [linkLast]

lemma card_map_embInit_union_lastV {n : ℕ} (hn : 0 < n) (A : Finset (Fin (n - 1))) :
    (A.map embInit ∪ {lastV hn}).card = A.card + 1 := by
  have h_disj : Disjoint (A.map embInit) {lastV hn} :=
    Finset.disjoint_singleton_right.mpr (lastV_notMem_map_embInit hn A)
  rw [Finset.card_union_of_disjoint h_disj, Finset.card_map, Finset.card_singleton]

lemma pullInit_map_embInit (A : Finset (Fin (n - 1))) : pullInit (A.map embInit) = A := by
  ext v
  simp [pullInit]

lemma pullInit_map_embInit_union_lastV (hn : 0 < n) (A : Finset (Fin (n - 1))) :
    pullInit (A.map embInit ∪ {lastV hn}) = A := by
  ext v
  simp [pullInit, embInit_ne_lastV hn]

lemma map_embInit_pullInit (hn : 0 < n) (E : Finset (Fin n)) :
    (pullInit E).map embInit = E.erase (lastV hn) := by
  ext x
  simp only [pullInit, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase]
  constructor
  · rintro ⟨v, hvE, rfl⟩
    exact ⟨embInit_ne_lastV hn v, hvE⟩
  · rintro ⟨hx_ne, hxE⟩
    have hx_lt : x.val < n - 1 := by
      have : x.val ≠ n - 1 := fun h ↦ hx_ne (Fin.ext h)
      omega
    exact ⟨⟨x.val, hx_lt⟩, hxE, rfl⟩

theorem delLast_subset_powersetCard {n r : ℕ} {𝓕 : Finset (Finset (Fin n))}
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) :
    delLast 𝓕 ⊆ Finset.univ.powersetCard r := by
  intro A hA
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ A, ?_⟩
  have hA_in : A.map embInit ∈ 𝓕 := mem_delLast.mp hA
  have hcard := (Finset.mem_powersetCard.mp (h𝓕 hA_in)).2
  rwa [Finset.card_map] at hcard

theorem linkLast_subset_powersetCard {n r : ℕ} (hr : 1 ≤ r)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hn : 0 < n := by first | omega | nlinarith) :
    linkLast 𝓕 hn ⊆ Finset.univ.powersetCard (r - 1) := by
  intro A hA
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ A, ?_⟩
  have hA_in : A.map embInit ∪ {lastV hn} ∈ 𝓕 := mem_linkLast.mp hA
  have hcard := (Finset.mem_powersetCard.mp (h𝓕 hA_in)).2
  rw [card_map_embInit_union_lastV hn] at hcard
  omega

lemma image_delLast (hn : 0 < n) (𝓕 : Finset (Finset (Fin n))) :
    (delLast 𝓕).image (fun A ↦ A.map embInit) = 𝓕.filter (fun E ↦ lastV hn ∉ E) := by
  ext E
  simp only [Finset.mem_image, mem_delLast, Finset.mem_filter]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨hA, lastV_notMem_map_embInit hn A⟩
  · rintro ⟨hE, hlast⟩
    refine ⟨pullInit E, ?_, ?_⟩
    · rw [map_embInit_pullInit hn, Finset.erase_eq_of_notMem hlast]
      exact hE
    · rw [map_embInit_pullInit hn, Finset.erase_eq_of_notMem hlast]

lemma image_linkLast (hn : 0 < n) (𝓕 : Finset (Finset (Fin n))) :
    (linkLast 𝓕 hn).image (fun A ↦ A.map embInit ∪ {lastV hn}) =
      𝓕.filter (fun E ↦ lastV hn ∈ E) := by
  ext E
  simp only [Finset.mem_image, mem_linkLast, Finset.mem_filter]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨hA, by simp⟩
  · rintro ⟨hE, hlast⟩
    have h_eq : (pullInit E).map embInit ∪ {lastV hn} = E := by
      rw [map_embInit_pullInit hn, erase_union_singleton_eq_insert, Finset.insert_erase hlast]
    exact ⟨pullInit E, h_eq.symm ▸ hE, h_eq⟩

theorem card_eq_card_delLast_add_card_linkLast {n : ℕ}
    (𝓕 : Finset (Finset (Fin n))) (hn : 0 < n := by first | omega | nlinarith) :
    𝓕.card = (delLast 𝓕).card + (linkLast 𝓕 hn).card := by
  have h_del_card : (delLast 𝓕).card = (𝓕.filter (fun E ↦ lastV hn ∉ E)).card := by
    rw [← image_delLast hn 𝓕, Finset.card_image_of_injective]
    intro A₁ A₂ h
    have := congrArg pullInit h
    rwa [pullInit_map_embInit, pullInit_map_embInit] at this
  have h_link_card : (linkLast 𝓕 hn).card = (𝓕.filter (fun E ↦ lastV hn ∈ E)).card := by
    rw [← image_linkLast hn 𝓕, Finset.card_image_of_injective]
    intro A₁ A₂ h
    have := congrArg pullInit h
    rwa [pullInit_map_embInit_union_lastV hn, pullInit_map_embInit_union_lastV hn] at this
  rw [h_del_card, h_link_card, add_comm, Finset.card_filter_add_card_filter_not]

lemma map_embInit_shiftEdge (i j : Fin (n - 1)) (A : Finset (Fin (n - 1))) :
    (shiftEdge i j A).map embInit = shiftEdge (embInit i) (embInit j) (A.map embInit) := by
  have h_cond : (j ∈ A ∧ i ∉ A) ↔ (embInit j ∈ A.map embInit ∧ embInit i ∉ A.map embInit) := by
    simp
  unfold shiftEdge
  by_cases h : j ∈ A ∧ i ∉ A
  · rw [if_pos h, if_pos (h_cond.mp h)]
    ext x
    simp only [Finset.mem_map, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨v, ⟨hvj, hvA⟩ | rfl, rfl⟩
      · exact Or.inl ⟨embInit.injective.ne hvj, ⟨v, hvA, rfl⟩⟩
      · exact Or.inr rfl
    · rintro (⟨hxj, v, hvA, rfl⟩ | rfl)
      · exact ⟨v, Or.inl ⟨ fun hvj ↦ hxj (hvj ▸ rfl), hvA⟩, rfl⟩
      · exact ⟨i, Or.inr rfl, rfl⟩
  · rw [if_neg h, if_neg (mt h_cond.mpr h)]

lemma map_embInit_union_lastV_shiftEdge (hn : 0 < n) (i j : Fin (n - 1))
    (A : Finset (Fin (n - 1))) :
    (shiftEdge i j A).map embInit ∪ {lastV hn} =
      shiftEdge (embInit i) (embInit j) (A.map embInit ∪ {lastV hn}) := by
  have h_cond : (j ∈ A ∧ i ∉ A) ↔
      (embInit j ∈ A.map embInit ∪ {lastV hn} ∧ embInit i ∉ A.map embInit ∪ {lastV hn}) := by
    simp [embInit_ne_lastV hn]
  by_cases h : j ∈ A ∧ i ∉ A
  · rw [map_embInit_shiftEdge]
    unfold shiftEdge
    rw [if_pos (by simpa using h), if_pos (h_cond.mp h)]
    have hjl : embInit j ≠ lastV hn := embInit_ne_lastV hn j
    ext x
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ((⟨hxj, hxA⟩ | rfl) | rfl)
      · exact Or.inl ⟨hxj, Or.inl hxA⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨hjl.symm, Or.inr rfl⟩
    · rintro (⟨hxj, hxA | rfl⟩ | rfl)
      · exact Or.inl (Or.inl ⟨hxj, hxA⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl)
  · unfold shiftEdge
    rw [if_neg h, if_neg (mt h_cond.mpr h)]

theorem isShifted_delLast {n : ℕ} {𝓕 : Finset (Finset (Fin n))} (hShift : IsShifted 𝓕) :
    IsShifted (delLast 𝓕) := by
  intro i j hij A hA
  rw [mem_delLast] at hA ⊢
  rw [map_embInit_shiftEdge]
  have hij' : embInit i < embInit j := hij
  exact hShift (embInit i) (embInit j) hij' (A.map embInit) hA

theorem isShifted_linkLast {n : ℕ} {𝓕 : Finset (Finset (Fin n))}
    (hShift : IsShifted 𝓕) (hn : 0 < n := by first | omega | nlinarith) :
    IsShifted (linkLast 𝓕 hn) := by
  intro i j hij A hA
  rw [mem_linkLast] at hA ⊢
  rw [map_embInit_union_lastV_shiftEdge hn]
  have hij' : embInit i < embInit j := hij
  exact hShift (embInit i) (embInit j) hij' (A.map embInit ∪ {lastV hn}) hA

theorem no_matching_delLast {n k : ℕ} {𝓕 : Finset (Finset (Fin n))}
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ¬ ∃ M ⊆ delLast 𝓕, M.card = k ∧ (M : Set (Finset (Fin (n - 1)))).PairwiseDisjoint id := by
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  have h_inj : Function.Injective (fun A : Finset (Fin (n - 1)) ↦ A.map embInit) :=
    Finset.map_injective embInit
  refine hM ⟨M.image (fun A ↦ A.map embInit), ?_, ?_, ?_⟩
  · intro E hE
    rcases Finset.mem_image.mp hE with ⟨A, hAM, rfl⟩
    exact mem_delLast.mp (hM_sub hAM)
  · rw [Finset.card_image_of_injective _ h_inj, hM_card]
  · rintro E₁ hE₁ E₂ hE₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hE₁ hE₂
    rcases hE₁ with ⟨A₁, hA₁, rfl⟩
    rcases hE₂ with ⟨A₂, hA₂, rfl⟩
    have hA_ne : A₁ ≠ A₂ := fun h ↦ hne (h ▸ rfl)
    change Disjoint (A₁.map embInit) (A₂.map embInit)
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨v₂, hv₂, h_eq⟩
    rcases embInit.injective h_eq with rfl
    exact Finset.disjoint_left.mp (hM_disj hA₁ hA₂ hA_ne) hv₁ hv₂

/-- Key Universal Monotonicity Theorem: if `1 ≤ r`, `1 ≤ k`, `r * k ≤ n`, and `𝓕` is a shifted
`r`-uniform family with no `k`-matching, then `linkLast 𝓕` also has no `k`-matching. -/
theorem no_matching_linkLast {n r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) (hrk : r * k ≤ n)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hShift : IsShifted 𝓕)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hn : 0 < n := by first | omega | nlinarith) :
    ¬ ∃ M ⊆ linkLast 𝓕 hn,
      M.card = k ∧ (M : Set (Finset (Fin (n - 1)))).PairwiseDisjoint id := by
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  let e : M ≃ Fin k := M.equivFinOfCardEq hM_card
  let A : Fin k → Finset (Fin (n - 1)) := fun t ↦ (e.symm t).val
  let F : Fin k → Finset (Fin n) := fun t ↦ (A t).map embInit ∪ {lastV hn}
  have hF : ∀ t : Fin k, F t ∈ 𝓕 := fun t ↦ mem_linkLast.mp (hM_sub (e.symm t).prop)
  rcases shifted_matching_prefix_bound hr 𝓕 h𝓕 hShift hM F hF with ⟨ℓ, hℓ_rk, hℓ_lt⟩
  have hℓ_n1 : ℓ ≤ n - 1 := by
    have : 1 ≤ r * k := Nat.mul_pos hr hk
    omega
  have hF_filter : ∀ t : Fin k,
      (F t).filter (fun v : Fin n ↦ v.val < ℓ) =
      ((A t).map embInit).filter (fun v : Fin n ↦ v.val < ℓ) := by
    intro t
    ext v
    simp only [F, Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨hvA | rfl, hvℓ⟩
      · exact ⟨hvA, hvℓ⟩
      · simp only [val_lastV] at hvℓ
        omega
    · rintro ⟨hvA, hvℓ⟩
      exact ⟨Or.inl hvA, hvℓ⟩
  let G : Fin k → Finset (Fin n) := fun t ↦ ((A t).map embInit).filter (fun v : Fin n ↦ v.val < ℓ)
  have hG_disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint G := by
    intro t₁ _ t₂ _ ht
    have hA_ne : A t₁ ≠ A t₂ := by
      intro h_eq
      exact ht (e.symm.injective (Subtype.ext h_eq))
    have h_disj_A : Disjoint (A t₁) (A t₂) :=
      hM_disj (e.symm t₁).prop (e.symm t₂).prop hA_ne
    have h_disj_map : Disjoint ((A t₁).map embInit) ((A t₂).map embInit) := by
      rw [Finset.disjoint_left]
      rintro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨v₂, hv₂, h_eq⟩
      rcases embInit.injective h_eq with rfl
      exact Finset.disjoint_left.mp h_disj_A hv₁ hv₂
    exact h_disj_map.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h_sum_eq : ∑ t : Fin k, ((F t).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      (Finset.univ.biUnion G).card := by
    simp_rw [hF_filter]
    exact (Finset.card_biUnion hG_disj).symm
  have h_sub_lt : Finset.univ.biUnion G ⊆ Finset.univ.filter (fun v : Fin n ↦ v.val < ℓ) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨t, -, hvt⟩
    simp only [G, Finset.mem_filter] at hvt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvt.2⟩
  have h_card_le : (Finset.univ.biUnion G).card ≤ ℓ := by
    calc (Finset.univ.biUnion G).card
      _ ≤ (Finset.univ.filter (fun v : Fin n ↦ v.val < ℓ)).card := Finset.card_le_card h_sub_lt
      _ = ℓ := card_filter_val_lt (by omega)
  omega

/- ## 4. First-Vertex Link (`0 ∈ F` vs `0 ∉ F`) -/

/-- The first vertex `0` in `Fin n` (for `0 < n`). -/
def firstV {n : ℕ} (hn : 0 < n := by first | omega | nlinarith) : Fin n :=
  ⟨0, hn⟩

/-- The canonical embedding `Fin (n - 1) ↪ Fin n` mapping `v` to `v.val + 1`. -/
def embTail {n : ℕ} : Fin (n - 1) ↪ Fin n :=
  ⟨fun v ↦ ⟨v.val + 1, by omega⟩, fun a b h ↦ by
    injection h with hval
    exact Fin.ext (by omega)⟩

/-- The deletion of the first vertex `0` from `𝓕`, viewed as a family on `Fin (n - 1)`. -/
def delFirst {n : ℕ} (𝓕 : Finset (Finset (Fin n))) : Finset (Finset (Fin (n - 1))) :=
  (Finset.univ.powerset).filter (fun A ↦ A.map embTail ∈ 𝓕)

/-- The link of the first vertex `0` in `𝓕`, viewed as a family on `Fin (n - 1)`. -/
def linkFirst {n : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (hn : 0 < n := by first | omega | nlinarith) :
    Finset (Finset (Fin (n - 1))) :=
  (Finset.univ.powerset).filter (fun A ↦ A.map embTail ∪ {firstV hn} ∈ 𝓕)

/-- Pullback of a subset of `Fin n` along `embTail`. -/
def pullTail {n : ℕ} (E : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun v ↦ embTail v ∈ E)

@[simp]
lemma val_firstV {n : ℕ} (hn : 0 < n) : (firstV hn).val = 0 := rfl

@[simp]
lemma val_embTail {n : ℕ} (v : Fin (n - 1)) : (embTail v).val = v.val + 1 := rfl

lemma embTail_ne_firstV {n : ℕ} (hn : 0 < n) (v : Fin (n - 1)) : embTail v ≠ firstV hn := by
  intro h
  have hval := congrArg Fin.val h
  simp only [val_embTail, val_firstV] at hval
  omega

lemma firstV_notMem_map_embTail {n : ℕ} (hn : 0 < n) (A : Finset (Fin (n - 1))) :
    firstV hn ∉ A.map embTail := by
  simp [embTail_ne_firstV hn]

@[simp]
lemma mem_delFirst {n : ℕ} {𝓕 : Finset (Finset (Fin n))} {A : Finset (Fin (n - 1))} :
    A ∈ delFirst 𝓕 ↔ A.map embTail ∈ 𝓕 := by
  simp [delFirst]

@[simp]
lemma mem_linkFirst {n : ℕ} {𝓕 : Finset (Finset (Fin n))} {hn : 0 < n}
    {A : Finset (Fin (n - 1))} :
    A ∈ linkFirst 𝓕 hn ↔ A.map embTail ∪ {firstV hn} ∈ 𝓕 := by
  simp [linkFirst]

lemma card_map_embTail_union_firstV {n : ℕ} (hn : 0 < n) (A : Finset (Fin (n - 1))) :
    (A.map embTail ∪ {firstV hn}).card = A.card + 1 := by
  have h_disj : Disjoint (A.map embTail) {firstV hn} :=
    Finset.disjoint_singleton_right.mpr (firstV_notMem_map_embTail hn A)
  rw [Finset.card_union_of_disjoint h_disj, Finset.card_map, Finset.card_singleton]

lemma pullTail_map_embTail (A : Finset (Fin (n - 1))) : pullTail (A.map embTail) = A := by
  ext v
  simp [pullTail]

lemma pullTail_map_embTail_union_firstV (hn : 0 < n) (A : Finset (Fin (n - 1))) :
    pullTail (A.map embTail ∪ {firstV hn}) = A := by
  ext v
  simp [pullTail, embTail_ne_firstV hn]

lemma map_embTail_pullTail (hn : 0 < n) (E : Finset (Fin n)) :
    (pullTail E).map embTail = E.erase (firstV hn) := by
  ext x
  simp only [pullTail, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase]
  constructor
  · rintro ⟨v, hvE, rfl⟩
    exact ⟨embTail_ne_firstV hn v, hvE⟩
  · rintro ⟨hx_ne, hxE⟩
    have hx_pos : 0 < x.val := by
      have : x.val ≠ 0 := fun h ↦ hx_ne (Fin.ext h)
      omega
    have hx_lt : x.val - 1 < n - 1 := by omega
    have h_emb : embTail ⟨x.val - 1, hx_lt⟩ = x := by
      ext
      simp only [val_embTail]
      omega
    exact ⟨⟨x.val - 1, hx_lt⟩, h_emb.symm ▸ hxE, h_emb⟩

theorem delFirst_subset_powersetCard {n r : ℕ} {𝓕 : Finset (Finset (Fin n))}
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) :
    delFirst 𝓕 ⊆ Finset.univ.powersetCard r := by
  intro A hA
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ A, ?_⟩
  have hA_in : A.map embTail ∈ 𝓕 := mem_delFirst.mp hA
  have hcard := (Finset.mem_powersetCard.mp (h𝓕 hA_in)).2
  rwa [Finset.card_map] at hcard

theorem linkFirst_subset_powersetCard {n r : ℕ} (hr : 1 ≤ r)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hn : 0 < n := by first | omega | nlinarith) :
    linkFirst 𝓕 hn ⊆ Finset.univ.powersetCard (r - 1) := by
  intro A hA
  rw [Finset.mem_powersetCard]
  refine ⟨Finset.subset_univ A, ?_⟩
  have hA_in : A.map embTail ∪ {firstV hn} ∈ 𝓕 := mem_linkFirst.mp hA
  have hcard := (Finset.mem_powersetCard.mp (h𝓕 hA_in)).2
  rw [card_map_embTail_union_firstV hn] at hcard
  omega

lemma image_delFirst (hn : 0 < n) (𝓕 : Finset (Finset (Fin n))) :
    (delFirst 𝓕).image (fun A ↦ A.map embTail) = 𝓕.filter (fun E ↦ firstV hn ∉ E) := by
  ext E
  simp only [Finset.mem_image, mem_delFirst, Finset.mem_filter]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨hA, firstV_notMem_map_embTail hn A⟩
  · rintro ⟨hE, hfirst⟩
    refine ⟨pullTail E, ?_, ?_⟩
    · rw [map_embTail_pullTail hn, Finset.erase_eq_of_notMem hfirst]
      exact hE
    · rw [map_embTail_pullTail hn, Finset.erase_eq_of_notMem hfirst]

lemma image_linkFirst (hn : 0 < n) (𝓕 : Finset (Finset (Fin n))) :
    (linkFirst 𝓕 hn).image (fun A ↦ A.map embTail ∪ {firstV hn}) =
      𝓕.filter (fun E ↦ firstV hn ∈ E) := by
  ext E
  simp only [Finset.mem_image, mem_linkFirst, Finset.mem_filter]
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact ⟨hA, by simp⟩
  · rintro ⟨hE, hfirst⟩
    have h_eq : (pullTail E).map embTail ∪ {firstV hn} = E := by
      rw [map_embTail_pullTail hn, erase_union_singleton_eq_insert, Finset.insert_erase hfirst]
    exact ⟨pullTail E, h_eq.symm ▸ hE, h_eq⟩

theorem card_eq_card_delFirst_add_card_linkFirst {n : ℕ}
    (𝓕 : Finset (Finset (Fin n))) (hn : 0 < n := by first | omega | nlinarith) :
    𝓕.card = (delFirst 𝓕).card + (linkFirst 𝓕 hn).card := by
  have h_del_card : (delFirst 𝓕).card = (𝓕.filter (fun E ↦ firstV hn ∉ E)).card := by
    rw [← image_delFirst hn 𝓕, Finset.card_image_of_injective]
    intro A₁ A₂ h
    have := congrArg pullTail h
    rwa [pullTail_map_embTail, pullTail_map_embTail] at this
  have h_link_card : (linkFirst 𝓕 hn).card = (𝓕.filter (fun E ↦ firstV hn ∈ E)).card := by
    rw [← image_linkFirst hn 𝓕, Finset.card_image_of_injective]
    intro A₁ A₂ h
    have := congrArg pullTail h
    rwa [pullTail_map_embTail_union_firstV hn, pullTail_map_embTail_union_firstV hn] at this
  rw [h_del_card, h_link_card, add_comm, Finset.card_filter_add_card_filter_not]

lemma map_embTail_shiftEdge (i j : Fin (n - 1)) (A : Finset (Fin (n - 1))) :
    (shiftEdge i j A).map embTail = shiftEdge (embTail i) (embTail j) (A.map embTail) := by
  have h_cond : (j ∈ A ∧ i ∉ A) ↔ (embTail j ∈ A.map embTail ∧ embTail i ∉ A.map embTail) := by
    simp
  unfold shiftEdge
  by_cases h : j ∈ A ∧ i ∉ A
  · rw [if_pos h, if_pos (h_cond.mp h)]
    ext x
    simp only [Finset.mem_map, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨v, ⟨hvj, hvA⟩ | rfl, rfl⟩
      · exact Or.inl ⟨embTail.injective.ne hvj, ⟨v, hvA, rfl⟩⟩
      · exact Or.inr rfl
    · rintro (⟨hxj, v, hvA, rfl⟩ | rfl)
      · exact ⟨v, Or.inl ⟨fun hvj ↦ hxj (hvj ▸ rfl), hvA⟩, rfl⟩
      · exact ⟨i, Or.inr rfl, rfl⟩
  · rw [if_neg h, if_neg (mt h_cond.mpr h)]

theorem isShifted_delFirst {n : ℕ} {𝓕 : Finset (Finset (Fin n))} (hShift : IsShifted 𝓕) :
    IsShifted (delFirst 𝓕) := by
  intro i j hij A hA
  rw [mem_delFirst] at hA ⊢
  rw [map_embTail_shiftEdge]
  have hij' : embTail i < embTail j := by
    change i.val + 1 < j.val + 1
    have : i.val < j.val := hij
    omega
  exact hShift (embTail i) (embTail j) hij' (A.map embTail) hA

theorem no_matching_delFirst {n k : ℕ} {𝓕 : Finset (Finset (Fin n))}
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ¬ ∃ M ⊆ delFirst 𝓕, M.card = k ∧ (M : Set (Finset (Fin (n - 1)))).PairwiseDisjoint id := by
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  have h_inj : Function.Injective (fun A : Finset (Fin (n - 1)) ↦ A.map embTail) :=
    Finset.map_injective embTail
  refine hM ⟨M.image (fun A ↦ A.map embTail), ?_, ?_, ?_⟩
  · intro E hE
    rcases Finset.mem_image.mp hE with ⟨A, hAM, rfl⟩
    exact mem_delFirst.mp (hM_sub hAM)
  · rw [Finset.card_image_of_injective _ h_inj, hM_card]
  · rintro E₁ hE₁ E₂ hE₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hE₁ hE₂
    rcases hE₁ with ⟨A₁, hA₁, rfl⟩
    rcases hE₂ with ⟨A₂, hA₂, rfl⟩
    have hA_ne : A₁ ≠ A₂ := fun h ↦ hne (h ▸ rfl)
    change Disjoint (A₁.map embTail) (A₂.map embTail)
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    rcases Finset.mem_map.mp hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_map.mp hx₂ with ⟨v₂, hv₂, h_eq⟩
    rcases embTail.injective h_eq with rfl
    exact Finset.disjoint_left.mp (hM_disj hA₁ hA₂ hA_ne) hv₁ hv₂

/-- For any `r`-uniform family `𝓕` on `Fin n` (`1 ≤ r`),
`𝓕.card ≤ (n - 1).choose (r - 1) + (delFirst 𝓕).card`. -/
theorem card_le_choose_add_card_delFirst {n r : ℕ} (hr : 1 ≤ r)
    {𝓕 : Finset (Finset (Fin n))} (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) :
    𝓕.card ≤ (n - 1).choose (r - 1) + (delFirst 𝓕).card := by
  by_cases hn : 0 < n
  · rw [card_eq_card_delFirst_add_card_linkFirst 𝓕 hn, add_comm]
    have h_sub := linkFirst_subset_powersetCard hr h𝓕 hn
    have h_le : (linkFirst 𝓕 hn).card ≤
        ((Finset.univ : Finset (Fin (n - 1))).powersetCard (r - 1)).card :=
      Finset.card_le_card h_sub
    rw [Finset.card_powersetCard, Finset.card_fin] at h_le
    omega
  · have hn0 : n = 0 := by omega
    subst hn0
    have h𝓕_emp : 𝓕 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro E hE
      have hcard := (Finset.mem_powersetCard.mp (h𝓕 hE)).2
      have hle : E.card ≤ Fintype.card (Fin 0) := Finset.card_le_univ E
      simp only [Fintype.card_fin] at hle
      omega
    simp [h𝓕_emp]

end Erdos1020
