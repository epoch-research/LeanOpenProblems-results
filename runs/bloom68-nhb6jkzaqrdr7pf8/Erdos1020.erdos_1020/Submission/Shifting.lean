import Submission.Basic

/-!
# Shifting Reduction and the Fundamental Shifting-Matching Theorem

This file formalizes the shifting (compression) operation on hypergraphs (`Finset (Finset (Fin n))`),
proves that shifting preserves edge cardinalities, family size, and the absence of a `k`-matching,
establishes the existence of a shifted family via well-founded descent on the vertex-sum potential,
and proves the Fundamental Shifting-Matching Theorem (`shifted_matching_prefix_bound`) via direct
descent.
-/

namespace Erdos1020

variable {n : ℕ}

/-- 1-step shift on a single edge: replaces `j` with `i` if `j ∈ A` and `i ∉ A`. -/
def shiftEdge (i j : Fin n) (A : Finset (Fin n)) : Finset (Fin n) :=
  if j ∈ A ∧ i ∉ A then (A.erase j) ∪ {i} else A

/-- 1-step shift on a family of edges: shifts `A` to `shiftEdge i j A` unless that edge is already
in `𝓕`. -/
def shiftFamily (i j : Fin n) (𝓕 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  𝓕.image (fun A ↦ if shiftEdge i j A ∈ 𝓕 then A else shiftEdge i j A)

/-- A family `𝓕` is shifted (left-compressed) if it is closed under `shiftEdge i j` for all
`i < j`. -/
def IsShifted (𝓕 : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → ∀ A ∈ 𝓕, shiftEdge i j A ∈ 𝓕

lemma erase_union_singleton_eq_insert (i j : Fin n) (A : Finset (Fin n)) :
    (A.erase j) ∪ {i} = insert i (A.erase j) := by
  ext v
  simp

lemma erase_union_singleton_inv {i j : Fin n} {A : Finset (Fin n)} (hj : j ∈ A) (hi : i ∉ A) :
    (((A.erase j) ∪ {i}).erase i) ∪ {j} = A := by
  ext v
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (⟨hvi, ⟨-, hvA⟩ | rfl⟩ | rfl)
    · exact hvA
    · exact (hvi rfl).elim
    · exact hj
  · intro hvA
    by_cases hvj : v = j
    · exact Or.inr hvj
    · refine Or.inl ⟨?_, Or.inl ⟨hvj, hvA⟩⟩
      rintro rfl
      exact hi hvA

lemma card_shiftEdge (i j : Fin n) (A : Finset (Fin n)) :
    (shiftEdge i j A).card = A.card := by
  unfold shiftEdge
  split_ifs with h
  · rw [erase_union_singleton_eq_insert, Finset.card_insert_of_notMem,
      Finset.card_erase_add_one h.1]
    simp [h.2]
  · rfl

lemma shiftEdge_mem_powersetCard {r : ℕ} (i j : Fin n) {A : Finset (Fin n)}
    (hA : A ∈ Finset.univ.powersetCard r) :
    shiftEdge i j A ∈ Finset.univ.powersetCard r := by
  rw [Finset.mem_powersetCard] at hA ⊢
  exact ⟨Finset.subset_univ _, by rw [card_shiftEdge, hA.2]⟩

theorem shiftFamily_subset_powersetCard {r : ℕ} (i j : Fin n) {𝓕 : Finset (Finset (Fin n))}
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r) :
    shiftFamily i j 𝓕 ⊆ Finset.univ.powersetCard r := by
  intro B hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  split_ifs
  · exact h𝓕 hA
  · exact shiftEdge_mem_powersetCard i j (h𝓕 hA)

lemma injOn_shiftFamily_fn (i j : Fin n) (𝓕 : Finset (Finset (Fin n))) :
    Set.InjOn (fun A ↦ if shiftEdge i j A ∈ 𝓕 then A else shiftEdge i j A) 𝓕 := by
  intro A₁ hA₁ A₂ hA₂ h_eq
  dsimp at h_eq
  split_ifs at h_eq with h₁ h₂ h₂
  · exact h_eq
  · exfalso
    rw [h_eq] at hA₁
    exact h₂ hA₁
  · exfalso
    rw [← h_eq] at hA₂
    exact h₁ hA₂
  · have h_cond₁ : j ∈ A₁ ∧ i ∉ A₁ := by
      by_contra hc
      have h_id : shiftEdge i j A₁ = A₁ := if_neg hc
      rw [h_id] at h₁
      exact h₁ hA₁
    have h_cond₂ : j ∈ A₂ ∧ i ∉ A₂ := by
      by_contra hc
      have h_id : shiftEdge i j A₂ = A₂ := if_neg hc
      rw [h_id] at h₂
      exact h₂ hA₂
    rw [shiftEdge, if_pos h_cond₁, shiftEdge, if_pos h_cond₂] at h_eq
    have h_inv := congrArg (fun S ↦ (S.erase i) ∪ {j}) h_eq
    rwa [erase_union_singleton_inv h_cond₁.1 h_cond₁.2,
      erase_union_singleton_inv h_cond₂.1 h_cond₂.2] at h_inv

theorem card_shiftFamily (i j : Fin n) (𝓕 : Finset (Finset (Fin n))) :
    (shiftFamily i j 𝓕).card = 𝓕.card :=
  Finset.card_image_of_injOn (injOn_shiftFamily_fn i j 𝓕)

lemma shiftEdge_mem_of_mem_shiftFamily_of_mem {i j : Fin n} {𝓕 : Finset (Finset (Fin n))}
    {F : Finset (Fin n)} (hF_shift : F ∈ shiftFamily i j 𝓕) (hF : F ∈ 𝓕) :
    shiftEdge i j F ∈ 𝓕 := by
  rcases Finset.mem_image.mp hF_shift with ⟨A, -, hAF⟩
  split_ifs at hAF with hA
  · rwa [← hAF]
  · exact (hA (hAF ▸ hF)).elim

lemma mem_of_mem_shiftFamily_not_mem {i j : Fin n} {𝓕 : Finset (Finset (Fin n))}
    {E : Finset (Fin n)} (hE_shift : E ∈ shiftFamily i j 𝓕) (hE_not : E ∉ 𝓕) :
    i ∈ E ∧ j ∉ E ∧ (E.erase i) ∪ {j} ∈ 𝓕 := by
  rcases Finset.mem_image.mp hE_shift with ⟨A, hA, hAE⟩
  split_ifs at hAE with hA_shift
  · exact (hE_not (hAE ▸ hA)).elim
  · have h_cond : j ∈ A ∧ i ∉ A := by
      by_contra hc
      have h_id : shiftEdge i j A = A := if_neg hc
      rw [h_id] at hA_shift
      exact hA_shift hA
    have hE_eq : E = (A.erase j) ∪ {i} := by
      rw [← hAE, shiftEdge, if_pos h_cond]
    have hij : i ≠ j := by
      rintro rfl
      exact h_cond.2 h_cond.1
    refine ⟨?_, ?_, ?_⟩
    · rw [hE_eq]
      simp
    · rw [hE_eq]
      simp [hij.symm]
    · rw [hE_eq, erase_union_singleton_inv h_cond.1 h_cond.2]
      exact hA

theorem no_matching_shiftFamily {k : ℕ} (i j : Fin n) {𝓕 : Finset (Finset (Fin n))}
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ¬ ∃ M ⊆ shiftFamily i j 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id := by
  rintro ⟨M, hM_sub, hM_card, hM_disj⟩
  by_cases hM_in : M ⊆ 𝓕
  · exact hM ⟨M, hM_in, hM_card, hM_disj⟩
  · rcases Finset.not_subset.mp hM_in with ⟨E, hEM, hE_not⟩
    rcases mem_of_mem_shiftFamily_not_mem (hM_sub hEM) hE_not with ⟨hiE, hjE, hE'_mem⟩
    let E' : Finset (Fin n) := (E.erase i) ∪ {j}
    have hij : i ≠ j := by
      rintro rfl
      exact hjE hiE
    have h_other_mem : ∀ B ∈ M.erase E, B ∈ 𝓕 ∧ Disjoint E B ∧ i ∉ B := by
      intro B hB
      have hBM : B ∈ M := Finset.mem_of_mem_erase hB
      have hBE : B ≠ E := (Finset.mem_erase.mp hB).1
      have h_disj_EB : Disjoint E B := hM_disj hEM hBM hBE.symm
      have hiB : i ∉ B := Finset.disjoint_left.mp h_disj_EB hiE
      have hB_in : B ∈ 𝓕 := by
        by_contra hB_not
        exact hiB (mem_of_mem_shiftFamily_not_mem (hM_sub hBM) hB_not).1
      exact ⟨hB_in, h_disj_EB, hiB⟩
    by_cases h_ex_j : ∃ F ∈ M.erase E, j ∈ F
    · rcases h_ex_j with ⟨F, hF_er, hjF⟩
      have hFM : F ∈ M := Finset.mem_of_mem_erase hF_er
      rcases h_other_mem F hF_er with ⟨hF_in, h_disj_EF, hiF⟩
      let F' : Finset (Fin n) := shiftEdge i j F
      have hF'_mem : F' ∈ 𝓕 := shiftEdge_mem_of_mem_shiftFamily_of_mem (hM_sub hFM) hF_in
      have hF'_eq : F' = (F.erase j) ∪ {i} := if_pos ⟨hjF, hiF⟩
      let M₀ : Finset (Finset (Fin n)) := (M.erase E).erase F
      have hM₀_props : ∀ B ∈ M₀, B ∈ 𝓕 ∧ i ∉ B ∧ j ∉ B ∧ Disjoint E' B ∧ Disjoint F' B := by
        intro B hB
        have hB_erE : B ∈ M.erase E := Finset.mem_of_mem_erase hB
        have hBF : B ≠ F := (Finset.mem_erase.mp hB).1
        have hBM : B ∈ M := Finset.mem_of_mem_erase hB_erE
        rcases h_other_mem B hB_erE with ⟨hB_in, h_disj_EB, hiB⟩
        have h_disj_FB : Disjoint F B := hM_disj hFM hBM hBF.symm
        have hjB : j ∉ B := Finset.disjoint_left.mp h_disj_FB hjF
        have h_disj_E'B : Disjoint E' B := by
          rw [Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨h_disj_EB.mono_left (Finset.erase_subset i E), hjB⟩
        have h_disj_F'B : Disjoint F' B := by
          rw [hF'_eq, Finset.disjoint_union_left, Finset.disjoint_singleton_left]
          exact ⟨h_disj_FB.mono_left (Finset.erase_subset j F), hiB⟩
        exact ⟨hB_in, hiB, hjB, h_disj_E'B, h_disj_F'B⟩
      have h_disj_E'F' : Disjoint E' F' := by
        rw [Finset.disjoint_left]
        intro v hvE' hvF'
        rw [hF'_eq] at hvF'
        simp only [E', Finset.mem_union, Finset.mem_erase, Finset.mem_singleton] at hvE' hvF'
        rcases hvE' with ⟨hvi, hvE⟩ | rfl
        · rcases hvF' with ⟨-, hvF⟩ | rfl
          · exact Finset.disjoint_left.mp h_disj_EF hvE hvF
          · exact hvi rfl
        · rcases hvF' with ⟨hvj, -⟩ | hji
          · exact hvj rfl
          · exact hij hji.symm
      have hiF' : i ∈ F' := by
        rw [hF'_eq]
        simp
      have hjF' : j ∉ F' := by
        rw [hF'_eq]
        simp [hij.symm]
      have hjE' : j ∈ E' := by
        simp [E']
      have hF'_not_M₀ : F' ∉ M₀ := fun h ↦ (hM₀_props F' h).2.1 hiF'
      have hE'_not_ins : E' ∉ insert F' M₀ := by
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, fun h ↦ (hM₀_props E' h).2.2.1 hjE'⟩
        intro h_eq
        exact hjF' (h_eq ▸ hjE')
      let M' : Finset (Finset (Fin n)) := insert E' (insert F' M₀)
      apply hM ⟨M', ?_, ?_, ?_⟩
      · intro B hB
        simp only [M', Finset.mem_insert] at hB
        rcases hB with rfl | rfl | hB
        · exact hE'_mem
        · exact hF'_mem
        · exact (hM₀_props B hB).1
      · dsimp [M']
        rw [Finset.card_insert_of_notMem hE'_not_ins, Finset.card_insert_of_notMem hF'_not_M₀]
        have h1 : M₀.card + 1 = (M.erase E).card := Finset.card_erase_add_one hF_er
        have h2 : (M.erase E).card + 1 = M.card := Finset.card_erase_add_one hEM
        omega
      · have hM₀_disj : (M₀ : Set (Finset (Fin n))).PairwiseDisjoint id :=
          hM_disj.subset (by
            intro B hB
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hB))
        have hF'_disj : ((insert F' M₀ : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint id := by
          rw [Finset.coe_insert]
          refine hM₀_disj.insert fun B hB _ ↦ (hM₀_props B hB).2.2.2.2
        dsimp [M']
        rw [Finset.coe_insert]
        refine hF'_disj.insert fun B hB _ ↦ ?_
        simp only [Finset.mem_coe, Finset.mem_insert] at hB
        rcases hB with rfl | hB
        · exact h_disj_E'F'
        · exact (hM₀_props B hB).2.2.2.1
    · push Not at h_ex_j
      let M₀ : Finset (Finset (Fin n)) := M.erase E
      have hM₀_disj_E' : ∀ B ∈ M₀, Disjoint E' B := by
        intro B hB
        rcases h_other_mem B hB with ⟨-, h_disj_EB, -⟩
        rw [Finset.disjoint_union_left, Finset.disjoint_singleton_left]
        exact ⟨h_disj_EB.mono_left (Finset.erase_subset i E), h_ex_j B hB⟩
      have hjE' : j ∈ E' := by simp [E']
      have hE'_not_M₀ : E' ∉ M₀ := fun h ↦ h_ex_j E' h hjE'
      let M' : Finset (Finset (Fin n)) := insert E' M₀
      apply hM ⟨M', ?_, ?_, ?_⟩
      · intro B hB
        simp only [M', Finset.mem_insert] at hB
        rcases hB with rfl | hB
        · exact hE'_mem
        · exact (h_other_mem B hB).1
      · dsimp [M']
        rw [Finset.card_insert_of_notMem hE'_not_M₀, Finset.card_erase_add_one hEM, hM_card]
      · have hM₀_disj : (M₀ : Set (Finset (Fin n))).PairwiseDisjoint id :=
          hM_disj.subset (Finset.erase_subset E M)
        dsimp [M']
        rw [Finset.coe_insert]
        exact hM₀_disj.insert fun B hB _ ↦ hM₀_disj_E' B hB

/-- Vertex-sum potential of an edge. -/
def edgePotential (A : Finset (Fin n)) : ℕ :=
  ∑ v ∈ A, v.val

/-- Total vertex-sum potential of a family of edges. -/
def familyPotential (𝓕 : Finset (Finset (Fin n))) : ℕ :=
  ∑ A ∈ 𝓕, edgePotential A

lemma edgePotential_shiftEdge_lt {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (h : j ∈ A ∧ i ∉ A) :
    edgePotential (shiftEdge i j A) < edgePotential A := by
  unfold edgePotential shiftEdge
  rw [if_pos h, erase_union_singleton_eq_insert, Finset.sum_insert]
  · have h_er := Finset.add_sum_erase A (fun v ↦ v.val) h.1
    have hij_val : i.val < j.val := hij
    omega
  · simp [h.2]

lemma edgePotential_shiftEdge_le {i j : Fin n} (hij : i < j) (A : Finset (Fin n)) :
    edgePotential (shiftEdge i j A) ≤ edgePotential A := by
  by_cases h : j ∈ A ∧ i ∉ A
  · exact Nat.le_of_lt (edgePotential_shiftEdge_lt hij h)
  · unfold shiftEdge
    rw [if_neg h]

lemma familyPotential_shiftFamily_lt {i j : Fin n} (hij : i < j) {𝓕 : Finset (Finset (Fin n))}
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ 𝓕) (hA₀_not : shiftEdge i j A₀ ∉ 𝓕) :
    familyPotential (shiftFamily i j 𝓕) < familyPotential 𝓕 := by
  unfold familyPotential shiftFamily
  rw [Finset.sum_image (injOn_shiftFamily_fn i j 𝓕)]
  apply Finset.sum_lt_sum
  · intro A _
    split_ifs
    · exact le_rfl
    · exact edgePotential_shiftEdge_le hij A
  · refine ⟨A₀, hA₀, ?_⟩
    rw [if_neg hA₀_not]
    have h_cond : j ∈ A₀ ∧ i ∉ A₀ := by
      by_contra hc
      have h_id : shiftEdge i j A₀ = A₀ := if_neg hc
      rw [h_id] at hA₀_not
      exact hA₀_not hA₀
    exact edgePotential_shiftEdge_lt hij h_cond

theorem exists_shifted_family {n r k : ℕ} (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : 𝓕 ⊆ Finset.univ.powersetCard r)
    (hM : ¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) :
    ∃ 𝓕' : Finset (Finset (Fin n)),
      𝓕' ⊆ Finset.univ.powersetCard r ∧
      𝓕'.card = 𝓕.card ∧
      IsShifted 𝓕' ∧
      (¬ ∃ M ⊆ 𝓕', M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) := by
  suffices ∀ m : ℕ, ∀ 𝓕 : Finset (Finset (Fin n)),
      familyPotential 𝓕 = m →
      𝓕 ⊆ Finset.univ.powersetCard r →
      (¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) →
      ∃ 𝓕' : Finset (Finset (Fin n)),
        𝓕' ⊆ Finset.univ.powersetCard r ∧
        𝓕'.card = 𝓕.card ∧
        IsShifted 𝓕' ∧
        (¬ ∃ M ⊆ 𝓕', M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) by
    exact this (familyPotential 𝓕) 𝓕 rfl h𝓕 hM
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro 𝓕 hm h𝓕 hM
    by_cases hShift : IsShifted 𝓕
    · exact ⟨𝓕, h𝓕, rfl, hShift, hM⟩
    · unfold IsShifted at hShift
      push Not at hShift
      rcases hShift with ⟨i, j, hij, A₀, hA₀, hA₀_not⟩
      let 𝓕₁ := shiftFamily i j 𝓕
      have h_lt : familyPotential 𝓕₁ < m := by
        rw [← hm]
        exact familyPotential_shiftFamily_lt hij hA₀ hA₀_not
      rcases ih (familyPotential 𝓕₁) h_lt 𝓕₁ rfl
        (shiftFamily_subset_powersetCard i j h𝓕)
        (no_matching_shiftFamily i j hM) with ⟨𝓕', h𝓕'_sub, h𝓕'_card, h𝓕'_shift, h𝓕'_noM⟩
      rw [card_shiftFamily] at h𝓕'_card
      exact ⟨𝓕', h𝓕'_sub, h𝓕'_card, h𝓕'_shift, h𝓕'_noM⟩

theorem f_le_of_shifted_finset_bound {n r k B : ℕ}
    (hB : ∀ 𝓕 : Finset (Finset (Fin n)),
      𝓕 ⊆ Finset.univ.powersetCard r →
      IsShifted 𝓕 →
      (¬ ∃ M ⊆ 𝓕, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id) →
      𝓕.card ≤ B) :
    fAux n r k ≤ B := by
  apply f_le_of_finset_bound
  intro 𝓕 h𝓕 hM
  rcases exists_shifted_family 𝓕 h𝓕 hM with ⟨𝓕', h𝓕', hcard, hShift, hM'⟩
  rw [← hcard]
  exact hB 𝓕' h𝓕' hShift hM'

/-- Prefix count of vertices `< ℓ` across a `k`-tuple of edges `F`. -/
def prefixCount {k : ℕ} (F : Fin k → Finset (Fin n)) (ℓ : ℕ) : ℕ :=
  ∑ t : Fin k, ((F t).filter (fun v : Fin n ↦ v.val < ℓ)).card

/-- Number of edges in the `k`-tuple `F` containing a vertex with value `x`. -/
def vertexMult {k : ℕ} (F : Fin k → Finset (Fin n)) (x : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin k ↦ ∃ v ∈ F t, v.val = x)).card

/-- Total vertex-sum potential of a `k`-tuple of edges `F`. -/
def tuplePotential {k : ℕ} (F : Fin k → Finset (Fin n)) : ℕ :=
  ∑ t : Fin k, edgePotential (F t)

lemma card_filter_val_eq (A : Finset (Fin n)) (x : ℕ) :
    (A.filter (fun v : Fin n ↦ v.val = x)).card = if ∃ v ∈ A, v.val = x then 1 else 0 := by
  split_ifs with h
  · rcases h with ⟨v₀, hv₀A, hv₀x⟩
    have h_eq : A.filter (fun v : Fin n ↦ v.val = x) = {v₀} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hvx⟩
        exact Fin.ext (hvx.trans hv₀x.symm)
      · rintro rfl
        exact ⟨hv₀A, hv₀x⟩
    rw [h_eq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hvA hvx
    exact h ⟨v, hvA, hvx⟩

lemma card_filter_val_lt_succ (A : Finset (Fin n)) (x : ℕ) :
    (A.filter (fun v : Fin n ↦ v.val < x + 1)).card =
      (A.filter (fun v : Fin n ↦ v.val < x)).card +
      (A.filter (fun v : Fin n ↦ v.val = x)).card := by
  have h_union : A.filter (fun v : Fin n ↦ v.val < x + 1) =
      A.filter (fun v : Fin n ↦ v.val < x) ∪ A.filter (fun v : Fin n ↦ v.val = x) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hv : v ∈ A <;> simp [hv]
    omega
  have h_disj : Disjoint (A.filter (fun v : Fin n ↦ v.val < x))
      (A.filter (fun v : Fin n ↦ v.val = x)) := by
    rw [Finset.disjoint_filter]
    intro v _ hlt heq
    omega
  rw [h_union, Finset.card_union_of_disjoint h_disj]

lemma prefixCount_zero {k : ℕ} (F : Fin k → Finset (Fin n)) : prefixCount F 0 = 0 := by
  unfold prefixCount
  simp

lemma prefixCount_succ {k : ℕ} (F : Fin k → Finset (Fin n)) (x : ℕ) :
    prefixCount F (x + 1) = prefixCount F x + vertexMult F x := by
  unfold prefixCount vertexMult
  simp_rw [card_filter_val_lt_succ, Finset.sum_add_distrib, card_filter_val_eq]
  rw [Finset.card_filter]

lemma prefixCount_eq_sum_vertexMult {k : ℕ} (F : Fin k → Finset (Fin n)) (ℓ : ℕ) :
    prefixCount F ℓ = ∑ x ∈ Finset.range ℓ, vertexMult F x := by
  induction ℓ with
  | zero => simp [prefixCount_zero]
  | succ ℓ ih => rw [prefixCount_succ, ih, Finset.sum_range_succ]

lemma two_le_vertexMult_of_mem {k : ℕ} {F : Fin k → Finset (Fin n)} {a b : Fin k}
    (hab : a ≠ b) {w : Fin n} (hwa : w ∈ F a) (hwb : w ∈ F b) :
    2 ≤ vertexMult F w.val := by
  unfold vertexMult
  have h_sub : ({a, b} : Finset (Fin k)) ⊆
      Finset.univ.filter (fun t : Fin k ↦ ∃ v ∈ F t, v.val = w.val) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ht with rfl | rfl
    · exact ⟨w, hwa, rfl⟩
    · exact ⟨w, hwb, rfl⟩
  have h_card : ({a, b} : Finset (Fin k)).card = 2 := Finset.card_pair hab
  rw [← h_card]
  exact Finset.card_le_card h_sub

lemma prefixCount_le_mul {r k : ℕ} {FGF : Finset (Finset (Fin n))}
    (h𝓕 : FGF ⊆ Finset.univ.powersetCard r) {F : Fin k → Finset (Fin n)}
    (hF : ∀ t : Fin k, F t ∈ FGF) (ℓ : ℕ) :
    prefixCount F ℓ ≤ r * k := by
  unfold prefixCount
  have h_le : ∑ t : Fin k, ((F t).filter (fun v : Fin n ↦ v.val < ℓ)).card ≤
      ∑ t : Fin k, (F t).card :=
    Finset.sum_le_sum fun t _ ↦ Finset.card_filter_le _ _
  have h_eq : ∑ t : Fin k, (F t).card = k * r := by
    have h_congr : ∑ t : Fin k, (F t).card = ∑ _ : Fin k, r := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact (Finset.mem_powersetCard.mp (h𝓕 (hF t))).2
    rw [h_congr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h_comm : k * r = r * k := mul_comm k r
  omega

lemma filter_shiftEdge_eq_of_le {u w : Fin n} (huw : u < w) {A : Finset (Fin n)}
    (hw : w ∈ A) (hu : u ∉ A) {ℓ : ℕ} (hℓ : ℓ ≤ u.val) :
    (shiftEdge u w A).filter (fun v : Fin n ↦ v.val < ℓ) =
      A.filter (fun v : Fin n ↦ v.val < ℓ) := by
  have huw_val : u.val < w.val := huw
  rw [shiftEdge, if_pos ⟨hw, hu⟩]
  ext v
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hvA⟩ | rfl, hvℓ⟩
    · exact ⟨hvA, hvℓ⟩
    · omega
  · rintro ⟨hvA, hvℓ⟩
    refine ⟨Or.inl ⟨?_, hvA⟩, hvℓ⟩
    rintro rfl
    omega

lemma card_filter_shiftEdge_eq_of_gt {u w : Fin n} (huw : u < w) {A : Finset (Fin n)}
    (hw : w ∈ A) (hu : u ∉ A) {ℓ : ℕ} (hℓ : w.val < ℓ) :
    ((shiftEdge u w A).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      (A.filter (fun v : Fin n ↦ v.val < ℓ)).card := by
  have huw_val : u.val < w.val := huw
  have h_eq : (shiftEdge u w A).filter (fun v : Fin n ↦ v.val < ℓ) =
      insert u ((A.filter (fun v : Fin n ↦ v.val < ℓ)).erase w) := by
    rw [shiftEdge, if_pos ⟨hw, hu⟩]
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨hvw, hvA⟩ | rfl, hvℓ⟩
      · exact Or.inr ⟨hvw, hvA, hvℓ⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hvw, hvA, hvℓ⟩)
      · exact ⟨Or.inr rfl, by omega⟩
      · exact ⟨Or.inl ⟨hvw, hvA⟩, hvℓ⟩
  have hu_not : u ∉ (A.filter (fun v : Fin n ↦ v.val < ℓ)).erase w := by
    simp [hu]
  have hw_mem : w ∈ A.filter (fun v : Fin n ↦ v.val < ℓ) := by
    simp [hw, hℓ]
  rw [h_eq, Finset.card_insert_of_notMem hu_not, Finset.card_erase_add_one hw_mem]

lemma card_filter_shiftEdge_eq_of_between {u w : Fin n} {A : Finset (Fin n)}
    (hw : w ∈ A) (hu : u ∉ A) {ℓ : ℕ} (huℓ : u.val < ℓ) (hℓw : ℓ ≤ w.val) :
    ((shiftEdge u w A).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      (A.filter (fun v : Fin n ↦ v.val < ℓ)).card + 1 := by
  have h_eq : (shiftEdge u w A).filter (fun v : Fin n ↦ v.val < ℓ) =
      insert u (A.filter (fun v : Fin n ↦ v.val < ℓ)) := by
    rw [shiftEdge, if_pos ⟨hw, hu⟩]
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨_, hvA⟩ | rfl, hvℓ⟩
      · exact Or.inr ⟨hvA, hvℓ⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hvA, hvℓ⟩)
      · exact ⟨Or.inr rfl, huℓ⟩
      · refine ⟨Or.inl ⟨?_, hvA⟩, hvℓ⟩
        rintro rfl
        omega
  have hu_not : u ∉ A.filter (fun v : Fin n ↦ v.val < ℓ) := by
    simp [hu]
  rw [h_eq, Finset.card_insert_of_notMem hu_not]

lemma prefixCount_update_shiftEdge_eq_of_le {k : ℕ} (F : Fin k → Finset (Fin n)) (a : Fin k)
    {u w : Fin n} (huw : u < w) (hw : w ∈ F a) (hu : u ∉ F a) {ℓ : ℕ} (hℓ : ℓ ≤ u.val) :
    prefixCount (Function.update F a (shiftEdge u w (F a))) ℓ = prefixCount F ℓ := by
  unfold prefixCount
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hta : t = a
  · subst hta
    rw [Function.update_self, filter_shiftEdge_eq_of_le huw hw hu hℓ]
  · rw [Function.update_of_ne hta]

lemma prefixCount_update_shiftEdge_eq_of_gt {k : ℕ} (F : Fin k → Finset (Fin n)) (a : Fin k)
    {u w : Fin n} (huw : u < w) (hw : w ∈ F a) (hu : u ∉ F a) {ℓ : ℕ} (hℓ : w.val < ℓ) :
    prefixCount (Function.update F a (shiftEdge u w (F a))) ℓ = prefixCount F ℓ := by
  unfold prefixCount
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hta : t = a
  · subst hta
    rw [Function.update_self, card_filter_shiftEdge_eq_of_gt huw hw hu hℓ]
  · rw [Function.update_of_ne hta]

lemma prefixCount_update_shiftEdge_eq_of_between {k : ℕ} (F : Fin k → Finset (Fin n)) (a : Fin k)
    {u w : Fin n} (hw : w ∈ F a) (hu : u ∉ F a) {ℓ : ℕ} (huℓ : u.val < ℓ) (hℓw : ℓ ≤ w.val) :
    prefixCount (Function.update F a (shiftEdge u w (F a))) ℓ = prefixCount F ℓ + 1 := by
  unfold prefixCount
  have h_congr : ∑ t : Fin k,
      ((Function.update F a (shiftEdge u w (F a)) t).filter (fun v : Fin n ↦ v.val < ℓ)).card =
      ∑ t : Fin k, (((F t).filter (fun v : Fin n ↦ v.val < ℓ)).card + if t = a then 1 else 0) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hta : t = a
    · subst hta
      rw [Function.update_self, if_pos rfl, card_filter_shiftEdge_eq_of_between hw hu huℓ hℓw]
    · rw [Function.update_of_ne hta, if_neg hta, add_zero]
  rw [h_congr, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a]
  simp

lemma tuplePotential_update_shiftEdge_lt {k : ℕ} (F : Fin k → Finset (Fin n)) (a : Fin k)
    {u w : Fin n} (huw : u < w) (hw : w ∈ F a) (hu : u ∉ F a) :
    tuplePotential (Function.update F a (shiftEdge u w (F a))) < tuplePotential F := by
  unfold tuplePotential
  apply Finset.sum_lt_sum
  · intro t _
    by_cases hta : t = a
    · subst hta
      rw [Function.update_self]
      exact edgePotential_shiftEdge_le huw (F t)
    · rw [Function.update_of_ne hta]
  · refine ⟨a, Finset.mem_univ a, ?_⟩
    rw [Function.update_self]
    exact edgePotential_shiftEdge_lt huw ⟨hw, hu⟩

theorem shifted_matching_prefix_bound {n r k : ℕ} (hr : 0 < r) (FGF : Finset (Finset (Fin n)))
    (h𝓕 : FGF ⊆ Finset.univ.powersetCard r) (hShift : IsShifted FGF)
    (hM : ¬ ∃ M ⊆ FGF, M.card = k ∧ (M : Set (Finset (Fin n))).PairwiseDisjoint id)
    (F : Fin k → Finset (Fin n)) (hF : ∀ t : Fin k, F t ∈ FGF) :
    ∃ ℓ : ℕ, ℓ ≤ r * k - 1 ∧ ℓ < ∑ t : Fin k, ((F t).filter (fun v : Fin n ↦ v.val < ℓ)).card := by
  suffices ∀ m : ℕ, ∀ F : Fin k → Finset (Fin n),
      tuplePotential F = m →
      (∀ t : Fin k, F t ∈ FGF) →
      ¬ (∀ ℓ ≤ r * k - 1, prefixCount F ℓ ≤ ℓ) by
    by_contra h_all
    push Not at h_all
    exact this (tuplePotential F) F rfl hF h_all
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F hm hF h_le
    by_cases h_disj : ∀ a b : Fin k, a ≠ b → Disjoint (F a) (F b)
    · have h_inj : Function.Injective F := by
        intro a b hab_eq
        by_contra hab_ne
        have h_d : Disjoint (F a) (F a) := hab_eq ▸ h_disj a b hab_ne
        have h_emp : F a = ∅ := disjoint_self.mp h_d
        have h_card : (F a).card = r := (Finset.mem_powersetCard.mp (h𝓕 (hF a))).2
        rw [h_emp, Finset.card_empty] at h_card
        omega
      let M : Finset (Finset (Fin n)) := Finset.univ.image F
      apply hM ⟨M, ?_, ?_, ?_⟩
      · intro E hE
        rcases Finset.mem_image.mp hE with ⟨t, -, rfl⟩
        exact hF t
      · dsimp [M]
        rw [Finset.card_image_of_injective _ h_inj, Finset.card_fin]
      · rintro A hA B hB hAB
        simp only [M, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hA hB
        rcases hA with ⟨a, rfl⟩
        rcases hB with ⟨b, rfl⟩
        exact h_disj a b (fun h ↦ hAB (h ▸ rfl))
    · push Not at h_disj
      rcases h_disj with ⟨a, b, hab, h_not_disj⟩
      rw [Finset.not_disjoint_iff] at h_not_disj
      rcases h_not_disj with ⟨w, hwa, hwb⟩
      have hw_mult : 2 ≤ vertexMult F w.val := two_le_vertexMult_of_mem hab hwa hwb
      have hw_succ_eq : prefixCount F (w.val + 1) = prefixCount F w.val + vertexMult F w.val :=
        prefixCount_succ F w.val
      have hw_succ_le : prefixCount F (w.val + 1) ≤ w.val + 1 := by
        by_cases hw_rk : w.val + 1 ≤ r * k - 1
        · exact h_le (w.val + 1) hw_rk
        · have h_mul := prefixCount_le_mul h𝓕 hF (w.val + 1)
          omega
      have hw_prefix_lt : prefixCount F w.val + 1 ≤ w.val := by omega
      let S : Finset ℕ := (Finset.range w.val).filter (fun x ↦ vertexMult F x = 0)
      have hS_nonempty : S.Nonempty := by
        by_contra hS_emp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hS_emp
        have h_ge : ∑ x ∈ Finset.range w.val, 1 ≤ ∑ x ∈ Finset.range w.val, vertexMult F x := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hx_ne : vertexMult F x ≠ 0 := hS_emp hx
          omega
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
          ← prefixCount_eq_sum_vertexMult] at h_ge
        omega
      let u_val : ℕ := S.max' hS_nonempty
      have hu_mem : u_val ∈ S := Finset.max'_mem S hS_nonempty
      simp only [S, Finset.mem_filter, Finset.mem_range] at hu_mem
      have hu_lt_w : u_val < w.val := hu_mem.1
      have hu_mult_zero : vertexMult F u_val = 0 := hu_mem.2
      let u : Fin n := ⟨u_val, Nat.lt_trans hu_lt_w w.isLt⟩
      have huw : u < w := hu_lt_w
      have hu_not_mem : ∀ t : Fin k, u ∉ F t := by
        intro t hu_in
        have h_pos : 0 < vertexMult F u_val := by
          unfold vertexMult
          exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨u, hu_in, rfl⟩⟩⟩
        omega
      have h_mult_pos_between : ∀ x : ℕ, u.val < x → x < w.val → 1 ≤ vertexMult F x := by
        intro x hux hxw
        by_contra hx0
        have hx_zero : vertexMult F x = 0 := by omega
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxw, hx_zero⟩
        have hx_le : x ≤ u_val := Finset.le_max' S x hxS
        change u_val < x at hux
        omega
      have h_prefix_between : ∀ ℓ : ℕ, u.val < ℓ → ℓ ≤ w.val → prefixCount F ℓ + 1 ≤ ℓ := by
        intro ℓ huℓ hℓw
        have hw_split : w.val = ℓ + (w.val - ℓ) := (Nat.add_sub_of_le hℓw).symm
        have h_sum_split : prefixCount F w.val =
            prefixCount F ℓ + ∑ i ∈ Finset.range (w.val - ℓ), vertexMult F (ℓ + i) := by
          conv_lhs =>
            rw [prefixCount_eq_sum_vertexMult F w.val, hw_split, Finset.sum_range_add,
              ← prefixCount_eq_sum_vertexMult F ℓ]
        have h_tail_ge : w.val - ℓ ≤ ∑ i ∈ Finset.range (w.val - ℓ), vertexMult F (ℓ + i) := by
          have h_le_sum : ∑ _ ∈ Finset.range (w.val - ℓ), 1 ≤
              ∑ i ∈ Finset.range (w.val - ℓ), vertexMult F (ℓ + i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact h_mult_pos_between (ℓ + i) (by omega) (by omega)
          simpa using h_le_sum
        omega
      let F' : Fin k → Finset (Fin n) := Function.update F a (shiftEdge u w (F a))
      have hF'_mem : ∀ t : Fin k, F' t ∈ FGF := by
        intro t
        by_cases hta : t = a
        · subst hta
          dsimp [F']
          rw [Function.update_self]
          exact hShift u w huw (F t) (hF t)
        · dsimp [F']
          rw [Function.update_of_ne hta]
          exact hF t
      have hF'_pot : tuplePotential F' < m := by
        rw [← hm]
        exact tuplePotential_update_shiftEdge_lt F a huw hwa (hu_not_mem a)
      have hF'_le : ∀ ℓ ≤ r * k - 1, prefixCount F' ℓ ≤ ℓ := by
        intro ℓ hℓ_rk
        by_cases h1 : ℓ ≤ u.val
        · rw [prefixCount_update_shiftEdge_eq_of_le F a huw hwa (hu_not_mem a) h1]
          exact h_le ℓ hℓ_rk
        · by_cases h2 : w.val < ℓ
          · rw [prefixCount_update_shiftEdge_eq_of_gt F a huw hwa (hu_not_mem a) h2]
            exact h_le ℓ hℓ_rk
          · rw [prefixCount_update_shiftEdge_eq_of_between F a hwa (hu_not_mem a)
              (by omega) (by omega)]
            exact h_prefix_between ℓ (by omega) (by omega)
      exact ih (tuplePotential F') hF'_pot F' rfl hF'_mem hF'_le

end Erdos1020
