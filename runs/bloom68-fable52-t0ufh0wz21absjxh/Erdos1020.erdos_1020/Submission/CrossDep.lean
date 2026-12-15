import Submission.ShadowThm

/-!
# Erdős 1020: a weighted inequality for nested cross-dependent families

If `G 0 ⊇ G 1 ⊇ … ⊇ G s` are families of `l`-subsets of a finite type with at least `(2s+1)l`
points, and there is no choice of pairwise disjoint `D i ∈ G i`, then
`∑_{i<s} |G i| + (s+1) |G s| ≤ s * choose N l`.  (Frankl 2013.)
-/

namespace Erdos1020

open Finset

section CrossDep

/-- greedy system of distinct representatives -/
lemma exists_sdr {β : Type*} [DecidableEq β] (ℬ : Finset β) :
    ∀ (s : ℕ) (K : ℕ → Finset β), (∀ t ≤ s, t + 1 ≤ (ℬ.filter (fun X => X ∈ K t)).card) →
    ∃ D : ℕ → β, (∀ t ≤ s, D t ∈ ℬ ∧ D t ∈ K t) ∧ (∀ t ≤ s, ∀ u ≤ s, t ≠ u → D t ≠ D u) := by
  intro s
  induction s with
  | zero =>
    intro K hK
    obtain ⟨X, hX⟩ : (ℬ.filter (fun X => X ∈ K 0)).Nonempty := card_pos.mp (hK 0 le_rfl)
    refine ⟨fun _ => X, ?_, ?_⟩
    · intro t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact mem_filter.mp hX
    · intro t ht u hu hne
      omega
  | succ s ih =>
    intro K hK
    obtain ⟨D, hD, hDne⟩ := ih K (fun t ht => hK t (by omega))
    have hlt : ((range (s + 1)).image D).card <
        (ℬ.filter (fun X => X ∈ K (s + 1))).card := by
      have h1 : ((range (s + 1)).image D).card ≤ s + 1 := by
        calc ((range (s + 1)).image D).card ≤ (range (s + 1)).card := card_image_le
          _ = s + 1 := card_range _
      have h2 := hK (s + 1) le_rfl
      omega
    obtain ⟨X, hX, hXn⟩ := exists_mem_notMem_of_card_lt_card hlt
    have hXD : ∀ u ≤ s, X ≠ D u := by
      intro u hu h
      exact hXn (mem_image.mpr ⟨u, mem_range.mpr (by omega), h.symm⟩)
    refine ⟨Function.update D (s + 1) X, ?_, ?_⟩
    · intro t ht
      by_cases hts : t = s + 1
      · subst hts
        rw [Function.update_self]
        exact mem_filter.mp hX
      · rw [Function.update_of_ne hts]
        exact hD t (by omega)
    · intro t ht u hu hne
      by_cases hts : t = s + 1
      · subst hts
        have hus : u ≠ s + 1 := fun h => hne h.symm
        rw [Function.update_self, Function.update_of_ne hus]
        exact hXD u (by omega)
      · by_cases hus : u = s + 1
        · subst hus
          rw [Function.update_self, Function.update_of_ne hts]
          exact fun h => hXD t (by omega) h.symm
        · rw [Function.update_of_ne hts, Function.update_of_ne hus]
          exact hDne t (by omega) u (by omega) hne

lemma pointwise_bound {α : Type*} [DecidableEq α] (s : ℕ) (ℬ : Finset (Finset α))
    (hℬc : ℬ.card = 2 * s + 1) (hℬd : (ℬ : Set (Finset α)).PairwiseDisjoint id)
    (H : ℕ → Finset (Finset α)) (hnest : ∀ i j, i ≤ j → j ≤ s → H j ⊆ H i)
    (hcross : ¬ ∃ D : ℕ → Finset α, (∀ i ≤ s, D i ∈ H i) ∧
      (∀ i ≤ s, ∀ j ≤ s, i ≠ j → Disjoint (D i) (D j))) :
    ∑ i ∈ range s, (ℬ.filter (fun B => B ∈ H i)).card +
      (s + 1) * (ℬ.filter (fun B => B ∈ H s)).card ≤ s * (2 * s + 1) := by
  have hj : ∃ j ≤ s, (ℬ.filter (fun B => B ∈ H j)).card ≤ s - j := by
    by_contra hcon
    push Not at hcon
    obtain ⟨D, hD, hDne⟩ := exists_sdr ℬ s (fun t => H (s - t)) (fun t ht => by
      have := hcon (s - t) (by omega)
      omega)
    apply hcross
    refine ⟨fun i => D (s - i), ?_, ?_⟩
    · intro i hi
      have h := (hD (s - i) (by omega)).2
      rwa [Nat.sub_sub_self hi] at h
    · intro i hi j hj hne
      have h1 := (hD (s - i) (by omega)).1
      have h2 := (hD (s - j) (by omega)).1
      have h3 := hDne (s - i) (by omega) (s - j) (by omega) (by omega)
      exact hℬd (mem_coe.mpr h1) (mem_coe.mpr h2) h3
  obtain ⟨j, hjs, hbj⟩ := hj
  have hall : ∀ i, (ℬ.filter (fun B => B ∈ H i)).card ≤ 2 * s + 1 := by
    intro i
    rw [← hℬc]
    exact card_filter_le _ _
  have hbig : ∀ i, j ≤ i → i ≤ s → (ℬ.filter (fun B => B ∈ H i)).card ≤ s - j := by
    intro i hji his
    refine le_trans (card_le_card ?_) hbj
    intro B hB
    obtain ⟨hB1, hB2⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hB1, hnest j i hji his hB2⟩
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun i => (ℬ.filter (fun B => B ∈ H i)).card) hjs
  have hs1 : ∑ i ∈ range j, (ℬ.filter (fun B => B ∈ H i)).card ≤ j * (2 * s + 1) := by
    have h := Finset.sum_le_card_nsmul (range j)
      (fun i => (ℬ.filter (fun B => B ∈ H i)).card) (2 * s + 1) (fun i _ => hall i)
    simpa using h
  have hs2 : ∑ i ∈ Ico j s, (ℬ.filter (fun B => B ∈ H i)).card ≤ (s - j) * (s - j) := by
    have h := Finset.sum_le_card_nsmul (Ico j s)
      (fun i => (ℬ.filter (fun B => B ∈ H i)).card) (s - j)
      (fun i hi => hbig i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le)
    simpa using h
  have hs3 : (s + 1) * (ℬ.filter (fun B => B ∈ H s)).card ≤ (s + 1) * (s - j) :=
    Nat.mul_le_mul_left _ (hbig s hjs le_rfl)
  obtain ⟨d, rfl⟩ : ∃ d, s = j + d := ⟨s - j, by omega⟩
  have hd : j + d - j = d := by omega
  rw [hd] at hs2 hs3
  have key : (j + d) * (2 * (j + d) + 1) =
      j * (2 * (j + d) + 1) + d * d + (j + d + 1) * d + j * d := by ring
  have h0 := Nat.zero_le (j * d)
  omega

lemma exists_blocks {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ) (hl : 1 ≤ l) :
    ∀ m : ℕ, m * l ≤ Fintype.card α → ∃ ℬ : Finset (Finset α), ℬ.card = m ∧
      (∀ B ∈ ℬ, B.card = l) ∧ (ℬ : Set (Finset α)).PairwiseDisjoint id := by
  intro m
  induction m with
  | zero => intro _; exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨ℬ, hc, hsz, hd⟩ := ih (le_trans (Nat.mul_le_mul_right l (Nat.le_succ m)) hm)
    have hU : (ℬ.biUnion id).card ≤ m * l := by
      have hall : ∀ B ∈ ℬ, (id B).card = l := hsz
      calc (ℬ.biUnion id).card ≤ ∑ B ∈ ℬ, (id B).card := card_biUnion_le
        _ = ∑ B ∈ ℬ, l := sum_congr rfl hall
        _ = m * l := by rw [sum_const, hc, smul_eq_mul]
    have hfree : l ≤ (univ \ ℬ.biUnion id).card := by
      have h1 := le_card_sdiff (ℬ.biUnion id) (univ : Finset α)
      rw [card_univ] at h1
      have h2 : (m + 1) * l = m * l + l := by ring
      omega
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq hfree
    have hBd : Disjoint B (ℬ.biUnion id) := Disjoint.mono_left hB sdiff_disjoint
    have hne : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨hnm, hpd⟩ := insert_matching hd hBd hne
    refine ⟨insert B ℬ, by rw [card_insert_of_notMem hnm, hc], ?_, hpd⟩
    intro C hC
    rcases mem_insert.mp hC with rfl | hC
    · exact hBc
    · exact hsz C hC

lemma card_filter_perm_le' {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    {B B' A A' : Finset α}
    (hB : B.card = l) (hB' : B'.card = l) (hA : A.card = l) (hA' : A'.card = l) :
    (univ.filter (fun σ : Equiv.Perm α => B.image σ = A)).card ≤
    (univ.filter (fun σ : Equiv.Perm α => B'.image σ = A')).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_image (hA.trans hA'.symm)
  obtain ⟨ρ, hρ⟩ := exists_perm_image (hB'.trans hB.symm)
  apply Finset.card_le_card_of_injOn (fun σ => τ * σ * ρ)
  · intro σ hσ
    have hσ' : B.image σ = A := by simpa using hσ
    have hgoal : B'.image (τ * σ * ρ) = A' := by
      rw [← hτ, ← hσ', ← hρ, Finset.image_image, Finset.image_image]
      rfl
    simpa using hgoal
  · intro σ _ σ' _ h
    simpa using h

theorem cross_weighted {α : Type*} [Fintype α] [DecidableEq α] (s l : ℕ) (hl : 1 ≤ l)
    (hN : (2 * s + 1) * l ≤ Fintype.card α)
    (G : ℕ → Finset (Finset α))
    (hsz : ∀ i ≤ s, ∀ A ∈ G i, A.card = l)
    (hnest : ∀ i j, i ≤ j → j ≤ s → G j ⊆ G i)
    (hcross : ¬ ∃ D : ℕ → Finset α, (∀ i ≤ s, D i ∈ G i) ∧
      (∀ i ≤ s, ∀ j ≤ s, i ≠ j → Disjoint (D i) (D j))) :
    ∑ i ∈ range s, (G i).card + (s + 1) * (G s).card ≤ s * (Fintype.card α).choose l := by
  classical
  obtain ⟨ℬ, hℬc, hℬsz, hℬd⟩ := exists_blocks (α := α) l hl (2 * s + 1) hN
  have hσ : ∀ σ : Equiv.Perm α,
      ∑ i ∈ range s, (ℬ.filter (fun B => B.image σ ∈ G i)).card +
        (s + 1) * (ℬ.filter (fun B => B.image σ ∈ G s)).card ≤ s * (2 * s + 1) := by
    intro σ
    have h := pointwise_bound s ℬ hℬc hℬd
      (fun i => univ.filter (fun B : Finset α => B.image σ ∈ G i))
      (fun i j hij hjs B hB => by
        rw [mem_filter] at hB ⊢
        exact ⟨hB.1, hnest i j hij hjs hB.2⟩)
      (by
        rintro ⟨D, hD, hDd⟩
        apply hcross
        refine ⟨fun i => (D i).image σ, fun i hi => ?_, fun i hi j hj hne => ?_⟩
        · exact (mem_filter.mp (hD i hi)).2
        · exact (disjoint_image σ.injective).mpr (hDd i hi j hj hne))
    simpa using h
  obtain ⟨B₀, hB₀⟩ : ℬ.Nonempty := card_pos.mp (by omega)
  set c : ℕ := (univ.filter (fun σ : Equiv.Perm α => B₀.image σ = B₀)).card with hc
  have hcount : ∀ B ∈ ℬ, ∀ A : Finset α, A.card = l →
      (univ.filter (fun σ : Equiv.Perm α => B.image σ = A)).card = c := by
    intro B hB A hA
    exact le_antisymm (card_filter_perm_le' (hℬsz B hB) (hℬsz B₀ hB₀) hA (hℬsz B₀ hB₀))
      (card_filter_perm_le' (hℬsz B₀ hB₀) (hℬsz B hB) (hℬsz B₀ hB₀) hA)
  have hS : ∀ 𝒳 : Finset (Finset α), (∀ A ∈ 𝒳, A.card = l) →
      ∑ σ : Equiv.Perm α, (ℬ.filter (fun B => B.image σ ∈ 𝒳)).card =
        (2 * s + 1) * (𝒳.card * c) := by
    intro 𝒳 h𝒳
    have h1 : ∑ σ : Equiv.Perm α, (ℬ.filter (fun B => B.image σ ∈ 𝒳)).card =
        ∑ B ∈ ℬ, (univ.filter (fun σ : Equiv.Perm α => B.image σ ∈ 𝒳)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∀ B ∈ ℬ, (univ.filter (fun σ : Equiv.Perm α => B.image σ ∈ 𝒳)).card =
        𝒳.card * c := by
      intro B hB
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun σ : Equiv.Perm α => B.image σ)
        (s := univ.filter (fun σ : Equiv.Perm α => B.image σ ∈ 𝒳))
        (t := 𝒳) (by
          intro σ hσ
          have hσ' := hσ
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ'
          exact Finset.mem_coe.mpr hσ')
      rw [hfib]
      have h3 : ∀ A ∈ 𝒳, ((univ.filter (fun σ : Equiv.Perm α => B.image σ ∈ 𝒳)).filter
          (fun σ : Equiv.Perm α => B.image σ = A)).card = c := by
        intro A hA
        rw [← hcount B hB A (h𝒳 A hA)]
        congr 1
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, h⟩
          exact h
        · intro h
          exact ⟨h ▸ hA, h⟩
      rw [Finset.sum_congr rfl h3]
      simp
    rw [Finset.sum_congr rfl h2]
    simp [hℬc]
  have hP := hS ((univ : Finset α).powersetCard l) (fun A hA => (mem_powersetCard.mp hA).2)
  have hPall : ∀ σ : Equiv.Perm α,
      (ℬ.filter (fun B => B.image σ ∈ (univ : Finset α).powersetCard l)).card = 2 * s + 1 := by
    intro σ
    rw [filter_true_of_mem, hℬc]
    intro B hB
    rw [mem_powersetCard]
    exact ⟨subset_univ _, by rw [card_image_of_injective _ σ.injective, hℬsz B hB]⟩
  rw [sum_congr rfl (fun σ _ => hPall σ)] at hP
  simp only [sum_const, card_univ, smul_eq_mul, card_powersetCard] at hP
  have hfact : Fintype.card (Equiv.Perm α) = (Fintype.card α).choose l * c := by
    have h : Fintype.card (Equiv.Perm α) * (2 * s + 1) =
        ((Fintype.card α).choose l * c) * (2 * s + 1) := by
      rw [hP]; ring
    exact Nat.eq_of_mul_eq_mul_right (by omega) h
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.mul_zero] at hfact
      exact absurd hfact (Fintype.card_pos.ne')
    · exact h0
  have hsum : ∑ σ : Equiv.Perm α,
      (∑ i ∈ range s, (ℬ.filter (fun B => B.image σ ∈ G i)).card +
        (s + 1) * (ℬ.filter (fun B => B.image σ ∈ G s)).card) ≤
      Fintype.card (Equiv.Perm α) * (s * (2 * s + 1)) := by
    calc ∑ σ : Equiv.Perm α,
          (∑ i ∈ range s, (ℬ.filter (fun B => B.image σ ∈ G i)).card +
            (s + 1) * (ℬ.filter (fun B => B.image σ ∈ G s)).card)
        ≤ ∑ _σ : Equiv.Perm α, s * (2 * s + 1) := sum_le_sum (fun σ _ => hσ σ)
      _ = Fintype.card (Equiv.Perm α) * (s * (2 * s + 1)) := by simp
  have hLHS : ∑ σ : Equiv.Perm α,
      (∑ i ∈ range s, (ℬ.filter (fun B => B.image σ ∈ G i)).card +
        (s + 1) * (ℬ.filter (fun B => B.image σ ∈ G s)).card) =
      (2 * s + 1) * c * (∑ i ∈ range s, (G i).card + (s + 1) * (G s).card) := by
    rw [sum_add_distrib, sum_comm, ← mul_sum, hS (G s) (hsz s le_rfl)]
    rw [sum_congr rfl (fun i hi => hS (G i) (hsz i (mem_range.mp hi).le))]
    rw [← mul_sum, ← sum_mul]
    ring
  rw [hLHS, hfact] at hsum
  have hfin : (∑ i ∈ range s, (G i).card + (s + 1) * (G s).card) * ((2 * s + 1) * c) ≤
      (s * (Fintype.card α).choose l) * ((2 * s + 1) * c) := by
    calc (∑ i ∈ range s, (G i).card + (s + 1) * (G s).card) * ((2 * s + 1) * c)
        = (2 * s + 1) * c * (∑ i ∈ range s, (G i).card + (s + 1) * (G s).card) := by ring
      _ ≤ (Fintype.card α).choose l * c * (s * (2 * s + 1)) := hsum
      _ = (s * (Fintype.card α).choose l) * ((2 * s + 1) * c) := by ring
  exact Nat.le_of_mul_le_mul_right hfin (Nat.mul_pos (by omega) hcpos)

end CrossDep

end Erdos1020
