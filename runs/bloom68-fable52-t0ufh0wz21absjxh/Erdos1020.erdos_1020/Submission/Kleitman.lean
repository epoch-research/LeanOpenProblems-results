import Submission.SmallCases

/-!
# Erdős 1020: the case `n = r*k` (Kleitman's averaging argument)

A family of `r`-subsets of an `r*k`-set without `k` pairwise disjoint members has at most
`(k-1)/k * (r*k).choose r = (r*k-1).choose r` members.  Proof: double counting over permutations.
-/

namespace Erdos1020

open Finset

section Kleitman

variable {n r k : ℕ}

/-- the `i`-th block of the reference partition -/
def block (e : Fin k × Fin r ≃ Fin n) (i : Fin k) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin r)).image (fun j => e (i, j))

lemma card_block (e : Fin k × Fin r ≃ Fin n) (i : Fin k) : (block e i).card = r := by
  unfold block
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    simpa using e.injective h

lemma mem_block {e : Fin k × Fin r ≃ Fin n} {i : Fin k} {x : Fin n} :
    x ∈ block e i ↔ (e.symm x).1 = i := by
  simp only [block, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    simp
  · intro h
    refine ⟨(e.symm x).2, ?_⟩
    rw [← h]
    simp

lemma disjoint_block (e : Fin k × Fin r ≃ Fin n) {i i' : Fin k} (h : i ≠ i') :
    Disjoint (block e i) (block e i') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_block] at hx hx'
  exact h (hx.symm.trans hx')

lemma exists_perm_image {α : Type*} [Fintype α] [DecidableEq α] {A A' : Finset α}
    (h : A.card = A'.card) : ∃ τ : Equiv.Perm α, A.image τ = A' := by
  classical
  let e₀ : {x // x ∈ A} ≃ {x // x ∈ A'} := Finset.equivOfCardEq h
  refine ⟨e₀.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Equiv.extendSubtype_mem e₀ x hx
  · rw [Finset.card_image_of_injective _ (Equiv.injective _)]
    exact h.ge

lemma card_filter_perm_le (e : Fin k × Fin r ≃ Fin n) {i i' : Fin k} {A A' : Finset (Fin n)}
    (hA : A.card = r) (hA' : A'.card = r) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (block e i).image σ = A)).card ≤
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (block e i').image σ = A')).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_image (hA.trans hA'.symm)
  obtain ⟨ρ, hρ⟩ := exists_perm_image ((card_block e i').trans (card_block e i).symm)
  apply Finset.card_le_card_of_injOn (fun σ => τ * σ * ρ)
  · intro σ hσ
    have hσ' : (block e i).image σ = A := by simpa using hσ
    have hgoal : (block e i').image (τ * σ * ρ) = A' := by
      rw [← hτ, ← hσ', ← hρ, Finset.image_image, Finset.image_image]
      rfl
    simpa using hgoal
  · intro σ _ σ' _ h
    simpa using h

theorem kleitman_aux (e : Fin k × Fin r ≃ Fin n) (hr : 0 < r) (hk : 0 < k)
    (𝒜 : Finset (Finset (Fin n))) (hsz : ∀ s ∈ 𝒜, s.card = r)
    (hM : ∀ ℳ ⊆ 𝒜, ℳ.card = k → ¬ (ℳ : Set (Finset (Fin n))).PairwiseDisjoint id) :
    𝒜.card * k ≤ (k - 1) * n.choose r := by
  classical
  -- per-permutation bound
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter (fun i : Fin k => (block e i).image σ ∈ 𝒜)).card ≤ k - 1 := by
    intro σ
    by_contra hcon
    have hle := Finset.card_filter_le (Finset.univ : Finset (Fin k))
      (fun i => (block e i).image σ ∈ 𝒜)
    have hcu : (Finset.univ : Finset (Fin k)).card = k := by simp
    have hall : Finset.univ.filter (fun i : Fin k => (block e i).image σ ∈ 𝒜) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      omega
    have hmem : ∀ i, (block e i).image σ ∈ 𝒜 := by
      intro i
      have hi : i ∈ Finset.univ.filter (fun i : Fin k => (block e i).image σ ∈ 𝒜) := by
        rw [hall]
        exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hdisj : ∀ i i', i ≠ i' → Disjoint ((block e i).image σ) ((block e i').image σ) := by
      intro i i' h
      exact (Finset.disjoint_image σ.injective).mpr (disjoint_block e h)
    have hinj : Function.Injective (fun i : Fin k => (block e i).image σ) := by
      intro i i' h
      by_contra hne
      have hd := hdisj i i' hne
      have h' : (block e i).image σ = (block e i').image σ := h
      rw [h'] at hd
      have hemp : (block e i').image σ = ∅ := by simpa using hd
      have hc : ((block e i').image σ).card = r := by
        rw [Finset.card_image_of_injective _ σ.injective, card_block]
      rw [hemp] at hc
      simp at hc
      omega
    apply hM (Finset.univ.image (fun i : Fin k => (block e i).image σ))
    · intro s hs
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact hmem i
    · rw [Finset.card_image_of_injective _ hinj]
      simp
    · intro s hs s' hs' hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs')
      exact hdisj i i' (fun h => hne (by rw [h]))
  -- the common fibre size
  let i₀ : Fin k := ⟨0, hk⟩
  let c : ℕ := (Finset.univ.filter
    (fun σ : Equiv.Perm (Fin n) => (block e i₀).image σ = block e i₀)).card
  have hN : ∀ (i : Fin k) (A : Finset (Fin n)), A.card = r →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (block e i).image σ = A)).card = c := by
    intro i A hA
    exact le_antisymm (card_filter_perm_le e hA (card_block e i₀))
      (card_filter_perm_le e (card_block e i₀) hA)
  -- double counting for an arbitrary uniform family
  have hS : ∀ 𝒳 : Finset (Finset (Fin n)), (∀ s ∈ 𝒳, s.card = r) →
      ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter
        (fun i : Fin k => (block e i).image σ ∈ 𝒳)).card = k * (𝒳.card * c) := by
    intro 𝒳 h𝒳
    have h1 : ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter
        (fun i : Fin k => (block e i).image σ ∈ 𝒳)).card =
        ∑ i : Fin k, (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => (block e i).image σ ∈ 𝒳)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    have h2 : ∀ i : Fin k, (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin n) => (block e i).image σ ∈ 𝒳)).card = 𝒳.card * c := by
      intro i
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun σ : Equiv.Perm (Fin n) => (block e i).image σ)
        (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (block e i).image σ ∈ 𝒳))
        (t := 𝒳) (by
          intro σ hσ
          have hσ' := hσ
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ'
          exact Finset.mem_coe.mpr hσ')
      rw [hfib]
      have h3 : ∀ A ∈ 𝒳, ((Finset.univ.filter
          (fun σ : Equiv.Perm (Fin n) => (block e i).image σ ∈ 𝒳)).filter
          (fun σ : Equiv.Perm (Fin n) => (block e i).image σ = A)).card = c := by
        intro A hA
        rw [← hN i A (h𝒳 A hA)]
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
    rw [Finset.sum_congr rfl (fun i _ => h2 i)]
    simp
  have hA := hS 𝒜 hsz
  have hP := hS ((Finset.univ : Finset (Fin n)).powersetCard r)
    (fun s hs => (Finset.mem_powersetCard.mp hs).2)
  have hPall : ∀ σ : Equiv.Perm (Fin n), (Finset.univ.filter (fun i : Fin k =>
      (block e i).image σ ∈ (Finset.univ : Finset (Fin n)).powersetCard r)).card = k := by
    intro σ
    rw [Finset.filter_true_of_mem]
    · simp
    · intro i _
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ σ.injective, card_block]⟩
  rw [Finset.sum_congr rfl (fun σ _ => hPall σ)] at hP
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.card_powersetCard,
    Fintype.card_fin] at hP
  -- hP : Fintype.card (Perm (Fin n)) * k = k * (n.choose r * c)
  have hAle : k * (𝒜.card * c) ≤ Fintype.card (Equiv.Perm (Fin n)) * (k - 1) := by
    rw [← hA]
    calc ∑ σ : Equiv.Perm (Fin n), (Finset.univ.filter
          (fun i : Fin k => (block e i).image σ ∈ 𝒜)).card
        ≤ ∑ _σ : Equiv.Perm (Fin n), (k - 1) := Finset.sum_le_sum (fun σ _ => hσ σ)
      _ = Fintype.card (Equiv.Perm (Fin n)) * (k - 1) := by simp
  have hfact : Fintype.card (Equiv.Perm (Fin n)) = n.choose r * c := by
    have : Fintype.card (Equiv.Perm (Fin n)) * k = (n.choose r * c) * k := by
      rw [hP]; ring
    exact Nat.eq_of_mul_eq_mul_right hk this
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0, Nat.mul_zero] at hfact
      exact absurd hfact (Fintype.card_pos.ne')
    · exact h0
  rw [hfact] at hAle
  have hfin : (𝒜.card * k) * c ≤ ((k - 1) * n.choose r) * c := by
    calc (𝒜.card * k) * c = k * (𝒜.card * c) := by ring
      _ ≤ n.choose r * c * (k - 1) := hAle
      _ = ((k - 1) * n.choose r) * c := by ring
  exact Nat.le_of_mul_le_mul_right hfin hcpos

end Kleitman

/-- Erdős 1020 in the case `n = r*k` (Kleitman). -/
theorem erdos_1020_kleitman (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k) (hn : n = r * k) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  subst hn
  apply le_antisymm
  · refine le_trans ?_ (le_max_left _ _)
    apply f_le
    intro 𝒜 hsz hM
    have e : Fin k × Fin r ≃ Fin (r * k) :=
      finProdFinEquiv.trans (finCongr (by rw [Nat.mul_comm]))
    have h1 := kleitman_aux e (by omega) hk 𝒜 hsz hM
    -- identity: (k-1) * (r*k).choose r = (r*k-1).choose r * k
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hid := Nat.choose_mul_succ_eq (r * (k' + 1) - 1) r
    have hrk : r * (k' + 1) - 1 + 1 = r * (k' + 1) := by
      have : 0 < r * (k' + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    rw [hrk] at hid
    have hsub : r * (k' + 1) - r = r * k' := by rw [Nat.mul_succ]; omega
    rw [hsub] at hid
    -- hid : (r*(k'+1)-1).choose r * (r*(k'+1)) = (r*(k'+1)).choose r * (r*k')
    have hid' : ((r * (k' + 1) - 1).choose r * (k' + 1)) * r
        = (k' * (r * (k' + 1)).choose r) * r := by
      calc ((r * (k' + 1) - 1).choose r * (k' + 1)) * r
          = (r * (k' + 1) - 1).choose r * (r * (k' + 1)) := by ring
        _ = (r * (k' + 1)).choose r * (r * k') := hid
        _ = (k' * (r * (k' + 1)).choose r) * r := by ring
    have hid'' := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hid'
    simp only [Nat.add_sub_cancel] at h1
    rw [← hid''] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  · exact lower_bound r hr (r * k) k hk (by omega)

end Erdos1020
