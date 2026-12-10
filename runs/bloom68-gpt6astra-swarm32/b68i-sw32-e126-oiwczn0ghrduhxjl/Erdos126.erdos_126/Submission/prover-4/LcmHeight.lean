import FormalConjecturesUtil

/-! Finite prime-support height bounds for least common multiples. -/

namespace Erdos126Height

lemma primeFactors_lcm_subset {α : Type*} (C : Finset α) (q : α → ℕ)
    (S : Finset ℕ) (hq : ∀ c ∈ C, q c ≠ 0)
    (hS : ∀ c ∈ C, (q c).primeFactors ⊆ S) :
    (C.lcm q).primeFactors ⊆ S := by
  intro p hp
  have hn : (C.lcm q).factorization p ≠ 0 := by
    simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
  rw [Finset.factorization_lcm hq p] at hn
  by_contra hpS
  apply hn
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro c hc
  have hpq : p ∉ (q c).primeFactors := fun h => hpS (hS c hc h)
  apply le_of_eq
  simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hpq

lemma pow_factorization_lcm_le {α : Type*} (C : Finset α) (q : α → ℕ)
    {H : ℕ} (hH : 1 ≤ H) (hq : ∀ c ∈ C, q c ≠ 0)
    (hle : ∀ c ∈ C, q c ≤ H) (p : ℕ) :
    p ^ (C.lcm q).factorization p ≤ H := by
  rw [Finset.factorization_lcm hq p]
  by_cases hC : C.Nonempty
  · obtain ⟨c, hc, he⟩ := C.exists_mem_eq_sup hC (fun c => (q c).factorization p)
    rw [he]
    exact (Nat.ordProj_le p (hq c hc)).trans (hle c hc)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
    simpa using hH

theorem lcm_le_height_pow_support_card {α : Type*} (C : Finset α) (q : α → ℕ)
    (S : Finset ℕ) {H : ℕ} (hH : 1 ≤ H) (hq : ∀ c ∈ C, q c ≠ 0)
    (hle : ∀ c ∈ C, q c ≤ H) (hS : ∀ c ∈ C, (q c).primeFactors ⊆ S) :
    C.lcm q ≤ H ^ S.card := by
  have hn : C.lcm q ≠ 0 := Finset.lcm_ne_zero_iff.mpr hq
  have hs : (C.lcm q).factorization.support ⊆ S := by
    rw [Nat.support_factorization]
    exact primeFactors_lcm_subset C q S hq hS
  calc
    C.lcm q = ∏ p ∈ S, p ^ (C.lcm q).factorization p := by
      exact (Nat.prod_factorization_pow_eq_self hn).symm.trans
        (Finsupp.prod_of_support_subset _ hs _ (fun _ _ => pow_zero _))
    _ ≤ ∏ _p ∈ S, H := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p _ => pow_factorization_lcm_le C q hH hq hle p)
    _ = H ^ S.card := Finset.prod_const _

lemma primeFactors_lcm_subset_erase {α : Type*} (C : Finset α) (q : α → ℕ)
    (S : Finset ℕ) {p : ℕ} (hq : ∀ c ∈ C, q c ≠ 0)
    (hS : ∀ c ∈ C, (q c).primeFactors ⊆ S)
    (hp : ∀ c ∈ C, ¬ p ∣ q c) :
    (C.lcm q).primeFactors ⊆ S.erase p := by
  apply primeFactors_lcm_subset C q (S.erase p) hq
  intro c hc l hl
  refine Finset.mem_erase.mpr ⟨?_, hS c hc hl⟩
  rintro rfl
  exact hp c hc (Nat.dvd_of_mem_primeFactors hl)

lemma prime_not_dvd_lcm {α : Type*} (C : Finset α) (q : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hq : ∀ c ∈ C, q c ≠ 0)
    (hnot : ∀ c ∈ C, ¬ p ∣ q c) : ¬ p ∣ C.lcm q := by
  intro hdiv
  have hn : C.lcm q ≠ 0 := Finset.lcm_ne_zero_iff.mpr hq
  have hpos := hp.factorization_pos_of_dvd hn hdiv
  rw [Finset.factorization_lcm hq p] at hpos
  have hz : C.sup (fun c => (q c).factorization p) = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    exact Finset.sup_le (fun c hc => (Nat.factorization_eq_zero_of_not_dvd (hnot c hc)).le)
  omega

theorem lcm_le_height_pow_support_card_sub_one {α : Type*} (C : Finset α)
    (q : α → ℕ) (S : Finset ℕ) {H p : ℕ} (hpS : p ∈ S) (hH : 1 ≤ H)
    (hq : ∀ c ∈ C, q c ≠ 0) (hle : ∀ c ∈ C, q c ≤ H)
    (hS : ∀ c ∈ C, (q c).primeFactors ⊆ S)
    (hp : ∀ c ∈ C, ¬ p ∣ q c) :
    C.lcm q ≤ H ^ (S.card - 1) := by
  have hs : ∀ c ∈ C, (q c).primeFactors ⊆ S.erase p := by
    intro c hc l hl
    refine Finset.mem_erase.mpr ⟨?_, hS c hc hl⟩
    rintro rfl
    exact hp c hc (Nat.dvd_of_mem_primeFactors hl)
  simpa only [Finset.card_erase_of_mem hpS] using
    lcm_le_height_pow_support_card C q (S.erase p) hH hq hle hs


#print axioms primeFactors_lcm_subset
#print axioms pow_factorization_lcm_le
#print axioms lcm_le_height_pow_support_card

end Erdos126Height

