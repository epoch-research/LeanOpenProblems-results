import Submission.Height

/-! # Passage from a bound for positive sets to the optimal guarantee -/

namespace E126
open scoped BigOperators

def restrictedProduct (A : Finset ℕ) : ℕ := ∏ ⟨a,b⟩ ∈ A.offDiag, (a+b)

lemma restrictedProduct_ne_zero (A : Finset ℕ) : restrictedProduct A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.2
  rintro ⟨a,b⟩ hab
  have : a ≠ b := (Finset.mem_offDiag.1 hab).2.2
  dsimp
  omega

lemma reduced_sum_support {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (rsum a b).primeFactors ⊆ (restrictedProduct A).primeFactors := by
  have h₁ : rsum a b ∣ a+b := ⟨a.gcd b, (rsum_mul_gcd a b).symm⟩
  have h₂ : a+b ∣ restrictedProduct A := Finset.dvd_prod_of_mem (fun xy : ℕ × ℕ ↦ xy.1+xy.2)
    (a := (a,b)) (s := A.offDiag) (Finset.mem_offDiag.2 ⟨ha,hb,hab⟩)
  exact Nat.primeFactors_mono (h₁.trans h₂) (restrictedProduct_ne_zero _)

lemma optimal_estimate (g : ℕ → ℕ)
    (hbound : ∀ (A S : Finset ℕ), 2 ≤ A.card → (∀ a ∈ A, 0 < a) →
      (∀ p ∈ S, p.Prime) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (rsum a b).primeFactors ⊆ S) →
      A.card ≤ g S.card)
    {n m : ℕ}
    (hm : IsGreatest {t : ℕ | ∀ A : Finset ℕ, A.card = n → t ≤ (restrictedProduct A).primeFactors.card} m) :
    n ≤ g m + 2 := by
  classical
  have he : ∃ A : Finset ℕ, A.card = n ∧ (restrictedProduct A).primeFactors.card = m := by
    by_contra! hn
    have hup : m+1 ≤ m := hm.2 (show m+1 ∈ { t : ℕ | ∀ A : Finset ℕ, A.card = n → t ≤ (restrictedProduct A).primeFactors.card} from by
      intro A hA
      have := hm.1 A hA
      have := hn A hA
      omega)
    omega
  obtain ⟨A, hA, hmA⟩ := he
  have hcard : n ≤ (A.erase 0).card + 1 := by
    by_cases hh : 0 ∈ A
    · rw [Finset.card_erase_add_one hh, hA]
    · rw [Finset.erase_eq_of_notMem hh, hA]; omega
  by_cases hsize : 2 ≤ (A.erase 0).card
  · have h := hbound (A.erase 0) (restrictedProduct A).primeFactors hsize
        (fun a ha => Nat.pos_of_ne_zero (Finset.mem_erase.1 ha).1)
        (fun _ hp => Nat.prime_of_mem_primeFactors hp)
        (fun _ ha _ hb => reduced_sum_support (Finset.mem_erase.1 ha).2 (Finset.mem_erase.1 hb).2)
    rw [hmA] at h
    omega
  · omega

end E126
