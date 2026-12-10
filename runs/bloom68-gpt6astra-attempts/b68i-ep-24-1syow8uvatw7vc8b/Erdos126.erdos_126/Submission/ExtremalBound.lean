import Submission.PolynomialBound

/-!
# A uniform bound for finite sets of natural numbers

Removing zero reduces the problem to positive labels. Every prime in a
restricted pair sum divides the positive off-diagonal product, so the quartic
bound applies with exactly the prime support occurring in the specification.
-/

namespace E126Bound

lemma offDiag_product_pos (A : Finset ℕ) :
    0 < ∏ ⟨a, b⟩ ∈ A.offDiag, (a + b) := by
  apply Finset.prod_pos
  intro p hp
  have hne := (Finset.mem_offDiag.mp hp).2.2
  change 0 < p.1 + p.2
  omega

lemma pair_primeFactors_subset {A : Finset ℕ} {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆
      (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors := by
  apply Nat.primeFactors_mono _ (offDiag_product_pos A).ne'
  exact Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.1 + x.2)
    (show (a, b) ∈ A.offDiag from Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

/-- A quartic bound in the number of distinct prime divisors, including zero. -/
theorem card_le_eight_pow_four_add_two (A : Finset ℕ) :
    A.card ≤ 8 * (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card ^ 4 + 2 := by
  let S := (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors
  have hbound : (A.erase 0).card ≤ 8 * S.card ^ 4 + 1 := by
    apply positive_card_bound (A.erase 0) S
    · intro a ha
      exact Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1
    · intro p hp
      exact Nat.prime_of_mem_primeFactors hp
    · intro a ha b hb hab
      exact pair_primeFactors_subset (Finset.mem_of_mem_erase ha)
        (Finset.mem_of_mem_erase hb) hab
  have hcard : A.card ≤ (A.erase 0).card + 1 := by
    by_cases h0 : 0 ∈ A
    · exact (Finset.card_erase_add_one h0).symm.le
    · rw [Finset.erase_eq_of_notMem h0]
      omega
  change A.card ≤ 8 * S.card ^ 4 + 2
  omega

end E126Bound
