import Submission.Support

namespace Erdos126

theorem card_bound_of_positive (hpos : ∀ (A S : Finset ℕ),
    (∀ a ∈ A, 0 < a) → (∀ p ∈ S, p.Prime) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (nsum a b).primeFactors ⊆ S) →
    A.card ≤ 300 * (S.card + 1)^3) (A : Finset ℕ) :
    A.card ≤ 301 * ((primeSet A).card + 1)^3 := by
  have h := hpos (A.erase 0) (primeSet A)
    (fun _ ha ↦ Nat.pos_of_ne_zero (Finset.mem_erase.mp ha).1)
    (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
    (fun _ ha _ hb hab ↦ primeFactors_nsum_subset_primeSet (Finset.mem_of_mem_erase ha)
      (Finset.mem_of_mem_erase hb) hab)
  have hcard : A.card - 1 ≤ (A.erase 0).card := Finset.pred_card_le_card_erase
  have hpow : 0 < ((primeSet A).card + 1)^3 := by positivity
  omega

end Erdos126
