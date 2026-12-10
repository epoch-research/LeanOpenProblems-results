import Submission.Abstract
import Submission.Arithmetic

/-!
# A polynomial cardinality bound from the prime factors of pairwise sums

For a finite set of nonnegative integers, deleting zero and adjoining the prime
2 to the prime support allows the positive-integer kernel bound to apply.
-/

namespace SumPrime

open scoped BigOperators

/-- The product of the ordered off-diagonal sums. -/
def pairProduct (A : Finset ℕ) : ℕ := ∏ z ∈ A.offDiag, (z.1 + z.2)

lemma pairProduct_pos (A : Finset ℕ) : 0 < pairProduct A := by
  apply Finset.prod_pos
  intro z hz
  have hne := (Finset.mem_offDiag.mp hz).2.2
  omega

lemma sum_dvd_pairProduct (A : Finset ℕ) {a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) : a + b ∣ pairProduct A := by
  exact Finset.dvd_prod_of_mem (fun z : ℕ × ℕ => z.1 + z.2)
    (a := (a, b)) (s := A.offDiag) (Finset.mem_offDiag.mpr ⟨ha, hb, hne⟩)

/-- A uniform polynomial bound, including sets which contain zero. -/
theorem card_le_polynomial_primeFactors (A : Finset ℕ) :
    (A.card : ℝ) ≤ 1 + 2 ^ 21 * (((pairProduct A).primeFactors.card : ℝ) + 1) ^ 9 := by
  classical
  let B := A.erase 0
  let S := insert 2 (pairProduct A).primeFactors
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact (Nat.mem_primeFactors.mp hp).1
  have hs : 1 ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨2, Finset.mem_insert_self _ _⟩)
  have hpos : ∀ i : B, 0 < (i : ℕ) := by
    intro i
    have := (Finset.mem_erase.mp i.property).1
    omega
  have hsmooth : ∀ i j : B, i ≠ j → ((i : ℕ) + (j : ℕ)).primeFactors ⊆ S := by
    intro i j hij
    have hi : (i : ℕ) ∈ A := (Finset.mem_erase.mp i.property).2
    have hj : (j : ℕ) ∈ A := (Finset.mem_erase.mp j.property).2
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Subtype.ext h)
    exact (Nat.primeFactors_mono (sum_dvd_pairProduct A hi hj hne)
      (Nat.ne_of_gt (pairProduct_pos A))).trans (Finset.subset_insert _ _)
  obtain ⟨e, Q, hQ, he, hneg, hC⟩ :=
    exists_sum_kernels (fun i : B => (i : ℕ)) hpos Subtype.val_injective S hS hsmooth
  have hB := abstract_card_bound hs Q e hQ he hneg hC
  simp only [Fintype.card_coe] at hB
  have hScard : (S.card : ℝ) ≤ ((pairProduct A).primeFactors.card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_le 2 (pairProduct A).primeFactors
  have hAB : A.card ≤ B.card + 1 := by
    by_cases hzero : 0 ∈ A
    · exact (Finset.card_erase_add_one hzero).ge
    · simp [B, Finset.erase_eq_of_notMem hzero]
  have hABreal : (A.card : ℝ) ≤ (B.card : ℝ) + 1 := by exact_mod_cast hAB
  calc
    (A.card : ℝ) ≤ (B.card : ℝ) + 1 := hABreal
    _ ≤ 1 + 2 ^ 21 * (S.card : ℝ) ^ 9 := by linarith
    _ ≤ 1 + 2 ^ 21 * (((pairProduct A).primeFactors.card : ℝ) + 1) ^ 9 := by
      gcongr

end SumPrime
