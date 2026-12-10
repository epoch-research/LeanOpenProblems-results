import Submission.Height
import Submission.Valuation
import Submission.LocalKernel
import Submission.MatrixMoment
import Submission.MetricBound

/-!
# Polynomial cardinality bound for restricted pair sums

The denominator distances and the local prime kernels form a `Configuration`.
The matrix moment estimate and the metric cardinality estimate then bound the
size of a positive integer set by a polynomial in its number of supporting primes.
Removing zero extends the bound to sets of natural numbers.
-/

open scoped BigOperators

namespace Erdos126Proof

/-- A uniform polynomial bound when all restricted sums are supported on `S`. -/
theorem positive_card_le (A S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hA : ∀ a ∈ A, 0 < a)
    (hsum : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a + b).primeFactors ⊆ S) :
    A.card ≤ 289 * S.card ^ 5 + 1 := by
  classical
  have hK := fun p : S =>
    local_kernel_exists (fun a : A => (a : ℕ))
      (fun a => hA a a.property) Subtype.val_injective p (hS p p.property)
  choose K hpsd hneg hnonneg hdiag using hK
  let C : Configuration A S := {
    distance := fun a b => denominatorDistance a b
    valuation := fun p a b => weightedValuation p a b
    kernel := K
    gap := Real.log 2
    gap_pos := denominatorDistance_gap_pos
    distance_self := fun a => denominatorDistance_self a
    distance_comm := fun a b => denominatorDistance_comm a b
    gap_le_distance := fun a b hab => log_two_le_denominatorDistance a b
      (hA a a.property) (hA b b.property) (Subtype.val_injective.ne hab)
    triangle := fun a b c => denominatorDistance_triangle a b c
      (hA a a.property) (hA b b.property) (hA c c.property)
    distance_eq_sum := by
      intro a b
      rw [Finset.sum_coe_sort S (fun p => max (-weightedValuation p a b) 0)]
      exact denominatorDistance_eq_sum_of_ne S hS a b
        (hA a a.property) (hA b b.property) (hsum a a.property b b.property)
    valuation_sum_neg := by
      intro a b hab
      rw [Finset.sum_coe_sort S (fun p => weightedValuation p a b)]
      exact weightedValuation_sum_neg S hS a b (hA a a.property) (hA b b.property)
        (Subtype.val_injective.ne hab)
        (hsum a a.property b b.property (Subtype.val_injective.ne hab))
    local_trans := by
      intro p a b c hab hac hbc habneg hacneg
      exact weightedValuation_local_trans p a b c (hS p p.property)
        (hA a a.property) (hA b b.property) (hA c c.property)
        (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hac)
        (Subtype.val_injective.ne hbc) habneg hacneg
    kernel_psd := hpsd
    kernel_of_neg := hneg
    kernel_of_nonneg := hnonneg
    kernel_diag_le := hdiag
  }
  simpa only [Fintype.card_coe] using C.card_bound C.moment_bound

/-- The product in the original extremal problem. -/
def sumProduct (A : Finset ℕ) : ℕ := ∏ ab ∈ A.offDiag, (ab.1 + ab.2)

lemma sumProduct_pos (A : Finset ℕ) : 0 < sumProduct A := by
  unfold sumProduct
  apply Finset.prod_pos
  intro ab hab
  have hne := (Finset.mem_offDiag.mp hab).2.2
  omega

lemma sum_primeFactors_subset (A : Finset ℕ) (a b : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (a + b).primeFactors ⊆ (sumProduct A).primeFactors := by
  apply Nat.primeFactors_mono _ (sumProduct_pos A).ne'
  exact Finset.dvd_prod_of_mem (fun ab : ℕ × ℕ => ab.1 + ab.2)
    (a := (a, b)) (s := A.offDiag) (Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)

/-- The polynomial bound, including the possible element zero. -/
theorem card_le_primeFactors_sumProduct (A : Finset ℕ) :
    A.card ≤ 289 * (sumProduct A).primeFactors.card ^ 5 + 2 := by
  have h := positive_card_le (A.erase 0) (sumProduct A).primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    (fun a ha => by have := (Finset.mem_erase.mp ha).1; omega)
    (fun a ha b hb hab => sum_primeFactors_subset A a b
      (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab)
  by_cases hz : 0 ∈ A
  · have hc := Finset.card_erase_add_one hz
    omega
  · rw [Finset.erase_eq_of_notMem hz] at h
    omega

end Erdos126Proof
