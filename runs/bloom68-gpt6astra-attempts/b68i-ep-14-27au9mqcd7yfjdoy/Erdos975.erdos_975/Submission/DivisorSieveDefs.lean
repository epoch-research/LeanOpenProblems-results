import Submission.DivisorMajorant

/-!
# Finite sets used by the divisor upper-bound argument

All conditions are inequalities of natural powers. These definitions contain no
asymptotic assumptions or assumptions about the Erdős 975 limit.
-/

open Finset

namespace Erdos975.DivisorSieve

/-- The harmonic sum of a nonnegative arithmetic weight up to a natural cutoff. -/
noncomputable def harmonicWeight (ρ : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 N, (ρ q : ℝ) / q

/-- Short, smooth moduli larger than the fourth root of the input cutoff. -/
def smoothModuli (N r : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun q => N < q ^ 4 ∧ ∀ p ∈ q.primeFactors, p ^ r ≤ N

/-- Divisors lying in the smooth-modulus set. -/
def smoothCount (m N r : ℕ) : ℕ :=
  (m.divisors ∩ smoothModuli N r).card

/-- An exceptional value has a large smooth divisor below the input cutoff. -/
def HasLargeSmoothDivisor (m N r : ℕ) : Prop :=
  ∃ q ∈ m.divisors, q ≤ N ∧ N < q ^ 2 ∧ ∀ p ∈ q.primeFactors, p ^ r ≤ N

@[simp] theorem mem_smoothModuli (N r q : ℕ) :
    q ∈ smoothModuli N r ↔
      1 ≤ q ∧ q ≤ N ∧ N < q ^ 4 ∧ ∀ p ∈ q.primeFactors, p ^ r ≤ N := by
  simp only [smoothModuli, mem_filter, mem_Icc, and_assoc]

@[simp] theorem smoothCount_eq (m N r : ℕ) :
    smoothCount m N r = (m.divisors.filter fun q =>
      q ≤ N ∧ N < q ^ 4 ∧ ∀ p ∈ q.primeFactors, p ^ r ≤ N).card := by
  unfold smoothCount
  congr 1
  ext q
  simp only [mem_inter, mem_smoothModuli, mem_filter]
  constructor
  · rintro ⟨hq, _, hqN, hq4, hs⟩
    exact ⟨hq, hqN, hq4, hs⟩
  · rintro ⟨hq, hqN, hq4, hs⟩
    exact ⟨hq, Nat.pos_of_mem_divisors hq, hqN, hq4, hs⟩

end Erdos975.DivisorSieve
