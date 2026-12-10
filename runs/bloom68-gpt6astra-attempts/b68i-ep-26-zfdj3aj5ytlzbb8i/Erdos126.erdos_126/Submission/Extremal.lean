import FormalConjecturesUtil

/-!
# The extremal prime-factor count for Erdős Problem 126

The least prime-factor count among finite sets of a prescribed cardinality exists and is
attained. It is also the greatest uniform lower bound for all such sets. This file constructs
that count and proves its uniqueness and monotonicity, without importing the problem statement
or asserting the asymptotic conjecture.
-/

namespace Erdos126

/-- The number of distinct prime factors of the product of all ordered off-diagonal sums. -/
def sumPrimeCount (A : Finset ℕ) : ℕ :=
  (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card

/-- Every off-diagonal sum of natural numbers is nonzero, so their product is nonzero. -/
theorem product_ne_zero (A : Finset ℕ) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx hzero
  have hne := (Finset.mem_offDiag.mp hx).2.2
  have h := Nat.add_eq_zero_iff.mp hzero
  exact hne (h.1.trans h.2.symm)

/-- Enlarging the set enlarges the product in the divisibility order. -/
theorem product_dvd_of_subset {A B : Finset ℕ} (hAB : A ⊆ B) :
    (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)) ∣
      (∏ ⟨a, b⟩ ∈ B.offDiag, (a + b)) := by
  exact Finset.prod_dvd_prod_of_subset A.offDiag B.offDiag
    (fun x => x.1 + x.2) (Finset.offDiag_mono hAB)

/-- The count of distinct prime factors cannot decrease under inclusion. -/
theorem sumPrimeCount_mono {A B : Finset ℕ} (hAB : A ⊆ B) :
    sumPrimeCount A ≤ sumPrimeCount B := by
  exact Finset.card_le_card
    (Nat.primeFactors_mono (product_dvd_of_subset hAB) (product_ne_zero B))

/-- `sumPrimeCount` is monotone for the inclusion order on finite sets. -/
theorem sumPrimeCount_monotone : Monotone sumPrimeCount := by
  intro A B hAB
  exact sumPrimeCount_mono hAB

/-- At every cardinality there is at least one attained count. -/
theorem exists_sumPrimeCount (n : ℕ) :
    ∃ k, ∃ A : Finset ℕ, A.card = n ∧ sumPrimeCount A = k :=
  ⟨sumPrimeCount (Finset.range n), Finset.range n, Finset.card_range n, rfl⟩

/-- The least count attained by a finite set of cardinality `n`. -/
noncomputable def minSumPrimeCount (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_sumPrimeCount n)

/-- The canonical minimum is attained by a set of the specified cardinality. -/
theorem minSumPrimeCount_attained (n : ℕ) :
    ∃ A : Finset ℕ, A.card = n ∧ sumPrimeCount A = minSumPrimeCount n := by
  classical
  exact Nat.find_spec (exists_sumPrimeCount n)

/-- The canonical minimum bounds the count of every set of cardinality `n`. -/
theorem minSumPrimeCount_le {n : ℕ} (A : Finset ℕ) (hA : A.card = n) :
    minSumPrimeCount n ≤ sumPrimeCount A := by
  classical
  exact Nat.find_min' (exists_sumPrimeCount n) ⟨A, hA, rfl⟩

/-- Uniform lower bounds are exactly the numbers at most the canonical minimum. -/
theorem le_minSumPrimeCount_iff {m n : ℕ} :
    m ≤ minSumPrimeCount n ↔
      ∀ A : Finset ℕ, A.card = n → m ≤ sumPrimeCount A := by
  constructor
  · intro hm A hA
    exact hm.trans (minSumPrimeCount_le A hA)
  · intro hm
    obtain ⟨A, hA, hcount⟩ := minSumPrimeCount_attained n
    simpa only [hcount] using hm A hA

/-- The minimum is the greatest uniform lower bound, stated with the raw product expression. -/
theorem minSumPrimeCount_isGreatest (n : ℕ) :
    IsGreatest
      {m | ∀ A : Finset ℕ, A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (minSumPrimeCount n) := by
  constructor
  · intro A hA
    exact minSumPrimeCount_le A hA
  · intro m hm
    exact le_minSumPrimeCount_iff.mpr hm

/-- Any function satisfying the raw greatest-lower-bound property is the canonical minimum. -/
theorem minSumPrimeCount_unique (f : ℕ → ℕ)
    (hf : ∀ n, IsGreatest
      {m | ∀ A : Finset ℕ, A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n)) :
    f = minSumPrimeCount := by
  funext n
  exact (hf n).unique (minSumPrimeCount_isGreatest n)

/-- There exists exactly one function with the raw greatest-lower-bound property. -/
theorem exists_unique_minSumPrimeCount :
    ∃! f : ℕ → ℕ, ∀ n, IsGreatest
      {m | ∀ A : Finset ℕ, A.card = n →
        m ≤ (∏ ⟨a, b⟩ ∈ A.offDiag, (a + b)).primeFactors.card}
      (f n) :=
  ⟨minSumPrimeCount, minSumPrimeCount_isGreatest,
    fun f hf => minSumPrimeCount_unique f hf⟩

/-- A set of cardinality at least `n` contains an `n`-element subset, giving this lower bound. -/
theorem minSumPrimeCount_le_of_le_card {n : ℕ} {A : Finset ℕ} (hn : n ≤ A.card) :
    minSumPrimeCount n ≤ sumPrimeCount A := by
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hn
  exact (minSumPrimeCount_le B hB).trans (sumPrimeCount_mono hBA)

/-- The canonical minimum cannot decrease when the required cardinality increases. -/
theorem minSumPrimeCount_mono {m n : ℕ} (hmn : m ≤ n) :
    minSumPrimeCount m ≤ minSumPrimeCount n := by
  obtain ⟨A, hA, hcount⟩ := minSumPrimeCount_attained n
  calc
    minSumPrimeCount m ≤ sumPrimeCount A :=
      minSumPrimeCount_le_of_le_card (by simpa only [hA] using hmn)
    _ = minSumPrimeCount n := hcount

/-- The canonical extremal function is monotone. -/
theorem minSumPrimeCount_monotone : Monotone minSumPrimeCount := by
  intro m n hmn
  exact minSumPrimeCount_mono hmn

end Erdos126
