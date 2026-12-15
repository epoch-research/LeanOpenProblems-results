import Submission.Erdos647Bound.Sieve
import Submission.Erdos647Bound.Exceptions

/-!
# A bounded exclusion for Erdős 647

Every full witness above 24 is at least 10000350360.  This does not prove
that such a witness exists or that no witness exists.
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace Erdos647Bound

/-- Any witness to the exact supremum inequality is at least 10000350360. -/
theorem exact_witness_lower_bound (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) :
    10000350360 ≤ n := by
  have hdiv := Erdos647More.witness_360360_dvd n hn h
  have h24 := good24_of_sup n (by omega) h
  obtain ⟨k, hk⟩ := hdiv
  have heq : n = M * k := by simpa [M] using hk
  have hkpos : 1 ≤ k := by rw [heq] at hn; dsimp [M] at hn; omega
  by_contra hbound
  have hkhi : k ≤ 27750 := by rw [heq] at hbound; dsimp [M] at hbound; omega
  have hgood : Good24 (M * k) := by rw [← heq]; exact h24
  have hn' : 24 < M * k := by rw [← heq]; exact hn
  have hw : (⨆ m : Fin (M * k), (m : ℕ) + σ 0 m) ≤ M * k + 2 := by
    rw [← heq]
    exact h
  have hp : FivePrimes k := witness_gives_five k hn' hw
  have hex : k ∈ exceptions := Data.five_primes_exception k hkpos hkhi hp
  exact Exceptions.exception_bad k hex hgood

end Erdos647Bound
