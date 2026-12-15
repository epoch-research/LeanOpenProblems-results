import Submission.NonTotients
import Submission.Spec

/-!
# The specified inverse-totient count has infinitely many zeros

The imported `Spec` is used only for the definition of `Erdos821.g`, which is
definitionally the same as `fiberCount`. None of the admitted results in the
specification is used. These restricted-family theorems do not settle Erdős
Problem 821, whose question concerns large fibers.
-/

namespace Erdos821

/-- Since all totient fibers are finite, `g n = 0` exactly when the fiber is
empty. -/
theorem g_eq_zero_iff_empty (n : ℕ) :
    g n = 0 ↔ {m : ℕ | Nat.totient m = n} = ∅ := by
  change fiberCount n = 0 ↔ _
  exact NonTotients.fiberCount_eq_zero_iff_empty n

/-- Every prime `q > 3` congruent to 1 mod 3 gives an even zero of `g`. -/
theorem g_two_mul_prime_eq_zero {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqmod : q ≡ 1 [MOD 3]) : g (2 * q) = 0 := by
  change fiberCount (2 * q) = 0
  exact NonTotients.fiberCount_two_mul_prime_eq_zero hq hq3 hqmod

/-- Every term of the computable, strictly increasing sequence is a zero of
`g`. -/
theorem g_nonTotientSequence_eq_zero (k : ℕ) :
    g (NonTotients.nonTotientSequence k) = 0 := by
  change fiberCount (NonTotients.nonTotientSequence k) = 0
  exact NonTotients.nonTotientSequence_fiberCount_zero k

/-- The actual fibers are empty for every member of the explicit prime family. -/
theorem primeFamily_subset_zero_fibers :
    NonTotients.primeFamily ⊆ {n : ℕ | {m : ℕ | Nat.totient m = n} = ∅} :=
  NonTotients.primeFamily_subset_empty_fibers

/-- In particular, the specified count has infinitely many zeros. -/
theorem infinite_g_eq_zero : {n : ℕ | g n = 0}.Infinite := by
  change {n : ℕ | fiberCount n = 0}.Infinite
  exact NonTotients.infinite_fiberCount_eq_zero

/-- A strengthened form records that infinitely many zeros are even. -/
theorem infinite_even_g_eq_zero : {n : ℕ | Even n ∧ g n = 0}.Infinite := by
  apply Set.Infinite.mono _ NonTotients.primeFamily_infinite
  rintro n ⟨q, hq, hq3, hqmod, rfl⟩
  exact ⟨⟨q, by omega⟩, g_two_mul_prime_eq_zero hq hq3 hqmod⟩

/-- The first three examples of the family. -/
theorem g_fourteen_eq_zero : g 14 = 0 := by
  have h := g_two_mul_prime_eq_zero (q := 7) (by norm_num) (by norm_num)
    (by norm_num [Nat.ModEq])
  norm_num at h ⊢
  exact h

theorem g_twenty_six_eq_zero : g 26 = 0 := by
  have h := g_two_mul_prime_eq_zero (q := 13) (by norm_num) (by norm_num)
    (by norm_num [Nat.ModEq])
  norm_num at h ⊢
  exact h

theorem g_thirty_eight_eq_zero : g 38 = 0 := by
  have h := g_two_mul_prime_eq_zero (q := 19) (by norm_num) (by norm_num)
    (by norm_num [Nat.ModEq])
  norm_num at h ⊢
  exact h

end Erdos821

#print axioms Erdos821.g_eq_zero_iff_empty
#print axioms Erdos821.g_two_mul_prime_eq_zero
#print axioms Erdos821.g_nonTotientSequence_eq_zero
#print axioms Erdos821.primeFamily_subset_zero_fibers
#print axioms Erdos821.infinite_g_eq_zero
#print axioms Erdos821.infinite_even_g_eq_zero
#print axioms Erdos821.g_fourteen_eq_zero
