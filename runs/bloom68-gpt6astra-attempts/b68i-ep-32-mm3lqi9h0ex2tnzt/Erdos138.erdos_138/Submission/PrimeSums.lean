import FormalConjecturesUtil

/-!
# Representing all integers at least seven by distinct primes

A finite subset-sum interval grows by adjoining a larger prime. Bertrand's
postulate preserves the overlap invariant. This file is independent of the
unfinished problem specification.
-/

open scoped BigOperators

namespace Erdos138PrimeSums

/-- The finite starting certificate: the subset sums of the first five primes
cover the integer interval `[7,21]`. -/
theorem initial_cover :
    ∀ m ∈ Finset.Icc 7 21,
      ∃ t ∈ ({2, 3, 5, 7, 11} : Finset ℕ).powerset, ∑ p ∈ t, p = m := by
  decide

/-- Adjoining a fresh prime preserves coverage when the two translated
integer intervals overlap or touch. -/
theorem extend_cover (s : Finset ℕ) (q : ℕ)
    (hq : q ∉ s) (hoverlap : q + 13 ≤ ∑ p ∈ s, p)
    (hcover : ∀ m : ℕ, 7 ≤ m → m + 7 ≤ ∑ p ∈ s, p →
      ∃ t : Finset ℕ, t ⊆ s ∧ ∑ p ∈ t, p = m) :
    ∀ m : ℕ, 7 ≤ m → m + 7 ≤ ∑ p ∈ insert q s, p →
      ∃ t : Finset ℕ, t ⊆ insert q s ∧ ∑ p ∈ t, p = m := by
  intro m hm hms
  rw [Finset.sum_insert hq] at hms
  by_cases hsmall : m + 7 ≤ ∑ p ∈ s, p
  · obtain ⟨t, ht, hsum⟩ := hcover m hm hsmall
    exact ⟨t, ht.trans (Finset.subset_insert q s), hsum⟩
  · have hmq : 7 ≤ m - q := by omega
    have hmqs : (m - q) + 7 ≤ ∑ p ∈ s, p := by omega
    obtain ⟨t, ht, hsum⟩ := hcover (m - q) hmq hmqs
    have hqt : q ∉ t := fun h => hq (ht h)
    refine ⟨insert q t, Finset.insert_subset_insert q ht, ?_⟩
    rw [Finset.sum_insert hqt, hsum]
    omega

/-- Arbitrarily large prime sets with a covered central subset-sum interval.
The spare prime `q` is larger than all primes already used and is small enough
to preserve interval overlap. -/
theorem exists_large_cover (n : ℕ) :
    ∃ (s : Finset ℕ) (q : ℕ),
      (∀ p ∈ s, Nat.Prime p ∧ p < q) ∧ Nat.Prime q ∧
      q + 13 ≤ ∑ p ∈ s, p ∧ n + 28 ≤ ∑ p ∈ s, p ∧
      (∀ m : ℕ, 7 ≤ m → m + 7 ≤ ∑ p ∈ s, p →
        ∃ t : Finset ℕ, t ⊆ s ∧ ∑ p ∈ t, p = m) := by
  induction n with
  | zero =>
      refine ⟨{2, 3, 5, 7, 11}, 13, ?_, by norm_num, ?_, ?_, ?_⟩
      · norm_num
      · norm_num
      · norm_num
      · intro m hm hms
        have hms' : m ≤ 21 := by norm_num at hms; omega
        obtain ⟨t, ht, hsum⟩ := initial_cover m (Finset.mem_Icc.mpr ⟨hm, hms'⟩)
        exact ⟨t, Finset.mem_powerset.mp ht, hsum⟩
  | succ n ih =>
      obtain ⟨s, q, hs, hqprime, hqsum, hsize, hcover⟩ := ih
      obtain ⟨q', hq'prime, hqq', hq'bound⟩ :=
        Nat.exists_prime_lt_and_le_two_mul q hqprime.ne_zero
      have hq : q ∉ s := fun h => (hs q h).2.false
      have hsum : (∑ p ∈ insert q s, p) = q + ∑ p ∈ s, p :=
        Finset.sum_insert hq
      refine ⟨insert q s, q', ?_, hq'prime, ?_, ?_, extend_cover s q hq hqsum hcover⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨hqprime, hqq'⟩
        · exact ⟨(hs p hp).1, (hs p hp).2.trans hqq'⟩
      · rw [hsum]
        omega
      · rw [hsum]
        have := hqprime.two_le
        omega

/-- Every natural number at least seven is a sum of distinct primes. -/
theorem exists_sum_distinct_primes (m : ℕ) (hm : 7 ≤ m) :
    ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ ∑ p ∈ s, p = m := by
  obtain ⟨s, q, hs, _, _, hsize, hcover⟩ := exists_large_cover m
  obtain ⟨t, ht, hsum⟩ := hcover m hm (by omega)
  exact ⟨t, fun p hp => (hs p (ht hp)).1, hsum⟩

end Erdos138PrimeSums
