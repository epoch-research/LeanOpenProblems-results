import FormalConjecturesUtil

/-!
# Arithmetic progressions in hypothetical summands

If a sumset is eventually contained in the primes and the other factor is
infinite, no factor can contain arbitrarily long progressions of a fixed
positive common difference.  This is a necessary condition, not a resolution
of the eventual-equality conjecture.
-/

open scoped Pointwise

namespace OstmannProgression

/-- If `q` is prime and does not divide the step, no `q`-term arithmetic
    progression of that step can occur in one factor.  Only eventual
    primality and unboundedness of the opposite factor are used. -/
theorem no_progression_of_prime_not_dvd
    (A B : Set ℕ) (hB : B.Infinite)
    (h : ∀ᶠ n in Filter.cofinite, n ∈ (A+B : Set ℕ) → n.Prime)
    (d q : ℕ) (hq : q.Prime) (hqd : ¬ q ∣ d) :
    ∀ a, ¬ (∀ k < q, a + k*d ∈ A) := by
  rw [Nat.cofinite_eq_atTop] at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  letI : Fact q.Prime := ⟨hq⟩
  letI : NeZero q := ⟨hq.ne_zero⟩
  have hdn : (d : ZMod q) ≠ 0 := by
    intro hzero
    exact hqd ((ZMod.natCast_eq_zero_iff d q).mp hzero)
  intro a ha
  obtain ⟨b, hb, hbgt⟩ := hB.exists_gt (N+q)
  let z : ZMod q := -(a+b : ℕ) * (d : ZMod q)⁻¹
  let k : ℕ := z.val
  have hk : k < q := ZMod.val_lt z
  have hzero : ((a+k*d+b : ℕ) : ZMod q) = 0 := by
    simp only [Nat.cast_add, Nat.cast_mul, k, ZMod.natCast_zmod_val, z]
    rw [mul_assoc, inv_mul_cancel₀ hdn, mul_one]
    ring
  have hdiv : q ∣ a+k*d+b := (ZMod.natCast_eq_zero_iff _ q).mp hzero
  have hp : (a+k*d+b).Prime := by
    apply hN _ (by omega)
    exact Set.add_mem_add (ha k hk) hb
  rcases hp.eq_one_or_self_of_dvd q hdiv with heq | heq
  · exact hq.ne_one heq
  · omega

/-- Any finite arithmetic progression in a factor has a step divisible by
    every prime no larger than its length. -/
theorem progression_step_divisible_by_small_primes
    (A B : Set ℕ) (hB : B.Infinite)
    (h : ∀ᶠ n in Filter.cofinite, n ∈ (A+B : Set ℕ) → n.Prime)
    (a d L : ℕ) (hprog : ∀ k < L, a+k*d ∈ A)
    (q : ℕ) (hq : q.Prime) (hqL : q ≤ L) : q ∣ d := by
  by_contra hqd
  apply no_progression_of_prime_not_dvd A B hB h d q hq hqd a
  intro k hk
  exact hprog k (by omega)

/-- Consequently the primorial of the progression length divides its step. -/
theorem progression_primorial_dvd_step
    (A B : Set ℕ) (hB : B.Infinite)
    (h : ∀ᶠ n in Filter.cofinite, n ∈ (A+B : Set ℕ) → n.Prime)
    (a d L : ℕ) (hprog : ∀ k < L, a+k*d ∈ A) : primorial L ∣ d := by
  rw [primorial_eq_prod_primesLE]
  apply Finset.prod_dvd_of_isRelPrime
  · intro x hx y hy hne
    change IsRelPrime x y
    apply Nat.coprime_iff_isRelPrime.mp
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesLE hx)
      (Nat.prime_of_mem_primesLE hy)).2 hne
  · intro q hq
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hq
    exact progression_step_divisible_by_small_primes A B hB h a d L hprog q hprime hle

/-- The divisibility condition also bounds the primorial numerically when the
    common difference is positive. -/
theorem progression_primorial_le_step
    (A B : Set ℕ) (hB : B.Infinite)
    (h : ∀ᶠ n in Filter.cofinite, n ∈ (A+B : Set ℕ) → n.Prime)
    (a d L : ℕ) (hd : 0 < d) (hprog : ∀ k < L, a+k*d ∈ A) :
    primorial L ≤ d := by
  exact Nat.le_of_dvd hd (progression_primorial_dvd_step A B hB h a d L hprog)


/-- In particular, a positive common difference is at least the length of
    any arithmetic progression occurring in the factor. -/
theorem progression_length_le_step
    (A B : Set ℕ) (hB : B.Infinite)
    (h : ∀ᶠ n in Filter.cofinite, n ∈ (A+B : Set ℕ) → n.Prime)
    (a d L : ℕ) (hd : 0 < d) (hprog : ∀ k < L, a+k*d ∈ A) : L ≤ d := by
  have hdiv := progression_primorial_dvd_step A B hB h a d L hprog
  exact le_trans le_primorial_self (Nat.le_of_dvd hd hdiv)

/-- For progressions of more than two terms, the bound is strict. -/
theorem progression_length_lt_step
    (A B : Set ℕ) (hB : B.Infinite)
    (h : ∀ᶠ n in Filter.cofinite, n ∈ (A+B : Set ℕ) → n.Prime)
    (a d L : ℕ) (hd : 0 < d) (hL : 2 < L)
    (hprog : ∀ k < L, a+k*d ∈ A) : L < d := by
  have hdiv := progression_primorial_dvd_step A B hB h a d L hprog
  exact lt_of_lt_of_le (lt_primorial_self hL) (Nat.le_of_dvd hd hdiv)

/-- A prime larger than the positive step gives an explicit finite bound on
    the length of arithmetic progressions in one factor. -/
theorem bounded_progressions_of_eventual_prime_sums
    (A B : Set ℕ) (hB : B.Infinite)
    (h : ∀ᶠ n in Filter.cofinite, n ∈ (A+B : Set ℕ) → n.Prime)
    (d : ℕ) (hd : 0 < d) :
    ∃ q, q.Prime ∧ d < q ∧ ∀ a, ¬ (∀ k < q, a + k*d ∈ A) := by
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (d+1)
  have hdq : d < q := by omega
  exact ⟨q, hq, hdq, no_progression_of_prime_not_dvd A B hB h d q hq
    (Nat.not_dvd_of_pos_of_lt hd hdq)⟩

/-- The symmetric form applies to both factors of any cofinite prime sumset. -/
theorem both_factors_have_bounded_progressions
    (A B : Set ℕ) (hA : A.Infinite) (hB : B.Infinite)
    (h : (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime})
    (d : ℕ) (hd : 0 < d) :
    (∃ q, q.Prime ∧ d < q ∧ ∀ a, ¬ (∀ k < q, a+k*d ∈ A)) ∧
    (∃ q, q.Prime ∧ d < q ∧ ∀ b, ¬ (∀ k < q, b+k*d ∈ B)) := by
  constructor
  · apply bounded_progressions_of_eventual_prime_sums A B hB _ d hd
    filter_upwards [h] with n hn hmem
    exact hn.mp hmem
  · apply bounded_progressions_of_eventual_prime_sums B A hA _ d hd
    filter_upwards [h] with n hn hmem
    rw [add_comm] at hmem
    exact hn.mp hmem

#print axioms no_progression_of_prime_not_dvd
#print axioms progression_primorial_dvd_step
#print axioms progression_primorial_le_step
#print axioms progression_length_le_step
#print axioms progression_length_lt_step
#print axioms bounded_progressions_of_eventual_prime_sums
#print axioms both_factors_have_bounded_progressions

end OstmannProgression
