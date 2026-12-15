import Submission.Spec

/-!
# Divisor bounds for sums of two cubes

For a nonzero sum of two cubes, the sum of the cube roots is a divisor of the
number.  That divisor determines the roots up to exchanging them, giving at
most two ordered representations per divisor.  The usual prime-factorization
formula then gives polynomial-in-logarithm bounds when the number of distinct
prime factors is bounded.  This does not assert a uniform bound when the number
of distinct prime factors is unbounded.
-/

open AdditiveCombinatorics Asymptotics Filter Finset

namespace Erdos829

/-- Equal nonzero sums of two cubes with equal sums of roots are equal up to order. -/
theorem equal_pair_of_sum_cube_sum {a b c d : ℕ} (hn : a ^ 3 + b ^ 3 ≠ 0)
    (hs : a + b = c + d) (hc : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hs_pos : 0 < a + b := by
    by_contra! h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb] at hn
  have hi : (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a + b) * (a * b) := by ring
  have hi' : (c + d) ^ 3 = c ^ 3 + d ^ 3 + 3 * (c + d) * (c * d) := by ring
  rw [← hs, ← hc] at hi'
  have hm : 3 * (a + b) * (a * b) = 3 * (a + b) * (c * d) := by omega
  have hp : a * b = c * d := Nat.eq_of_mul_eq_mul_left (by omega) hm
  have hsi : (a : ℤ) + b = c + d := by exact_mod_cast hs
  have hpi : (a : ℤ) * b = c * d := by exact_mod_cast hp
  have hpairs : ((a : ℤ) - c) * ((a : ℤ) - d) = 0 := by
    calc
      _ = (a : ℤ) ^ 2 - a * (c + d) + c * d := by ring
      _ = (a : ℤ) ^ 2 - a * (a + b) + a * b := by rw [← hsi, ← hpi]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hpairs with h | h
  · have hac : a = c := by exact_mod_cast sub_eq_zero.mp h
    left
    exact ⟨hac, by omega⟩
  · have had : a = d := by exact_mod_cast sub_eq_zero.mp h
    right
    exact ⟨had, by omega⟩

private def cubeRoot (n : ℕ) : ℕ := Nat.nthRoot 3 n

private theorem cubeRoot_spec {n : ℕ} (h : n ∈ cubes) : (cubeRoot n) ^ 3 = n :=
  (Nat.exists_pow_eq_iff' (by decide)).mp h

/-- For `n ≠ 0`, the number of ordered representations of `n` as a sum of two
cubes is at most twice the number of its positive divisors. -/
theorem sumRep_le_twice_divisors (n : ℕ) (hn : n ≠ 0) :
    sumRep cubes n ≤ 2 * n.divisors.card := by
  classical
  rw [sumRep_def]
  let A : Finset (ℕ × ℕ) := (antidiagonal n).filter
    (fun p => p.1 ∈ cubes ∧ p.2 ∈ cubes)
  -- The Boolean remembers the order of the roots; their sum is the divisor.
  let f : (ℕ × ℕ) → (ℕ × Bool) := fun p =>
    (cubeRoot p.1 + cubeRoot p.2, decide (cubeRoot p.1 ≤ cubeRoot p.2))
  have hcard : A.card ≤ (n.divisors ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'.1
      have hcube1 := cubeRoot_spec hp'.2.1
      have hcube2 := cubeRoot_spec hp'.2.2
      apply Finset.mem_product.mpr
      constructor
      · apply Nat.mem_divisors.mpr
        refine ⟨?_, hn⟩
        have hdvd : cubeRoot p.1 + cubeRoot p.2 ∣
            (cubeRoot p.1) ^ 3 + (cubeRoot p.2) ^ 3 :=
          (show Odd 3 by decide).nat_add_dvd_pow_add_pow _ _
        simpa only [hcube1, hcube2, hpsum] using hdvd
      · exact Finset.mem_univ _
    · intro p hp q hq heq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hpsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp'.1
      have hqsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'.1
      have hp1 := cubeRoot_spec hp'.2.1
      have hp2 := cubeRoot_spec hp'.2.2
      have hq1 := cubeRoot_spec hq'.2.1
      have hq2 := cubeRoot_spec hq'.2.2
      have hs : cubeRoot p.1 + cubeRoot p.2 = cubeRoot q.1 + cubeRoot q.2 :=
        congrArg Prod.fst heq
      have ho : (cubeRoot p.1 ≤ cubeRoot p.2) ↔ (cubeRoot q.1 ≤ cubeRoot q.2) :=
        decide_eq_decide.mp (congrArg Prod.snd heq)
      have hc : (cubeRoot p.1) ^ 3 + (cubeRoot p.2) ^ 3 =
          (cubeRoot q.1) ^ 3 + (cubeRoot q.2) ^ 3 := by
        rw [hp1, hp2, hq1, hq2, hpsum, hqsum]
      have hne : (cubeRoot p.1) ^ 3 + (cubeRoot p.2) ^ 3 ≠ 0 := by
        rw [hp1, hp2, hpsum]
        exact hn
      have hpair := equal_pair_of_sum_cube_sum hne hs hc
      have ha : cubeRoot p.1 = cubeRoot q.1 := by
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ha
        · by_cases hpord : cubeRoot p.1 ≤ cubeRoot p.2
          · have hqord := ho.mp hpord
            omega
          · have hqord : ¬ cubeRoot q.1 ≤ cubeRoot q.2 := fun h => hpord (ho.mpr h)
            omega
      have hb : cubeRoot p.2 = cubeRoot q.2 := by omega
      apply Prod.ext
      · calc
          p.1 = (cubeRoot p.1) ^ 3 := hp1.symm
          _ = (cubeRoot q.1) ^ 3 := by rw [ha]
          _ = q.1 := hq1
      · calc
          p.2 = (cubeRoot p.2) ^ 3 := hp2.symm
          _ = (cubeRoot q.2) ^ 3 := by rw [hb]
          _ = q.2 := hq2
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_bool,
    Nat.mul_comm, A] using hcard

/-- The divisor-count bound with exponent equal to the number of distinct
prime divisors.  Here `Nat.log 2` is the integer base-two logarithm. -/
theorem divisors_card_le_log_pow_primeFactors (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ≤ (Nat.log 2 n + 1) ^ n.primeFactors.card := by
  calc
    _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      rw [Nat.card_divisors hn]
    _ ≤ (Nat.log 2 n + 1) ^ n.primeFactors.card := by
      apply Finset.prod_le_pow_card
      intro p hp
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
      have hpow : 2 ^ n.factorization p ≤ n :=
        (Nat.pow_le_pow_left hp2 _).trans (Nat.ordProj_le p hn)
      exact Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) hpow) 1

/-- A pointwise logarithmic bound whose exponent is the actual number of
distinct prime divisors of `n`. -/
theorem sumRep_le_log_pow_primeFactors (n : ℕ) (hn : n ≠ 0) :
    sumRep cubes n ≤ 2 * (Nat.log 2 n + 1) ^ n.primeFactors.card :=
  (sumRep_le_twice_divisors n hn).trans
    (Nat.mul_le_mul_left 2 (divisors_card_le_log_pow_primeFactors n hn))

/-- If `n` has at most `K` distinct prime factors, its divisor count is
bounded by a degree-`K` polynomial in its integer logarithm. -/
theorem divisors_card_le_log_pow_of_primeFactors_card_le (K n : ℕ) (hn : n ≠ 0)
    (hK : n.primeFactors.card ≤ K) :
    n.divisors.card ≤ (Nat.log 2 n + 1) ^ K :=
  (divisors_card_le_log_pow_primeFactors n hn).trans
    (Nat.pow_le_pow_right (by omega) hK)

/-- A fully pointwise bound for the representation count on numbers with at
most `K` distinct prime factors.  This includes `n = 1` and `K = 0`. -/
theorem sumRep_le_log_pow_of_primeFactors_card_le (K n : ℕ) (hn : n ≠ 0)
    (hK : n.primeFactors.card ≤ K) :
    sumRep cubes n ≤ 2 * (Nat.log 2 n + 1) ^ K :=
  (sumRep_le_twice_divisors n hn).trans
    (Nat.mul_le_mul_left 2 (divisors_card_le_log_pow_of_primeFactors_card_le K n hn hK))

private theorem natLog_two_add_one_le (n : ℕ) (hn : 2 ≤ n) :
    (Nat.log 2 n : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log n := by
  have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    simpa [Real.logb] using (Real.natLog_le_logb n 2)
  have hlog : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hone : 1 ≤ Real.log (n : ℝ) / Real.log 2 := by
    apply (le_div_iff₀ hpos).2
    simpa using hlog
  calc
    _ ≤ Real.log n / Real.log 2 + Real.log n / Real.log 2 := add_le_add hnat hone
    _ = _ := by ring

/-- An explicit real-logarithm estimate for the divisor count when `n ≥ 2`. -/
theorem divisors_card_le_real_log_pow_of_primeFactors_card_le (K n : ℕ)
    (hn : 2 ≤ n) (hK : n.primeFactors.card ≤ K) :
    (n.divisors.card : ℝ) ≤ (2 / Real.log 2) ^ K * (Real.log n) ^ K := by
  have hnat : (n.divisors.card : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) ^ K := by
    exact_mod_cast divisors_card_le_log_pow_of_primeFactors_card_le K n (by omega) hK
  calc
    _ ≤ ((Nat.log 2 n : ℝ) + 1) ^ K := hnat
    _ ≤ ((2 / Real.log 2) * Real.log n) ^ K := by
      gcongr
      exact natLog_two_add_one_le n hn
    _ = _ := mul_pow _ _ _

/-- An explicit real-logarithm estimate for the representation count when
`n ≥ 2` and `n` has at most `K` distinct prime factors. -/
theorem sumRep_le_real_log_pow_of_primeFactors_card_le (K n : ℕ)
    (hn : 2 ≤ n) (hK : n.primeFactors.card ≤ K) :
    (sumRep cubes n : ℝ) ≤ 2 * (2 / Real.log 2) ^ K * (Real.log n) ^ K := by
  have hrep : (sumRep cubes n : ℝ) ≤ 2 * (n.divisors.card : ℝ) := by
    exact_mod_cast sumRep_le_twice_divisors n (by omega)
  calc
    _ ≤ 2 * (n.divisors.card : ℝ) := hrep
    _ ≤ 2 * ((2 / Real.log 2) ^ K * (Real.log n) ^ K) :=
      mul_le_mul_of_nonneg_left
        (divisors_card_le_real_log_pow_of_primeFactors_card_le K n hn hK) (by norm_num)
    _ = _ := by ring

/-- The divisor-count function is `O((log n)^K)` on the integers with at most
`K` distinct prime factors. -/
theorem divisors_bounded_prime_factors_polylog (K : ℕ) :
    (fun n : ℕ => (n.divisors.card : ℝ)) =O[
      atTop ⊓ 𝓟 {n : ℕ | n.primeFactors.card ≤ K}]
      (fun n : ℕ => (Real.log n) ^ K) := by
  let L : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | n.primeFactors.card ≤ K}
  have hn : ∀ᶠ n : ℕ in L, 2 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 2)
  have hK : ∀ᶠ n : ℕ in L, n.primeFactors.card ≤ K :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  apply IsBigO.of_bound ((2 / Real.log 2) ^ K)
  filter_upwards [hn, hK] with n hn hK
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) K)]
  exact divisors_card_le_real_log_pow_of_primeFactors_card_le K n hn hK

/-- On integers with at most `K` distinct prime factors, the number of ordered
representations as a sum of two cubes is `O((log n)^K)`.  For `K ≥ 1` the
restricted filter is nontrivial, since it contains arbitrarily large primes.
For `K = 0` it is eventually empty; the pointwise result above still covers
`n = 1`. -/
theorem bounded_prime_factors_polylog (K : ℕ) :
    (fun n : ℕ => (sumRep cubes n : ℝ)) =O[
      atTop ⊓ 𝓟 {n : ℕ | n.primeFactors.card ≤ K}]
      (fun n : ℕ => (Real.log n) ^ K) := by
  let L : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | n.primeFactors.card ≤ K}
  have hn : ∀ᶠ n : ℕ in L, 2 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 2)
  have hK : ∀ᶠ n : ℕ in L, n.primeFactors.card ≤ K :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  apply IsBigO.of_bound (2 * (2 / Real.log 2) ^ K)
  filter_upwards [hn, hK] with n hn hK
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) K)]
  exact sumRep_le_real_log_pow_of_primeFactors_card_le K n hn hK

end Erdos829
