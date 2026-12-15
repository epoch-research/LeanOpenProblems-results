import Mathlib

/-!
# Elementary prime-reciprocal interval bound

The smooth-divisor step of the Erdos argument needs only a constant bound for
`∑_{y ≤ p ≤ y²} 1/p`, not the full asymptotic form of Mertens' theorem.
We prove the stronger explicit estimate `≤ 4` for every real `y > 1`.

The proof is elementary: count multiples, use `∑_{d|n} Λ(d) = log n`, and
obtain `∑_{m≤N} Λ(m)/m ≤ 2 log N`.  Restricting to primes in `[y,z]` then
bounds the reciprocal sum by `2 log z / log y`.
-/

open Finset
open scoped ArithmeticFunction.vonMangoldt
namespace Erdos975PrimeIntervals975

/-- For `q ≤ N`, the number of multiples of `q` in `1..N` is at least
`N/(2q)`. -/
theorem half_real_div_le_nat_div (N q : ℕ) (hq : 0 < q) (hqN : q ≤ N) :
    (N : ℝ) / (2 * (q : ℝ)) ≤ ((N / q : ℕ) : ℝ) := by
  have hquot : 0 < N / q := Nat.div_pos hqN hq
  have hmod : N % q < q := Nat.mod_lt N hq
  have heq := Nat.div_add_mod N q
  have hnat : N ≤ 2 * q * (N / q) := by
    nlinarith [Nat.mul_le_mul_left q (show 1 ≤ N / q by omega)]
  have hreal : (N : ℝ) ≤ 2 * (q : ℝ) * ((N / q : ℕ) : ℝ) := by exact_mod_cast hnat
  apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).2
  nlinarith

/-- Interchange the sum over divisors with the count of their positive
multiples; no multiplicativity or sign hypotheses are needed. -/
theorem sum_multiples_eq_sum_divisors (N : ℕ) (a : ℕ → ℝ) :
    (∑ q ∈ Ioc 0 N, ((N / q : ℕ) : ℝ) * a q) =
      ∑ n ∈ Ioc 0 N, ∑ q ∈ n.divisors, a q := by
  classical
  calc
    (∑ q ∈ Ioc 0 N, ((N / q : ℕ) : ℝ) * a q) =
        ∑ q ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, if q ∣ n then a q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        Nat.Ioc_filter_dvd_card_eq_div]
    _ = ∑ n ∈ Ioc 0 N, ∑ q ∈ Ioc 0 N, if q ∣ n then a q else 0 := Finset.sum_comm
    _ = ∑ n ∈ Ioc 0 N, ∑ q ∈ n.divisors, a q := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnpos : 0 < n := (mem_Ioc.mp hn).1
      have hnN : n ≤ N := (mem_Ioc.mp hn).2
      have hset : (Ioc 0 N).filter (fun q ↦ q ∣ n) = n.divisors := by
        ext q
        simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hdvd⟩
          exact ⟨hdvd, by omega⟩
        · rintro ⟨hdvd, _⟩
          have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hdvd hnpos
          have hqn : q ≤ n := Nat.le_of_dvd hnpos hdvd
          exact ⟨⟨hqpos, hqn.trans hnN⟩, hdvd⟩
      rw [← Finset.sum_filter, hset]

/-- General harmonic-to-divisor-sum comparison for nonnegative weights. -/
theorem harmonic_weight_le_divisor_average (N : ℕ) (a : ℕ → ℝ)
    (ha : ∀ q : ℕ, 0 ≤ a q) :
    (N : ℝ) * (∑ q ∈ Ioc 0 N, a q / (q : ℝ)) ≤
      2 * ∑ n ∈ Ioc 0 N, ∑ q ∈ n.divisors, a q := by
  rw [← sum_multiples_eq_sum_divisors N a, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hqpos : 0 < q := (mem_Ioc.mp hq).1
  have hqN : q ≤ N := (mem_Ioc.mp hq).2
  have hh := half_real_div_le_nat_div N q hqpos hqN
  calc
    (N : ℝ) * (a q / (q : ℝ)) = 2 * ((N : ℝ) / (2 * (q : ℝ))) * a q := by ring
    _ ≤ 2 * ((N / q : ℕ) : ℝ) * a q := by gcongr; exact ha q
    _ = 2 * (((N / q : ℕ) : ℝ) * a q) := by ring

/-- A uniform logarithmic upper bound for the von Mangoldt harmonic sum. -/
theorem vonMangoldt_harmonic_le_two_log (N : ℕ) (hN : 1 ≤ N) :
    (∑ q ∈ Ioc 0 N, Λ q / (q : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmass := harmonic_weight_le_divisor_average N (fun q ↦ Λ q)
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hlogsum : (∑ n ∈ Ioc 0 N, ∑ q ∈ n.divisors, Λ q) ≤
      (N : ℝ) * Real.log (N : ℝ) := by
    calc
      _ = ∑ n ∈ Ioc 0 N, Real.log (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        exact ArithmeticFunction.vonMangoldt_sum
      _ ≤ ∑ _n ∈ Ioc 0 N, Real.log (N : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hn).2
        exact Real.log_le_log hnpos hnN
      _ = (N : ℝ) * Real.log (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hbound : (N : ℝ) * (∑ q ∈ Ioc 0 N, Λ q / (q : ℝ)) ≤
      (N : ℝ) * (2 * Real.log (N : ℝ)) := by
    calc
      _ ≤ 2 * ∑ n ∈ Ioc 0 N, ∑ q ∈ n.divisors, Λ q := hmass
      _ ≤ 2 * ((N : ℝ) * Real.log (N : ℝ)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hbound hNpos

/-- The corresponding upper bound with only primes retained. -/
theorem prime_log_harmonic_le_two_log (N : ℕ) (hN : 1 ≤ N) :
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) ≤
      2 * Real.log (N : ℝ) := by
  have hsub : Nat.primesLE N ⊆ Ioc 0 N := by
    intro p hp
    have hp' := Nat.mem_primesLE.mp hp
    exact mem_Ioc.mpr ⟨hp'.2.pos, hp'.1⟩
  calc
    (∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ Nat.primesLE N, Λ p / (p : ℝ) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
    _ ≤ ∑ q ∈ Ioc 0 N, Λ q / (q : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro q _ _; positivity)
    _ ≤ 2 * Real.log (N : ℝ) := vonMangoldt_harmonic_le_two_log N hN

/-- Primes in the closed real interval `[y,z]`. -/
noncomputable def primeInterval (y z : ℝ) : Finset ℕ := by
  classical
  exact (Nat.primesLE ⌊z⌋₊).filter (fun p ↦ y ≤ (p : ℝ))

/-- A log-ratio bound for prime reciprocals in a real interval. -/
theorem prime_reciprocal_interval_le (y z : ℝ) (hy : 1 < y) (hyz : y ≤ z) :
    (∑ p ∈ primeInterval y z, (1 : ℝ) / (p : ℝ)) ≤
      2 * Real.log z / Real.log y := by
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hz0 : 0 ≤ z := by linarith
  have hNz : (1 : ℝ) ≤ z := by linarith
  have hN : 1 ≤ ⌊z⌋₊ := (Nat.one_le_floor_iff z).2 hNz
  have hNpos : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
  have hsub : primeInterval y z ⊆ Nat.primesLE ⌊z⌋₊ := by
    intro p hp
    exact (mem_filter.mp hp).1
  have hsum : Real.log y * (∑ p ∈ primeInterval y z, (1 : ℝ) / (p : ℝ)) ≤
      2 * Real.log z := by
    calc
      _ = ∑ p ∈ primeInterval y z, Real.log y / (p : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ ∑ p ∈ primeInterval y z, Real.log (p : ℝ) / (p : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpy : y ≤ (p : ℝ) := (mem_filter.mp hp).2
        have hlog : Real.log y ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hpy
        exact div_le_div_of_nonneg_right hlog (by positivity)
      _ ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by
          intro p hp _
          positivity [Real.log_natCast_nonneg p])
      _ ≤ 2 * Real.log (⌊z⌋₊ : ℝ) := prime_log_harmonic_le_two_log ⌊z⌋₊ hN
      _ ≤ 2 * Real.log z :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hNpos (Nat.floor_le hz0)) (by norm_num)
  apply (le_div_iff₀ hlogy).2
  nlinarith

/-- **Prime-reciprocal interval estimate used by the smooth-divisor sieve:**
for every real `y > 1`, the reciprocal sum over primes in `[y,y²]` is at
most `4`.  This is weaker than Mertens' asymptotic but sufficient for the
constant bound on each logarithmic prime band. -/
theorem prime_reciprocal_between_y_and_y_sq_le_four (y : ℝ) (hy : 1 < y) :
    (∑ p ∈ primeInterval y (y ^ 2), (1 : ℝ) / (p : ℝ)) ≤ 4 := by
  have hy2 : y ≤ y ^ 2 := by nlinarith
  calc
    _ ≤ 2 * Real.log (y ^ 2) / Real.log y := prime_reciprocal_interval_le y (y ^ 2) hy hy2
    _ = 4 := by
      rw [Real.log_pow]
      have hlog : Real.log y ≠ 0 := (Real.log_pos hy).ne'
      field_simp
      norm_num

#print axioms half_real_div_le_nat_div
#print axioms sum_multiples_eq_sum_divisors
#print axioms harmonic_weight_le_divisor_average
#print axioms vonMangoldt_harmonic_le_two_log
#print axioms prime_log_harmonic_le_two_log
#print axioms prime_reciprocal_interval_le
#print axioms prime_reciprocal_between_y_and_y_sq_le_four

end Erdos975PrimeIntervals975
