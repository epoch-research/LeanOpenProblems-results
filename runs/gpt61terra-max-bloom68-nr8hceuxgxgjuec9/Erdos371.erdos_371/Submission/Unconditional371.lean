import Submission.Elementary371

/-!
# Unconditional partial results for Erdős problem 371

This module does not import the specification and does not prove the conjectured
one-half density of rises.  It gives explicit unbounded families of rises and
falls, and proves that a fixed bound on the largest prime factor occurs with
ordinary density zero.  It also identifies the side of a consecutive pair
that contains the largest prime factor of the product.

`Nat.maxPrimeFac` has the Mathlib conventions `P(0) = 0` and `P(1) = 1`.
The density statements use `Set.HasDensity`, based on counts in `[0, N)`.
-/

open Filter
open scoped Topology

namespace Erdos371Partial

/-- Every prime gives a rise immediately before it. -/
theorem rise_at_prime_pred (p : ℕ) (hp : p.Prime) :
    Nat.maxPrimeFac (p - 1) < Nat.maxPrimeFac (p - 1 + 1) := by
  have hp_pos := hp.pos
  have hsucc : p - 1 + 1 = p := by omega
  rw [hsucc, hp.maxPrimeFac_eq_self]
  have hle : Nat.maxPrimeFac (p - 1) ≤ p - 1 := Nat.maxPrimeFac_le
  omega

/-- Every power of two of exponent at least two gives a fall immediately before it. -/
theorem fall_at_two_pow_pred (k : ℕ) (hk : 2 ≤ k) :
    Nat.maxPrimeFac (2 ^ k - 1 + 1) < Nat.maxPrimeFac (2 ^ k - 1) := by
  have hpow : k < 2 ^ k := k.lt_two_pow_self
  have hsucc : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  have hnext : Nat.maxPrimeFac (2 ^ k - 1 + 1) = 2 := by
    rw [hsucc, Nat.maxPrimeFac_pow (by omega), Nat.prime_two.maxPrimeFac_eq_self]
  have hn : 1 < 2 ^ k - 1 := by omega
  have hlarge := (Nat.one_lt_maxPrimeFac_iff (2 ^ k - 1)).2 hn
  have hne := Erdos371Aux.maxPrimeFac_succ_ne (2 ^ k - 1)
  omega

/-- The set of rise indices is unbounded. -/
theorem rise_unbounded (m : ℕ) :
    ∃ n ≥ m, Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - 1, ?_, rise_at_prime_pred p hp⟩
  omega

/-- The set of fall indices is unbounded. -/
theorem fall_unbounded (m : ℕ) :
    ∃ n ≥ m, Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n := by
  refine ⟨2 ^ (m + 2) - 1, ?_, fall_at_two_pow_pred (m + 2) (by omega)⟩
  have hpow := (m + 2).lt_two_pow_self
  omega

/-- Infinitely many consecutive pairs exhibit a rise. -/
theorem rise_infinite :
    {n : ℕ | Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1)}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  intro hbounded
  obtain ⟨m, hm⟩ := hbounded
  obtain ⟨n, hn, hmem⟩ := rise_unbounded (m + 1)
  have hle := hm hmem
  omega

/-- Infinitely many consecutive pairs exhibit a fall. -/
theorem fall_infinite :
    {n : ℕ | Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  intro hbounded
  obtain ⟨m, hm⟩ := hbounded
  obtain ⟨n, hn, hmem⟩ := fall_unbounded (m + 1)
  have hle := hm hmem
  omega

/--
An explicit `O_B(sqrt N)` bound.  The extra `1` accounts for zero, which is
not among Mathlib's smooth numbers.
-/
theorem bounded_maxPrimeFac_count (N B : ℕ) :
    ({n : ℕ | Nat.maxPrimeFac n ≤ B} ∩ Set.Iio N).ncard ≤
      1 + 2 ^ (B + 1).primesBelow.card * N.sqrt := by
  let T := N.smoothNumbersUpTo (B + 1)
  have hsub : ({n : ℕ | Nat.maxPrimeFac n ≤ B} ∩ Set.Iio N) ⊆
      insert 0 (↑T : Set ℕ) := by
    intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · have hsm : n ∈ Nat.smoothNumbers (B + 1) := by
        apply Nat.mem_smoothNumbers'.2
        intro p hp hpdvd
        have hpmax := Nat.le_maxPrimeFac hn0 hp hpdvd
        have hnmax : Nat.maxPrimeFac n ≤ B := hn.1
        omega
      have hT : n ∈ T := by
        apply Nat.mem_smoothNumbersUpTo.2
        exact ⟨le_of_lt hn.2, hsm⟩
      simp [hT]
  calc
    _ ≤ (insert 0 (↑T : Set ℕ)).ncard :=
      Set.ncard_le_ncard hsub (T.finite_toSet.insert 0)
    _ ≤ T.card + 1 := by
      simpa using Set.ncard_insert_le 0 (↑T : Set ℕ)
    _ ≤ 1 + 2 ^ (B + 1).primesBelow.card * N.sqrt := by
      have hh := Nat.smoothNumbersUpTo_card_le N (B + 1)
      dsimp [T]
      omega

/-- For every fixed bound, the integers with bounded largest prime factor have ordinary density zero. -/
theorem bounded_maxPrimeFac_density_zero (B : ℕ) :
    {n : ℕ | Nat.maxPrimeFac n ≤ B}.HasDensity 0 := by
  unfold Set.HasDensity Set.partialDensity
  simp only [Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  let C : ℝ := (2 ^ (B + 1).primesBelow.card : ℕ)
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hroot : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) + C * (Real.sqrt (n : ℝ))⁻¹)
      atTop (𝓝 0) := by
    simpa using h1.add (tendsto_const_nhds.mul hroot)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro n
    positivity
  · intro n
    have hc : ((({m : ℕ | Nat.maxPrimeFac m ≤ B} ∩ Set.Iio n).ncard : ℕ) : ℝ) ≤
        1 + C * Real.sqrt (n : ℝ) := by
      calc
        _ ≤ ((1 + 2 ^ (B + 1).primesBelow.card * n.sqrt : ℕ) : ℝ) := by
          exact_mod_cast bounded_maxPrimeFac_count n B
        _ = 1 + C * (n.sqrt : ℝ) := by simp [C]
        _ ≤ 1 + C * Real.sqrt (n : ℝ) := by
          gcongr
          exact Real.nat_sqrt_le_real_sqrt
    calc
      _ ≤ (1 + C * Real.sqrt (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
      _ = (1 : ℝ) / (n : ℝ) + C * (Real.sqrt (n : ℝ))⁻¹ := by
        rw [add_div, mul_div_assoc, Real.sqrt_div_self]

/-- For positive `n`, the product's largest prime factor is the larger of the two. -/
theorem maxPrimeFac_consecutive_mul {n : ℕ} (hn : 0 < n) :
    Nat.maxPrimeFac (n * (n + 1)) =
      max (Nat.maxPrimeFac n) (Nat.maxPrimeFac (n + 1)) := by
  exact Nat.maxPrimeFac_mul (by omega) (by omega)

/-- For `n > 0`, a rise means the product's largest prime factor divides `n + 1`. -/
theorem rise_iff_product_max_dvd_succ {n : ℕ} (hn : 0 < n) :
    Nat.maxPrimeFac n < Nat.maxPrimeFac (n + 1) ↔
      Nat.maxPrimeFac (n * (n + 1)) ∣ n + 1 := by
  have hprod : 1 < n * (n + 1) := by nlinarith
  have hprime : Nat.Prime (Nat.maxPrimeFac (n * (n + 1))) :=
    Nat.prime_maxPrimeFac_of_one_lt _ hprod
  have hmax := maxPrimeFac_consecutive_mul hn
  constructor
  · intro hrise
    rw [hmax, max_eq_right hrise.le]
    exact Nat.maxPrimeFac_dvd
  · intro hd
    have hdmax := Nat.le_maxPrimeFac (by omega : n + 1 ≠ 0) hprime hd
    rw [hmax] at hdmax
    have hle : Nat.maxPrimeFac n ≤ Nat.maxPrimeFac (n + 1) :=
      (le_max_left _ _).trans hdmax
    have hne := Erdos371Aux.maxPrimeFac_succ_ne n
    omega

/-- For `n > 0`, a fall means the product's largest prime factor divides `n`. -/
theorem fall_iff_product_max_dvd_left {n : ℕ} (hn : 0 < n) :
    Nat.maxPrimeFac (n + 1) < Nat.maxPrimeFac n ↔
      Nat.maxPrimeFac (n * (n + 1)) ∣ n := by
  have hprod : 1 < n * (n + 1) := by nlinarith
  have hprime : Nat.Prime (Nat.maxPrimeFac (n * (n + 1))) :=
    Nat.prime_maxPrimeFac_of_one_lt _ hprod
  have hmax := maxPrimeFac_consecutive_mul hn
  constructor
  · intro hfall
    rw [hmax, max_eq_left hfall.le]
    exact Nat.maxPrimeFac_dvd
  · intro hd
    have hdmax := Nat.le_maxPrimeFac (by omega : n ≠ 0) hprime hd
    rw [hmax] at hdmax
    have hle : Nat.maxPrimeFac (n + 1) ≤ Nat.maxPrimeFac n :=
      (le_max_right _ _).trans hdmax
    have hne := Erdos371Aux.maxPrimeFac_succ_ne n
    omega

/-- For positive `n`, the largest prime factor of the product divides exactly one side. -/
theorem product_max_dvd_left_iff_not_dvd_succ {n : ℕ} (hn : 0 < n) :
    Nat.maxPrimeFac (n * (n + 1)) ∣ n ↔
      ¬ Nat.maxPrimeFac (n * (n + 1)) ∣ n + 1 := by
  rw [← fall_iff_product_max_dvd_left hn, ← rise_iff_product_max_dvd_succ hn]
  have hne := Erdos371Aux.maxPrimeFac_succ_ne n
  omega

end Erdos371Partial
