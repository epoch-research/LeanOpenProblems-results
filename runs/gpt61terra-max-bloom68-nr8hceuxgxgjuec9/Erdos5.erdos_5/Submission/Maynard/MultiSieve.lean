import Mathlib

/-!
# Finite multidimensional Selberg weights and the prime detector

This file develops the exact finite algebra at the start of Maynard's sieve.
The divisors are indexed by distinct tuple coordinates and the support can be
an arbitrary finite set; in particular these are not the one-dimensional GPY
weights.  The square expands into simultaneous lcm-divisibility conditions,
and the combined lcm is at most `R²` when both divisor products are at most
`R`.  Positivity of the weighted first moment detects any prescribed number
of prime shifts.  The necessary asymptotic evaluation of these multidimensional
moments is deliberately not asserted here.
-/

open Filter Finset Set Real
open scoped BigOperators

namespace Maynard.MultiSieve

/-- Simultaneous divisor conditions for a vector of shifts. -/
def DividesShifts {k : ℕ} (h d : Fin k → ℕ) (n : ℕ) : Prop :=
  ∀ i, d i ∣ n + h i

instance decidableDividesShifts {k : ℕ} (h d : Fin k → ℕ) (n : ℕ) :
    Decidable (DividesShifts h d n) := by
  unfold DividesShifts
  infer_instance

/-- A multidimensional divisor sum with completely general finite support. -/
noncomputable def divisorSum {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, if DividesShifts h d n then coeff d else 0

/-- The nonnegative square weight used in the multidimensional sieve. -/
noncomputable def sieveWeight {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (n : ℕ) : ℝ :=
  (divisorSum D coeff h n) ^ 2

theorem sieveWeight_nonneg {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (n : ℕ) :
    0 ≤ sieveWeight D coeff h n := sq_nonneg _

/-- The coordinatewise lcm combines two sets of divisor restrictions. -/
def coordLcm {k : ℕ} (d e : Fin k → ℕ) : Fin k → ℕ :=
  fun i => Nat.lcm (d i) (e i)

theorem divides_coordLcm_iff {k : ℕ} (h d e : Fin k → ℕ) (n : ℕ) :
    DividesShifts h (coordLcm d e) n ↔
      DividesShifts h d n ∧ DividesShifts h e n := by
  simp only [DividesShifts, coordLcm, Nat.lcm_dvd_iff, forall_and]

/-- Exact pointwise square expansion, with no coprimality assumptions. -/
theorem sieveWeight_expand {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (n : ℕ) :
    sieveWeight D coeff h n = ∑ d ∈ D, ∑ e ∈ D,
      if DividesShifts h (coordLcm d e) n then coeff d * coeff e else 0 := by
  classical
  unfold sieveWeight divisorSum
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  by_cases hdn : DividesShifts h d n <;> by_cases hen : DividesShifts h e n <;>
    simp [divides_coordLcm_iff, hdn, hen]

/-- Exact square expansion after summing against an arbitrary real weight.
This simultaneously covers unweighted mass and each prime-indicator moment. -/
theorem weighted_moment_expand {k : ℕ} (A : Finset ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (v : ℕ → ℝ) :
    (∑ n ∈ A, v n * sieveWeight D coeff h n) =
      ∑ d ∈ D, ∑ e ∈ D, (coeff d * coeff e) *
        ∑ n ∈ A, if DividesShifts h (coordLcm d e) n then v n else 0 := by
  classical
  simp_rw [sieveWeight_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro n hn
  by_cases ht : DividesShifts h (coordLcm d e) n
  · simp only [if_pos ht]
    ring
  · simp [ht]

/-- The common period of the simultaneous divisibility conditions. -/
def commonModulus {k : ℕ} (d e : Fin k → ℕ) : ℕ :=
  Finset.univ.lcm (coordLcm d e)

/-- The period divides the product of the two divisor products. -/
theorem commonModulus_dvd_product {k : ℕ} (d e : Fin k → ℕ) :
    commonModulus d e ∣ (∏ i, d i) * (∏ i, e i) := by
  unfold commonModulus
  have h := Finset.lcm_dvd_prod (Finset.univ : Finset (Fin k)) (coordLcm d e)
  have hdvd : (∏ i, coordLcm d e i) ∣ ∏ i, d i * e i := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    exact Nat.lcm_dvd_mul (d i) (e i)
  have heq : (∏ i, d i * e i) = (∏ i, d i) * (∏ i, e i) := Finset.prod_mul_distrib
  exact h.trans (hdvd.trans (dvd_of_eq heq))

/-- Maynard's product support entails the same `R²` modulus ceiling required
for a fixed-power Bombieri–Vinogradov input. -/
theorem commonModulus_le_level_sq {k R : ℕ} (d e : Fin k → ℕ)
    (hdpos : ∀ i, 0 < d i) (hepos : ∀ i, 0 < e i)
    (hdR : (∏ i, d i) ≤ R) (heR : (∏ i, e i) ≤ R) :
    commonModulus d e ≤ R ^ 2 := by
  have hp₁ : 0 < ∏ i, d i := Finset.prod_pos (fun i hi => hdpos i)
  have hp₂ : 0 < ∏ i, e i := Finset.prod_pos (fun i hi => hepos i)
  have hdiv := commonModulus_dvd_product d e
  have hle := Nat.le_of_dvd (Nat.mul_pos hp₁ hp₂) hdiv
  exact hle.trans (by nlinarith)

/-- The real-valued prime indicator. -/
noncomputable def primeIndicator (n : ℕ) : ℝ := if n.Prime then 1 else 0

/-- Number of prime shifts as a real, in the correct coordinate convention. -/
noncomputable def primeCount {k : ℕ} (h : Fin k → ℕ) (n : ℕ) : ℝ :=
  ∑ i : Fin k, primeIndicator (n + h i)

theorem primeCount_eq_card {k : ℕ} (h : Fin k → ℕ) (n : ℕ) :
    primeCount h n = ((Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card : ℝ) := by
  classical
  unfold primeCount primeIndicator
  exact Finset.sum_boole _ _

/-- The mass and prime-indexed moments of the actual nonnegative weight. -/
noncomputable def mass {k : ℕ} (A : Finset ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) : ℝ :=
  ∑ n ∈ A, sieveWeight D coeff h n

noncomputable def primeMoment {k : ℕ} (A : Finset ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∑ n ∈ A, primeIndicator (n + h i) * sieveWeight D coeff h n

/-- The weighted prime count splits exactly into the individual moments. -/
theorem sum_primeMoments_eq {k : ℕ} (A : Finset ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) :
    (∑ i : Fin k, primeMoment A D coeff h i) =
      ∑ n ∈ A, primeCount h n * sieveWeight D coeff h n := by
  classical
  unfold primeMoment primeCount
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- The abstract Maynard detector: a first moment exceeding `r` times the
mass yields a translation with at least `r+1` prime tuple components. -/
theorem more_than_r_primes_of_moment {k r : ℕ} (A : Finset ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hpos : (r : ℝ) * mass A D coeff h < ∑ i : Fin k, primeMoment A D coeff h i) :
    ∃ n ∈ A, 0 < sieveWeight D coeff h n ∧
      r < (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  classical
  rw [sum_primeMoments_eq] at hpos
  unfold mass at hpos
  have hex : ∃ n ∈ A, (r : ℝ) * sieveWeight D coeff h n <
      primeCount h n * sieveWeight D coeff h n := by
    by_contra hn
    push Not at hn
    have hsum := Finset.sum_le_sum hn
    rw [← Finset.mul_sum] at hsum
    linarith
  obtain ⟨n, hnA, hn⟩ := hex
  have hw0 := sieveWeight_nonneg D coeff h n
  have hwpos : 0 < sieveWeight D coeff h n := by
    by_contra hnpos
    have hz : sieveWeight D coeff h n = 0 := by linarith
    simp [hz] at hn
  have hcount : (r : ℝ) < primeCount h n := by
    exact (mul_lt_mul_iff_of_pos_right hwpos).1 hn
  rw [primeCount_eq_card] at hcount
  have hnat : r < (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
    exact_mod_cast hcount
  exact ⟨n, hnA, hwpos, hnat⟩

#print axioms sieveWeight_expand
#print axioms weighted_moment_expand
#print axioms commonModulus_dvd_product
#print axioms commonModulus_le_level_sq
#print axioms sum_primeMoments_eq
#print axioms more_than_r_primes_of_moment

end Maynard.MultiSieve
