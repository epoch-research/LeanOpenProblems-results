import Submission.Erdos975RootEulerFormula

/-!
# Quantitative good-prime correction bound

A uniform bound on the root coefficients implies an explicit `O(p⁻²)`
bound for the normalized correction tail from exponent two onward.  For an
irreducible polynomial this applies uniformly outside one finite set, where
the exponent-one correction vanishes.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975GoodPrimeTailBound

open Erdos975SourceAudit Erdos975CanonicalField Erdos975ConductorFinite
open Erdos975LocalCorrection

/-- Uniform bound on the absolute correction tail at exponents `k ≥ 2`.
The constant is independent of the prime provided `C` is. -/
theorem correction_higher_prime_power_tail_le
    (K : Type*) [Field K] [NumberField K] (f : ℤ[X])
    (p : ℕ) [Fact p.Prime] (C : ℝ) (hC : 0 ≤ C)
    (hroot : ∀ k : ℕ, ‖polynomialRootCoeff f (p ^ k)‖ ≤ C) :
    Summable (fun k : ℕ ↦
      ‖idealCorrection K (polynomialRootCoeff f) (p ^ (k + 2)) /
        ((p ^ (k + 2) : ℕ) : ℝ)‖) ∧
    (∑' k : ℕ, ‖idealCorrection K (polynomialRootCoeff f) (p ^ (k + 2)) /
      ((p ^ (k + 2) : ℕ) : ℝ)‖) ≤
      (2 * (((Module.finrank ℚ K + 1 : ℕ) : ℝ) * C *
        (2 : ℝ) ^ Module.finrank ℚ K)) / (p : ℝ) ^ 2 := by
  let A : ℝ := ((Module.finrank ℚ K + 1 : ℕ) : ℝ) * C *
    (2 : ℝ) ^ Module.finrank ℚ K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by positivity
  have hinv : ((p : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ hp0 (by norm_num)).2 hp2
  have ha : 0 ≤ A / (p : ℝ) ^ 2 := div_nonneg hA (by positivity)
  have hgeom : Summable (fun k : ℕ ↦ (A / (p : ℝ) ^ 2) * ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_two.mul_left _
  have hbound (k : ℕ) :
      ‖idealCorrection K (polynomialRootCoeff f) (p ^ (k + 2)) /
        ((p ^ (k + 2) : ℕ) : ℝ)‖ ≤
          (A / (p : ℝ) ^ 2) * ((1 : ℝ) / 2) ^ k := by
    have hb := correction_prime_power_uniform_bound K p f C hroot (k + 2)
    change ‖idealCorrection K (polynomialRootCoeff f) (p ^ (k + 2))‖ ≤ A at hb
    have hpow : ((p : ℝ)⁻¹) ^ k ≤ ((1 : ℝ) / 2) ^ k := by
      simpa using pow_le_pow_left₀ (inv_nonneg.mpr hp0.le) hinv k
    rw [norm_div, Real.norm_natCast, Nat.cast_pow, div_eq_mul_inv, ← inv_pow]
    calc
      ‖idealCorrection K (polynomialRootCoeff f) (p ^ (k + 2))‖ * ((p : ℝ)⁻¹) ^ (k + 2) ≤
          A * ((p : ℝ)⁻¹) ^ (k + 2) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (A / (p : ℝ) ^ 2) * ((p : ℝ)⁻¹) ^ k := by
        rw [pow_add, inv_pow]
        ring
      _ ≤ (A / (p : ℝ) ^ 2) * ((1 : ℝ) / 2) ^ k :=
        mul_le_mul_of_nonneg_left hpow ha
  have hs := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  refine ⟨hs, ?_⟩
  have hsum := Summable.tsum_le_tsum hbound hs hgeom
  rw [tsum_mul_left, tsum_geometric_two] at hsum
  calc
    (∑' k : ℕ, ‖idealCorrection K (polynomialRootCoeff f) (p ^ (k + 2)) /
      ((p ^ (k + 2) : ℕ) : ℝ)‖) ≤ (A / (p : ℝ) ^ 2) * 2 := hsum
    _ = (2 * (((Module.finrank ℚ K + 1 : ℕ) : ℝ) * C *
        (2 : ℝ) ^ Module.finrank ℚ K)) / (p : ℝ) ^ 2 := by
      dsimp [A]
      ring

/-- For every nonconstant irreducible polynomial, the canonical correction
has vanishing linear term and an `O_f(p⁻²)` higher-power tail outside one
finite set of primes. -/
theorem canonical_good_prime_correction_bound (f : ℤ[X])
    (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    [Fact (Irreducible (normalizedRat f))] :
    ∃ (S : Finset ℕ) (B : ℝ), 0 ≤ B ∧ ∀ p : ℕ, p.Prime → p ∉ S →
      idealCorrection (CanonicalField f) (polynomialRootCoeff f) p = 0 ∧
      Summable (fun k : ℕ ↦
        ‖idealCorrection (CanonicalField f) (polynomialRootCoeff f) (p ^ (k + 2)) /
          ((p ^ (k + 2) : ℕ) : ℝ)‖) ∧
      (∑' k : ℕ, ‖idealCorrection (CanonicalField f) (polynomialRootCoeff f) (p ^ (k + 2)) /
        ((p ^ (k + 2) : ℕ) : ℝ)‖) ≤ B / (p : ℝ) ^ 2 := by
  obtain ⟨S, hS⟩ := canonical_good_prime_data f hfdeg hirr
  let C : ℝ := max 1 (f.natDegree : ℝ)
  let B : ℝ := 2 * (((Module.finrank ℚ (CanonicalField f) + 1 : ℕ) : ℝ) * C *
    (2 : ℝ) ^ Module.finrank ℚ (CanonicalField f))
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨S, B, by dsimp [B]; positivity, ?_⟩
  intro p hp hpS
  letI : Fact p.Prime := ⟨hp⟩
  have hroot : ∀ k : ℕ, ‖polynomialRootCoeff f (p ^ k)‖ ≤ C := by
    intro k
    cases k with
    | zero =>
        simp only [pow_zero, polynomialRootCoeff_one, norm_one]
        exact le_max_left _ _
    | succ k =>
        have h := (hS p hp hpS (k + 1) (by omega)).2.1
        rw [Real.norm_eq_abs, abs_of_nonneg (polynomialRootCoeff_nonneg f _)]
        exact h.trans (le_max_right _ _)
  have h := correction_higher_prime_power_tail_le (CanonicalField f) f p C hC hroot
  refine ⟨?_, h.1, ?_⟩
  · simpa using (hS p hp hpS 1 (by omega)).2.2
  · exact h.2

#print axioms correction_higher_prime_power_tail_le
#print axioms canonical_good_prime_correction_bound

end Erdos975GoodPrimeTailBound
