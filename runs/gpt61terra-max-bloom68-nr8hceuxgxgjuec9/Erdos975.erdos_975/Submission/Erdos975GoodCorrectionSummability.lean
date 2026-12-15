import Submission.Erdos975LocalCorrection

/-!
# Absolute convergence of the good-prime correction

A uniform root bound and first-order agreement outside finitely many primes
imply summability of the good-prime correction tails.  For a primitive
irreducible polynomial, the previously constructed canonical number field
satisfies those hypotheses.  Exceptional primes are treated separately.
-/

open Polynomial Filter Finset Topology
open scoped NumberField nonZeroDivisors
namespace Erdos975GoodCorrectionSummability

open Erdos975SourceAudit Erdos975IdealLocalProduct Erdos975LocalCorrection
open Erdos975CanonicalField Erdos975ConductorFinite

/-- A geometric sequence with the initial term removed. -/
noncomputable def shiftedHalf (n : ℕ) : ℝ :=
  if n = 0 then 0 else ((1 : ℝ) / 2) ^ (n - 1)

lemma shiftedHalf_nonneg (n : ℕ) : 0 ≤ shiftedHalf n := by
  simp only [shiftedHalf]
  split_ifs <;> positivity

lemma shiftedHalf_summable : Summable shiftedHalf := by
  apply (summable_nat_add_iff (f := shiftedHalf) 1).mp
  simpa [shiftedHalf] using summable_geometric_two

variable (K : Type*) [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
/-- All good-prime tails are jointly summable.  The proof dominates them by
a product of a convergent reciprocal-square series over primes and a
geometric series over exponents. -/
theorem good_prime_power_tails_summable (f : ℤ[X]) (S : Finset ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ,
      ‖polynomialRootCoeff f (p ^ k)‖ ≤ C)
    (hfirst : ∀ p : ℕ, p.Prime → p ∉ S →
      idealCorrection K (polynomialRootCoeff f) p = 0) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      if (pk.1 : ℕ) ∈ S then 0 else
        ‖idealCorrection K (polynomialRootCoeff f) ((pk.1 : ℕ) ^ (pk.2 + 1)) /
          (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖) := by
  classical
  let A : ℝ := ((Module.finrank ℚ K + 1 : ℕ) : ℝ) * C *
    (2 : ℝ) ^ Module.finrank ℚ K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hprime : Summable (fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
      (i := fun p : Nat.Primes ↦ (p : ℕ)) Nat.Primes.coe_nat_injective
    exact h
  have hp_norm : Summable (fun p : Nat.Primes ↦ ‖1 / ((p : ℕ) : ℝ) ^ 2‖) :=
    summable_norm_iff.mpr hprime
  have hh_norm : Summable (fun n : ℕ ↦ ‖shiftedHalf n‖) :=
    summable_norm_iff.mpr shiftedHalf_summable
  have hprod : Summable (fun pk : Nat.Primes × ℕ ↦
      (1 / ((pk.1 : ℕ) : ℝ) ^ 2) * shiftedHalf pk.2) :=
    summable_mul_of_summable_norm hp_norm hh_norm
  have hdom : Summable (fun pk : Nat.Primes × ℕ ↦
      A * (1 / ((pk.1 : ℕ) : ℝ) ^ 2 * shiftedHalf pk.2)) := hprod.mul_left A
  apply hdom.of_nonneg_of_le
  · intro pk
    split_ifs <;> positivity
  · intro ⟨p, n⟩
    by_cases hpS : (p : ℕ) ∈ S
    · simp only [hpS, if_true]
      exact mul_nonneg hA (mul_nonneg (by positivity) (shiftedHalf_nonneg n))
    · simp only [hpS, if_false]
      letI : Fact (p : ℕ).Prime := ⟨p.property⟩
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
      have hp0 : 0 < ((p : ℕ) : ℝ) := by positivity
      cases n with
      | zero =>
          simp [hfirst p p.property hpS, shiftedHalf, hA]
      | succ m =>
          have hb := correction_prime_power_uniform_bound K (p : ℕ) f C
            (hroot p p.property hpS) (m + 2)
          change ‖idealCorrection K (polynomialRootCoeff f) ((p : ℕ) ^ (m + 2))‖ ≤ A at hb
          have hinv : (((p : ℕ) : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ :=
            (inv_le_inv₀ hp0 (by norm_num)).2 hp2
          have hpow : (((p : ℕ) : ℝ)⁻¹) ^ m ≤ ((1 : ℝ) / 2) ^ m := by
            simpa using pow_le_pow_left₀ (inv_nonneg.mpr hp0.le) hinv m
          have hfac : 0 ≤ A * (1 / ((p : ℕ) : ℝ) ^ 2) := by positivity
          simp only [shiftedHalf, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel_right]
          have hid : (m + 1) + 1 = m + 2 := by omega
          rw [hid, norm_div, Real.norm_natCast, Nat.cast_pow, div_eq_mul_inv, ← inv_pow]
          calc
            ‖idealCorrection K (polynomialRootCoeff f) ((p : ℕ) ^ (m + 2))‖ *
                (((p : ℕ) : ℝ)⁻¹) ^ (m + 2) ≤
                A * (((p : ℕ) : ℝ)⁻¹) ^ (m + 2) :=
              mul_le_mul_of_nonneg_right hb (by positivity)
            _ = (A * (1 / ((p : ℕ) : ℝ) ^ 2)) *
                (((p : ℕ) : ℝ)⁻¹) ^ m := by
              rw [pow_add, inv_pow]
              ring
            _ ≤ (A * (1 / ((p : ℕ) : ℝ) ^ 2)) * ((1 : ℝ) / 2) ^ m :=
              mul_le_mul_of_nonneg_left hpow hfac
            _ = A * (1 / ((p : ℕ) : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ m) := by ring

/-- The rational primes belonging to a finite set, represented as a finite
set of `Nat.Primes`. -/
noncomputable def primesIn (S : Finset ℕ) : Finset Nat.Primes := by
  have hfinite : {p : Nat.Primes | (p : ℕ) ∈ S}.Finite := by
    exact S.finite_toSet.preimage (f := fun p : Nat.Primes ↦ (p : ℕ))
      Nat.Primes.coe_nat_injective.injOn
  exact hfinite.toFinset

lemma mem_primesIn (S : Finset ℕ) (p : Nat.Primes) :
    p ∈ primesIn S ↔ (p : ℕ) ∈ S := by
  classical
  rw [primesIn, Set.Finite.mem_toFinset]
  rfl

/-- Any finite set of exceptional primes contributes a summable correction
as soon as the corresponding root series are summable. -/
theorem bad_prime_power_tails_summable (f : ℤ[X]) (S : Finset ℕ)
    (hbad : ∀ p : Nat.Primes, (p : ℕ) ∈ S →
      Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f ((p : ℕ) ^ k) /
        (((p : ℕ) ^ k : ℕ) : ℝ)‖)) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      if (pk.1 : ℕ) ∈ S then
        ‖idealCorrection K (polynomialRootCoeff f) ((pk.1 : ℕ) ^ (pk.2 + 1)) /
          (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖ else 0) := by
  classical
  apply (summable_prod_of_nonneg (fun pk ↦ by split_ifs <;> positivity)).mpr
  constructor
  · intro p
    by_cases hpS : (p : ℕ) ∈ S
    · letI : Fact (p : ℕ).Prime := ⟨p.property⟩
      have hs := correction_local_norm_summable K p f (hbad p hpS)
      have hs' := (summable_nat_add_iff (f := fun k : ℕ ↦
        ‖idealCorrection K (polynomialRootCoeff f) ((p : ℕ) ^ k) /
          (((p : ℕ) ^ k : ℕ) : ℝ)‖) 1).mpr hs
      simpa [hpS] using hs'
    · simp [hpS]
  · apply summable_of_ne_finset_zero (s := primesIn S)
    intro p hp
    have hpS : (p : ℕ) ∉ S := by
      intro h
      exact hp ((mem_primesIn S p).mpr h)
    simp [hpS]

/-- The positive root mean follows from good-prime uniformity and local root
summability at the finitely many remaining primes.  Positivity of the local
correction factors is derived here and is not an additional assumption. -/
theorem positive_root_mean_of_finite_bad_local_summability
    (f : ℤ[X]) (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hroot : ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ,
      ‖polynomialRootCoeff f (p ^ k)‖ ≤ C)
    (hfirst : ∀ p : ℕ, p.Prime → p ∉ S →
      idealCorrection K (polynomialRootCoeff f) p = 0)
    (hbad : ∀ p : Nat.Primes, (p : ℕ) ∈ S →
      Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f ((p : ℕ) ^ k) /
        (((p : ℕ) ^ k : ℕ) : ℝ)‖)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff f n) / (N : ℝ)) atTop (𝓝 c) := by
  have hgood := good_prime_power_tails_summable K f S C hC hroot hfirst
  have hbad' := bad_prime_power_tails_summable K f S hbad
  have hpair : Summable (fun pk : Nat.Primes × ℕ ↦
      ‖idealCorrection K (polynomialRootCoeff f) ((pk.1 : ℕ) ^ (pk.2 + 1)) /
        (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖) := by
    apply (hgood.add hbad').congr
    intro ⟨p, k⟩
    by_cases hpS : (p : ℕ) ∈ S <;> simp [hpS]
  apply positive_root_mean_of_prime_power_corrections K f hpair
  intro p
  letI : Fact (p : ℕ).Prime := ⟨p.property⟩
  apply correction_local_tsum_pos K p f
  by_cases hpS : (p : ℕ) ∈ S
  · exact hbad p hpS
  · exact root_local_norm_summable_of_bounded p f C (hroot p p.property hpS)

/-- For every nonconstant irreducible integer polynomial, one finite set of
primes contains all remaining obstacles to the positive root mean.  Only
local root-series summability at that set is left as a hypothesis. -/
theorem canonical_root_mean_of_bad_local_summability
    (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    [Fact (Irreducible (normalizedRat f))] :
    ∃ S : Finset ℕ,
      (∀ p : Nat.Primes, (p : ℕ) ∈ S →
        Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f ((p : ℕ) ^ k) /
          (((p : ℕ) ^ k : ℕ) : ℝ)‖)) →
      ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff f n) / (N : ℝ)) atTop (𝓝 c) := by
  obtain ⟨S, hS⟩ := canonical_good_prime_data f hfdeg hirr
  refine ⟨S, fun hbad ↦ ?_⟩
  let C : ℝ := max 1 (f.natDegree : ℝ)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  apply positive_root_mean_of_finite_bad_local_summability (CanonicalField f) f S C hC _ _ hbad
  · intro p hp hpS k
    cases k with
    | zero =>
        simp only [pow_zero, polynomialRootCoeff_one, norm_one]
        exact le_max_left _ _
    | succ k =>
        have h := (hS p hp hpS (k + 1) (by omega)).2.1
        rw [Real.norm_eq_abs, abs_of_nonneg (polynomialRootCoeff_nonneg f _)]
        exact h.trans (le_max_right _ _)
  · intro p hp hpS
    simpa using (hS p hp hpS 1 (by omega)).2.2

/-- The previous reduction with no explicit number-field or typeclass
assumption: the normalized polynomial is irreducible by the proved
nonmonic transformation. -/
theorem irreducible_root_mean_reduced_to_finite_local_summability
    (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0) (hirr : Irreducible f) :
    ∃ S : Finset ℕ,
      (∀ p : Nat.Primes, (p : ℕ) ∈ S →
        Summable (fun k : ℕ ↦ ‖polynomialRootCoeff f ((p : ℕ) ^ k) /
          (((p : ℕ) ^ k : ℕ) : ℝ)‖)) →
      ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
        (∑ n ∈ Finset.Ioc 0 N, polynomialRootCoeff f n) / (N : ℝ)) atTop (𝓝 c) := by
  letI : Fact (Irreducible (normalizedRat f)) :=
    ⟨normalizedRat_irreducible f hfdeg hirr⟩
  exact canonical_root_mean_of_bad_local_summability f hfdeg hirr

#print axioms irreducible_root_mean_reduced_to_finite_local_summability
#print axioms good_prime_power_tails_summable
#print axioms bad_prime_power_tails_summable
#print axioms positive_root_mean_of_finite_bad_local_summability
#print axioms canonical_root_mean_of_bad_local_summability

end Erdos975GoodCorrectionSummability
