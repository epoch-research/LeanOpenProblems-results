import Submission.GPY.Progressions
import Submission.GPY.BVCauchy

/-!
# Grouping GPY progression errors by the lcm

The finite GPY expansion gives a double divisor sum.  This module groups it
exactly by the modulus `q = lcm(d,e)` and applies the Cauchy–Schwarz lemma
from `GPY.BVCauchy`.  It makes visible the remaining weighted harmonic moment
and total progression-error inputs; neither is assumed as a global axiom.
-/

open Finset
open scoped BigOperators

namespace GPY.WeightedErrors

open GPY.DivisorExpansion GPY.Progressions

/-- The complete, nonnegative multiplicity of a modulus in the GPY error
sum, including the number of reduced roots. -/
noncomputable def lcmWeight (R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
    if Nat.lcm d e = q then
      |w d * w e| * ((reducedRoots q S h).card : ℝ) else 0

theorem lcmWeight_nonneg (R h : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (q : ℕ) :
    0 ≤ lcmWeight R h S w q := by
  classical
  unfold lcmWeight
  apply Finset.sum_nonneg
  intro d hd
  apply Finset.sum_nonneg
  intro e he
  split_ifs <;> positivity

/-- Regroup the pair-indexed majorant into a single sum over moduli. -/
theorem group_lcm_errors (R h : ℕ) (S : Finset ℕ) (w E : ℕ → ℝ) :
    (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
      |w d * w e| * (((reducedRoots (Nat.lcm d e) S h).card : ℝ) * E (Nat.lcm d e))) =
      ∑ q ∈ Finset.Icc 1 (R ^ 2), lcmWeight R h S w q * E q := by
  classical
  symm
  calc
    _ = ∑ q ∈ Finset.Icc 1 (R ^ 2), ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        if Nat.lcm d e = q then
          |w d * w e| * ((reducedRoots q S h).card : ℝ) * E q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [lcmWeight, Finset.sum_mul]
    _ = ∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R, ∑ q ∈ Finset.Icc 1 (R ^ 2),
        if Nat.lcm d e = q then
          |w d * w e| * ((reducedRoots q S h).card : ℝ) * E q else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hq := lcm_in_range (X := R ^ 2) le_rfl hd he
      have hmem : Nat.lcm d e ∈ Finset.Icc 1 (R ^ 2) :=
        Finset.mem_Icc.mpr ⟨hq.1, hq.2⟩
      rw [Finset.sum_ite_eq]
      simp [hmem, mul_assoc]

/-- The prime-weighted moment error is bounded by a single modulus sum. -/
theorem prime_error_grouped (X R h : ℕ) (S : Finset ℕ) (w E : ℕ → ℝ)
    (hR : R ^ 2 ≤ X)
    (hE : ∀ q a : ℕ, 0 < q → q ≤ R ^ 2 → a < q → Nat.Coprime (a + h) q →
      |progressionError X q a h| ≤ E q) :
    |(∑ n ∈ Finset.Ioc X (2 * X),
        Detector.theta (n + h) * (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) -
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) * rootMain X (Nat.lcm d e) h S)| ≤
      ∑ q ∈ Finset.Icc 1 (R ^ 2), lcmWeight R h S w q * E q := by
  have hb := prime_moment_error_bound X R h S w E hR hE
  simpa only [group_lcm_errors] using hb

/-- Concrete form of the GPY Cauchy step.  A proof of BV would bound
`∑ E(q)`; a separate divisor estimate would bound the first factor. -/
theorem prime_error_sq_le (X R h : ℕ) (S : Finset ℕ) (w E : ℕ → ℝ) (C : ℝ)
    (hR : R ^ 2 ≤ X)
    (hE : ∀ q a : ℕ, 0 < q → q ≤ R ^ 2 → a < q → Nat.Coprime (a + h) q →
      |progressionError X q a h| ≤ E q)
    (hEnonneg : ∀ q ∈ Finset.Icc 1 (R ^ 2), 0 ≤ E q)
    (htrivial : ∀ q ∈ Finset.Icc 1 (R ^ 2), (q : ℝ) * E q ≤ C) :
    ((∑ n ∈ Finset.Ioc X (2 * X),
        Detector.theta (n + h) * (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) -
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) * rootMain X (Nat.lcm d e) h S)) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 (R ^ 2), (lcmWeight R h S w q) ^ 2 / (q : ℝ)) *
        (C * ∑ q ∈ Finset.Icc 1 (R ^ 2), E q) := by
  let Q := Finset.Icc 1 (R ^ 2)
  let D : ℝ := (∑ n ∈ Finset.Ioc X (2 * X),
        Detector.theta (n + h) * (divisorWeight (Finset.Icc 1 R) w S n) ^ 2) -
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (w d * w e) * rootMain X (Nat.lcm d e) h S)
  let T : ℝ := ∑ q ∈ Q, lcmWeight R h S w q * E q
  have hDT : |D| ≤ T := prime_error_grouped X R h S w E hR hE
  have hD : D ^ 2 ≤ T ^ 2 := by nlinarith [abs_nonneg D, sq_abs D]
  have hq : ∀ q ∈ Q, 0 < q := by
    intro q hq
    have := (Finset.mem_Icc.mp hq).1
    omega
  have hcs := GPY.BVCauchy.weighted_error_sq_le Q (lcmWeight R h S w) E C
    hq hEnonneg htrivial
  exact hD.trans hcs

/-- The Cauchy estimate instantiated with the actual GPY coefficients. -/
theorem gpy_prime_error_sq_le (X R ell h : ℕ) (S : Finset ℕ) (E : ℕ → ℝ) (C : ℝ)
    (hR : R ^ 2 ≤ X)
    (hE : ∀ q a : ℕ, 0 < q → q ≤ R ^ 2 → a < q → Nat.Coprime (a + h) q →
      |progressionError X q a h| ≤ E q)
    (hEnonneg : ∀ q ∈ Finset.Icc 1 (R ^ 2), 0 ≤ E q)
    (htrivial : ∀ q ∈ Finset.Icc 1 (R ^ 2), (q : ℝ) * E q ≤ C) :
    ((∑ n ∈ Finset.Ioc X (2 * X),
        Detector.theta (n + h) * (Detector.truncated R ell S n) ^ 2) -
      (∑ d ∈ Finset.Icc 1 R, ∑ e ∈ Finset.Icc 1 R,
        (gpyCoefficient R ell S d * gpyCoefficient R ell S e) *
          rootMain X (Nat.lcm d e) h S)) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 (R ^ 2),
        (lcmWeight R h S (gpyCoefficient R ell S) q) ^ 2 / (q : ℝ)) *
        (C * ∑ q ∈ Finset.Icc 1 (R ^ 2), E q) := by
  simpa only [truncated_eq_divisorWeight] using
    prime_error_sq_le X R h S (gpyCoefficient R ell S) E C hR hE hEnonneg htrivial

#print axioms lcmWeight_nonneg
#print axioms group_lcm_errors
#print axioms prime_error_grouped
#print axioms prime_error_sq_le
#print axioms gpy_prime_error_sq_le

end GPY.WeightedErrors
