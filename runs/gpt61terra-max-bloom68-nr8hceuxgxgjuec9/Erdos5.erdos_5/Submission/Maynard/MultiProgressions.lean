import Submission.Maynard.MultiCRT
import Submission.GPY.BVCauchy

/-!
# Multidimensional moment reduction to progression errors

For arbitrary finitely supported multidimensional coefficients, this file
reduces the exact unweighted and prime-log moments to explicit local root
sums.  The prime error is regrouped by the common modulus and controlled by
its maximal reduced progression discrepancy.  These are finite identities
and inequalities; evaluation of the local main terms and the weighted BV
sum is a separate analytic task.
-/

open Finset
open scoped BigOperators

namespace Maynard.MultiProgressions

open Maynard.MultiSieve Maynard.MultiCRT GPY.Progressions GPY.DivisorExpansion
open GPY.MaximalError

/-- Simultaneous roots for which the selected prime coordinate is reduced. -/
noncomputable def reducedSystemRoots {k : ℕ} (h d e : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (systemRoots h d e).filter (fun a => Nat.Coprime (a + h i) (commonModulus d e))

theorem reducedSystemRoots_card_le_one {k : ℕ}
    (h d e : Fin k → ℕ) (i : Fin k) : (reducedSystemRoots h d e i).card ≤ 1 :=
  (Finset.card_filter_le _ _).trans (systemRoots_card_le_one h d e)

/-- For moduli at most `X`, nonreduced roots give zero prime-log contribution. -/
theorem dyadic_prime_system_split {k : ℕ} (X : ℕ) (h d e : Fin k → ℕ)
    (i : Fin k) (hq : 0 < commonModulus d e) (hqX : commonModulus d e ≤ X) :
    (∑ n ∈ Finset.Ioc X (2 * X),
      if DividesShifts h (coordLcm d e) n then GPY.Detector.theta (n + h i) else 0) =
      ∑ a ∈ reducedSystemRoots h d e i,
        primeProgression X (commonModulus d e) a (h i) := by
  classical
  rw [split_system_by_residues h d e hq]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro a ha hnot
  have hbad : ¬ Nat.Coprime (a + h i) (commonModulus d e) := by
    intro hcop
    exact hnot (Finset.mem_filter.mpr ⟨ha, hcop⟩)
  unfold primeProgression
  apply Finset.sum_eq_zero
  intro n hn
  split_ifs with hr
  · apply theta_zero_of_nonreduced hq hr hbad
    have hn' := (Finset.mem_Ioc.mp hn).1
    omega
  · rfl

/-- The local main term in the unweighted multidimensional moment. -/
noncomputable def massLocal {k : ℕ} (X : ℕ) (h d e : Fin k → ℕ) : ℝ :=
  ((systemRoots h d e).card : ℝ) * ((X : ℝ) / commonModulus d e)

/-- The local main term for one prime-log coordinate. -/
noncomputable def primeLocal {k : ℕ} (X : ℕ) (h d e : Fin k → ℕ) (i : Fin k) : ℝ :=
  ((reducedSystemRoots h d e i).card : ℝ) *
    ((X : ℝ) / ((commonModulus d e).totient : ℝ))

/-- The exact local progression remainder for one prime coordinate. -/
noncomputable def primeLocalError {k : ℕ} (X : ℕ) (h d e : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∑ a ∈ reducedSystemRoots h d e i,
    progressionError X (commonModulus d e) a (h i)

theorem system_prime_sum_main_add_error {k : ℕ} (X : ℕ) (h d e : Fin k → ℕ)
    (i : Fin k) (hq : 0 < commonModulus d e) (hqX : commonModulus d e ≤ X) :
    (∑ n ∈ Finset.Ioc X (2 * X),
      if DividesShifts h (coordLcm d e) n then GPY.Detector.theta (n + h i) else 0) =
      primeLocal X h d e i + primeLocalError X h d e i := by
  rw [dyadic_prime_system_split X h d e i hq hqX]
  classical
  simp only [primeLocal, primeLocalError, progressionError, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- Because there is at most one simultaneous root, a single maximal
reduced-progression error suffices per vector pair. -/
theorem system_prime_error_le_maximal {k : ℕ} (X H : ℕ) (h d e : Fin k → ℕ)
    (i : Fin k) (hh : h i ≤ H) :
    |primeLocalError X h d e i| ≤ maximalError X H (commonModulus d e) := by
  classical
  have hE := maximalError_nonneg X H (commonModulus d e)
  have hcard : ((reducedSystemRoots h d e i).card : ℝ) ≤ 1 := by
    exact_mod_cast reducedSystemRoots_card_le_one h d e i
  unfold primeLocalError
  calc
    _ ≤ ∑ a ∈ reducedSystemRoots h d e i,
        |progressionError X (commonModulus d e) a (h i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ reducedSystemRoots h d e i,
        maximalError X H (commonModulus d e) := by
      apply Finset.sum_le_sum
      intro a ha
      have hred := Finset.mem_filter.mp ha
      have hrange := (Finset.mem_filter.mp hred.1).1
      exact progressionError_le_maximal X H (commonModulus d e) (h i) a hh
        (Finset.mem_range.mp hrange) hred.2
    _ = ((reducedSystemRoots h d e i).card : ℝ) *
        maximalError X H (commonModulus d e) := by simp
    _ ≤ 1 * maximalError X H (commonModulus d e) :=
      mul_le_mul_of_nonneg_right hcard hE
    _ = _ := one_mul _

/-- Local unweighted main term summed against the coefficient pairs. -/
noncomputable def massMain {k : ℕ} (X : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e * massLocal X h d e

/-- Local prime-log main term summed against the coefficient pairs. -/
noncomputable def primeMain {k : ℕ} (X : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e * primeLocal X h d e i

/-- The actual prime-log-weighted multidimensional sieve moment. -/
noncomputable def thetaMoment {k : ℕ} (X : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k) : ℝ :=
  ∑ n ∈ Finset.Ioc X (2 * X),
    GPY.Detector.theta (n + h i) * sieveWeight D coeff h n

/-- Unweighted mass is its explicit local main term up to an elementary
error bounded by twice the square of the coefficient `ℓ¹` norm. -/
theorem mass_error_le {k : ℕ} (X : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i) :
    |mass (Finset.Ioc X (2 * X)) D coeff h - massMain X D coeff h| ≤
      2 * (∑ d ∈ D, |coeff d|) ^ 2 := by
  classical
  have heq : mass (Finset.Ioc X (2 * X)) D coeff h =
      ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e *
        ∑ n ∈ Finset.Ioc X (2 * X),
          if DividesShifts h (coordLcm d e) n then (1 : ℝ) else 0 := by
    simpa only [mass, one_mul] using
      (weighted_moment_expand (Finset.Ioc X (2 * X)) D coeff h (fun _ => 1))
  rw [heq]
  unfold massMain
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ d ∈ D, |∑ e ∈ D, coeff d * coeff e *
          ((∑ n ∈ Finset.Ioc X (2 * X),
            if DividesShifts h (coordLcm d e) n then (1 : ℝ) else 0) -
              massLocal X h d e)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |coeff d * coeff e *
          ((∑ n ∈ Finset.Ioc X (2 * X),
            if DividesShifts h (coordLcm d e) n then (1 : ℝ) else 0) -
              massLocal X h d e)| := by
      exact Finset.sum_le_sum (fun d hd => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, 2 * (|coeff d| * |coeff e|) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      have hb := dyadic_system_error X h d e (commonModulus_pos d e (hpos d hd) (hpos e he))
      change |(∑ n ∈ Finset.Ioc X (2 * X),
        if DividesShifts h (coordLcm d e) n then (1 : ℝ) else 0) - massLocal X h d e| ≤ 2 at hb
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (|coeff d| * |coeff e|) * 2 :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by ring
    _ = _ := by
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]

/-- The prime-log moment equals its local main term plus the weighted sum
of explicit reduced-progression errors. -/
theorem thetaMoment_main_add_error {k R X : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hR : ∀ d ∈ D, (∏ j, d j) ≤ R) (hRX : R ^ 2 ≤ X) :
    thetaMoment X D coeff h i = primeMain X D coeff h i +
      ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e * primeLocalError X h d e i := by
  unfold thetaMoment
  rw [weighted_moment_expand]
  have hlocal : (∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e *
      ∑ n ∈ Finset.Ioc X (2 * X),
        if DividesShifts h (coordLcm d e) n then GPY.Detector.theta (n + h i) else 0) =
      ∑ d ∈ D, ∑ e ∈ D, coeff d * coeff e *
        (primeLocal X h d e i + primeLocalError X h d e i) := by
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    have hq := commonModulus_pos d e (hpos d hd) (hpos e he)
    have hqX := (commonModulus_le_level_sq d e (hpos d hd) (hpos e he)
      (hR d hd) (hR e he)).trans hRX
    rw [system_prime_sum_main_add_error X h d e i hq hqX]
  rw [hlocal]
  simp only [primeMain, mul_add, Finset.sum_add_distrib]

/-- Pointwise majorant for the prime-log moment remainder. -/
theorem thetaMoment_error_le_pairs {k R X H : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hR : ∀ d ∈ D, (∏ j, d j) ≤ R) (hRX : R ^ 2 ≤ X) (hi : h i ≤ H) :
    |thetaMoment X D coeff h i - primeMain X D coeff h i| ≤
      ∑ d ∈ D, ∑ e ∈ D,
        |coeff d * coeff e| * maximalError X H (commonModulus d e) := by
  rw [thetaMoment_main_add_error D coeff h i hpos hR hRX, add_sub_cancel_left]
  calc
    _ ≤ ∑ d ∈ D, |∑ e ∈ D, coeff d * coeff e * primeLocalError X h d e i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, |coeff d * coeff e * primeLocalError X h d e i| := by
      exact Finset.sum_le_sum (fun d hd => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (system_prime_error_le_maximal X H h d e i hi)
        (abs_nonneg _)

/-- The complete absolute coefficient multiplicity of a common modulus. -/
noncomputable def modulusWeight {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (q : ℕ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, if commonModulus d e = q then |coeff d * coeff e| else 0

theorem modulusWeight_nonneg {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (q : ℕ) : 0 ≤ modulusWeight D coeff q := by
  classical
  unfold modulusWeight
  apply Finset.sum_nonneg
  intro d hd
  apply Finset.sum_nonneg
  intro e he
  split_ifs <;> positivity

/-- Regrouping the multidimensional vector-pair error by its common lcm. -/
theorem group_modulus_errors {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (E : ℕ → ℝ)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hR : ∀ d ∈ D, (∏ j, d j) ≤ R) :
    (∑ d ∈ D, ∑ e ∈ D, |coeff d * coeff e| * E (commonModulus d e)) =
      ∑ q ∈ Finset.Icc 1 (R ^ 2), modulusWeight D coeff q * E q := by
  classical
  symm
  calc
    _ = ∑ q ∈ Finset.Icc 1 (R ^ 2), ∑ d ∈ D, ∑ e ∈ D,
        if commonModulus d e = q then |coeff d * coeff e| * E q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      simp [modulusWeight, Finset.sum_mul]
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ q ∈ Finset.Icc 1 (R ^ 2),
        if commonModulus d e = q then |coeff d * coeff e| * E q else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      have hq : commonModulus d e ∈ Finset.Icc 1 (R ^ 2) :=
        Finset.mem_Icc.mpr ⟨commonModulus_pos d e (hpos d hd) (hpos e he),
          commonModulus_le_level_sq d e (hpos d hd) (hpos e he) (hR d hd) (hR e he)⟩
      rw [Finset.sum_ite_eq]
      simp [hq]

/-- The prime moment error is bounded by a grouped maximal-error sum, with
no coprimality restrictions on the divisor vectors. -/
theorem thetaMoment_error_grouped {k R X H : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hR : ∀ d ∈ D, (∏ j, d j) ≤ R) (hRX : R ^ 2 ≤ X) (hi : h i ≤ H) :
    |thetaMoment X D coeff h i - primeMain X D coeff h i| ≤
      ∑ q ∈ Finset.Icc 1 (R ^ 2), modulusWeight D coeff q * maximalError X H q := by
  simpa only [group_modulus_errors D coeff (maximalError X H) hpos hR] using
    thetaMoment_error_le_pairs D coeff h i hpos hR hRX hi

/-- Cauchy–Schwarz separates the multidimensional multiplicity factor from
ordinary maximal progression errors. -/
theorem thetaMoment_error_sq_le {k R X H : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hR : ∀ d ∈ D, (∏ j, d j) ≤ R) (hRX : R ^ 2 ≤ X)
    (hX : 1 ≤ X) (hH : H ≤ X) (hi : h i ≤ H) :
    (thetaMoment X D coeff h i - primeMain X D coeff h i) ^ 2 ≤
      (∑ q ∈ Finset.Icc 1 (R ^ 2), (modulusWeight D coeff q) ^ 2 / (q : ℝ)) *
        (trivialConstant X * ∑ q ∈ Finset.Icc 1 (R ^ 2), maximalError X H q) := by
  let Q := Finset.Icc 1 (R ^ 2)
  let Δ := thetaMoment X D coeff h i - primeMain X D coeff h i
  let T := ∑ q ∈ Q, modulusWeight D coeff q * maximalError X H q
  have hΔT : |Δ| ≤ T := thetaMoment_error_grouped D coeff h i hpos hR hRX hi
  have hΔ : Δ ^ 2 ≤ T ^ 2 := by nlinarith [abs_nonneg Δ, sq_abs Δ]
  have hqpos : ∀ q ∈ Q, 0 < q := by
    intro q hq
    have := (Finset.mem_Icc.mp hq).1
    omega
  have hnonneg : ∀ q ∈ Q, 0 ≤ maximalError X H q := by
    intro q hq
    exact maximalError_nonneg X H q
  have htriv : ∀ q ∈ Q, (q : ℝ) * maximalError X H q ≤ trivialConstant X := by
    intro q hq
    exact maximalError_trivial X H q hX hH (hqpos q hq)
      ((Finset.mem_Icc.mp hq).2.trans hRX)
  have hcs := GPY.BVCauchy.weighted_error_sq_le Q (modulusWeight D coeff)
    (maximalError X H) (trivialConstant X) hqpos hnonneg htriv
  exact hΔ.trans hcs

#print axioms dyadic_prime_system_split
#print axioms system_prime_sum_main_add_error
#print axioms system_prime_error_le_maximal
#print axioms mass_error_le
#print axioms thetaMoment_main_add_error
#print axioms thetaMoment_error_grouped
#print axioms thetaMoment_error_sq_le

end Maynard.MultiProgressions
