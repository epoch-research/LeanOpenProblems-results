import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Submission.RootGcdStratification

/-!
# Exact logarithmic renewal of divisor counts

This finite identity has no asymptotic hypothesis. It does not assert convergence
of divisor sums along polynomial values.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

namespace Erdos975.LogarithmicRenewal

/-- Pairing a divisor with its complement gives the logarithmic divisor sum. -/
theorem two_sum_log_divisors (m : ℕ) :
    2 * (∑ d ∈ m.divisors, Real.log d) =
      (m.divisors.card : ℝ) * Real.log m := by
  by_cases hm : m = 0
  · simp [hm]
  have he : (∑ d ∈ m.divisors, Real.log (m / d : ℕ)) =
      ∑ d ∈ m.divisors, (Real.log m - Real.log d) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hd0 : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0,
      Real.log_div (Nat.cast_ne_zero.mpr hm) hd0]
  rw [Nat.sum_div_divisors (f := fun n : ℕ => Real.log (n : ℝ)),
    Finset.sum_sub_distrib] at he
  simp only [Finset.sum_const, nsmul_eq_mul] at he
  linarith

lemma real_zeta_mul_zeta (m : ℕ) :
    ((ζ : ArithmeticFunction ℝ) * ζ) m = (σ 0 m : ℝ) := by
  rw [coe_mul_zeta_apply]
  simp only [natCoe_apply, zeta_apply]
  rw [sigma_zero_apply]
  have h : (∑ d ∈ m.divisors, (if d = 0 then (0 : ℝ) else 1)) =
      ∑ _d ∈ m.divisors, (1 : ℝ) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [if_neg (Nat.pos_of_mem_divisors hd).ne']
  simpa using h

/-- Exact positive renewal: the von Mangoldt function is supported on prime
powers, so the right side is the sum over all prime-power extractions. -/
theorem divisor_count_log_renewal (m : ℕ) :
    (σ 0 m : ℝ) * Real.log m =
      2 * ∑ q ∈ m.divisors, ArithmeticFunction.vonMangoldt q * (σ 0 (m / q) : ℝ) := by
  have hs : (∑ d ∈ m.divisors, Real.log d) =
      ∑ q ∈ m.divisors, ArithmeticFunction.vonMangoldt q * (σ 0 (m / q) : ℝ) := by
    calc
      _ = (ArithmeticFunction.log * ζ) m := by
        rw [coe_mul_zeta_apply]
        rfl
      _ = (ArithmeticFunction.vonMangoldt * ((ζ : ArithmeticFunction ℝ) * ζ)) m := by
        rw [← vonMangoldt_mul_zeta, mul_assoc]
      _ = _ := by
        rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun i j =>
          ArithmeticFunction.vonMangoldt i * ((ζ : ArithmeticFunction ℝ) * ζ) j)]
        simp only [real_zeta_mul_zeta]
  rw [sigma_zero_apply, ← two_sum_log_divisors, hs]

/-- The same renewal summed over an arbitrary finite family of natural values. -/
theorem sum_divisor_count_log_renewal {ι : Type*} (s : Finset ι) (v : ι → ℕ) :
    (∑ i ∈ s, (σ 0 (v i) : ℝ) * Real.log (v i)) =
      2 * ∑ i ∈ s, ∑ q ∈ (v i).divisors, ArithmeticFunction.vonMangoldt q * (σ 0 (v i / q) : ℝ) := by
  simp_rw [divisor_count_log_renewal]
  rw [Finset.mul_sum]

/-- Integral polynomial giving the cofactor on a root progression. The
multiplication identity below requires that the progression label is a root. -/
noncomputable def affineQuotient (f : Polynomial ℤ) (q : ℕ) (r : ℤ) : Polynomial ℤ :=
  RootGcdStratification.reducedPolynomial
    (f.comp (Polynomial.X + Polynomial.C r)) q

/-- Exact affine extraction. No positivity assumption on the input or value is
needed, and the modulus need not be prime or coprime to the cofactor. -/
theorem mul_eval_affineQuotient (f : Polynomial ℤ) (q : ℕ) (r t : ℤ)
    (hr : (q : ℤ) ∣ f.eval r) :
    (q : ℤ) * (affineQuotient f q r).eval t = f.eval (r + (q : ℤ) * t) := by
  have hcoeff : (q : ℤ) ∣ (f.comp (Polynomial.X + Polynomial.C r)).coeff 0 := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] using hr
  simpa only [affineQuotient, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, add_comm] using
    RootGcdStratification.mul_eval_reducedPolynomial
      (f.comp (Polynomial.X + Polynomial.C r)) hcoeff t

open Polynomial in
/-- Polynomial identity underlying the affine cofactor, before evaluating. -/
theorem C_mul_affineQuotient (f : Polynomial ℤ) (q : ℕ) (r : ℤ)
    (hr : (q : ℤ) ∣ f.eval r) :
    C (q : ℤ) * affineQuotient f q r =
      (f.comp (X + C r)).comp (C (q : ℤ) * X) := by
  apply RootGcdStratification.C_mul_reducedPolynomial
  simpa only [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X,
    eval_C, zero_add] using hr

open Polynomial in
/-- Dividing on a nonzero root progression does not lower polynomial degree. -/
theorem natDegree_affineQuotient (f : Polynomial ℤ) (q : ℕ) (r : ℤ)
    (hq : q ≠ 0) (hr : (q : ℤ) ∣ f.eval r) :
    (affineQuotient f q r).natDegree = f.natDegree := by
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have he := congrArg Polynomial.natDegree (C_mul_affineQuotient f q r hr)
  simpa only [natDegree_C_mul hq', natDegree_comp,
    natDegree_X_add_C, natDegree_X, mul_one] using he

open Polynomial in
/-- The leading coefficient retains the accumulated modulus to power degree−1. -/
theorem leadingCoeff_affineQuotient (f : Polynomial ℤ) (q : ℕ) (r : ℤ)
    (hq : q ≠ 0) (hr : (q : ℤ) ∣ f.eval r) (hd : 0 < f.natDegree) :
    (affineQuotient f q r).leadingCoeff =
      f.leadingCoeff * (q : ℤ) ^ (f.natDegree - 1) := by
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hlin : (C (q : ℤ) * X).natDegree ≠ 0 := by
    simp only [natDegree_C_mul hq', natDegree_X, ne_eq, one_ne_zero, not_false_eq_true]
  have he := congrArg Polynomial.leadingCoeff (C_mul_affineQuotient f q r hr)
  rw [leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_comp hlin, leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
    leadingCoeff_X_add_C, one_pow, mul_one, leadingCoeff_mul,
    leadingCoeff_C, leadingCoeff_X, mul_one, natDegree_comp,
    natDegree_X_add_C, mul_one] at he
  apply mul_left_cancel₀ hq'
  calc
    _ = f.leadingCoeff * (q : ℤ) ^ f.natDegree := he
    _ = _ := by
      rw [show f.natDegree = (f.natDegree - 1) + 1 from (Nat.sub_add_cancel hd).symm,
        pow_succ]
      simp only [Nat.add_sub_cancel]
      ring

end Erdos975.LogarithmicRenewal
