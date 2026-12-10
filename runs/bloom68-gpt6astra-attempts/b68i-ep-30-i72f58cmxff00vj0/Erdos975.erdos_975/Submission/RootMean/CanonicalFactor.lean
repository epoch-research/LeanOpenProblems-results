import Submission.RootMean.ConditionalRootMean

/-!
The formal Dirichlet-convolution factor exists algebraically for every polynomial
and every number field. Summability and positivity are deliberately not asserted:
these require choosing the correct number field and proving the local comparison.
-/

open Polynomial

namespace RootMean975

variable (K : Type*) [Field K] [NumberField K]

@[simp] lemma idealCoeff_one : idealCoeff K 1 = 1 := by
  simp [idealCoeff, NumberField.Odlyzko.idealNormCount, Ideal.absNorm_eq_one_iff]

lemma idealCoeff_isUnit : IsUnit (idealCoeff K) := by
  rw [ArithmeticFunction.isUnit_iff_isUnit_apply_one, idealCoeff_one]
  exact isUnit_one

noncomputable def idealCoeffUnit : (ArithmeticFunction ℝ)ˣ := (idealCoeff_isUnit K).unit

@[simp] lemma idealCoeffUnit_coe : (idealCoeffUnit K : ArithmeticFunction ℝ) = idealCoeff K :=
  (idealCoeff_isUnit K).unit_spec

/-- The canonical coefficients of the prospective factor `R_f / ζ_K`. -/
noncomputable def correction (f : ℤ[X]) : ArithmeticFunction ℝ :=
  rhoReal f * ((idealCoeffUnit K)⁻¹ : (ArithmeticFunction ℝ)ˣ)

lemma correction_mul_idealCoeff (f : ℤ[X]) :
    correction K f * idealCoeff K = rhoReal f := by
  rw [correction, ← idealCoeffUnit_coe K, mul_assoc, Units.inv_mul, mul_one]

@[simp] lemma correction_one (f : ℤ[X]) : correction K f 1 = 1 := by
  have h := congrArg (fun a : ArithmeticFunction ℝ => a 1) (correction_mul_idealCoeff K f)
  simpa only [ArithmeticFunction.mul_apply_one, idealCoeff_one, mul_one,
    rhoReal_apply f one_ne_zero, rho_one, Nat.cast_one] using h


/-- The cancellation required at good primes is precisely equality of the first coefficients. -/
lemma correction_prime (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    correction K f p = (rho f p : ℝ) - idealCoeff K p := by
  have h := congrArg (fun a : ArithmeticFunction ℝ => a p) (correction_mul_idealCoeff K f)
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun i j => correction K f i * idealCoeff K j)] at h
  simp [hp.divisors, hp.ne_one.symm, hp.pos, rhoReal_apply f hp.ne_zero] at h
  linarith

lemma correction_prime_eq_zero_iff (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    correction K f p = 0 ↔ (rho f p : ℝ) = idealCoeff K p := by
  rw [correction_prime K f hp, sub_eq_zero]

/-- Exact remaining analytic obligations for this canonical factor. -/
theorem rootMeanInput_of_correction (f : ℤ[X])
    (hsum : Summable (fun d : ℕ => ‖correction K f d / (d : ℝ)‖))
    (hpositive : 0 < ∑' d : ℕ, correction K f d / (d : ℝ)) : RootMeanInput f :=
  rootMeanInput_of_ideal_convolution f K (correction K f)
    (correction_mul_idealCoeff K f).symm hsum hpositive

end RootMean975
