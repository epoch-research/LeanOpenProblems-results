import Submission.RootCorrectionAlgebra
import Submission.EulerCorrection

/-!
# Analytic estimates for the root correction

Bounded root counts at each prime give local geometric convergence. At primes
where the first coefficients agree, the absolute local tail is bounded by
`2 * (max 1 d * 2^[K:ℚ]) / p^2`. The local Euler factor is the positive product
`R_p(1/p) P_p(1/p)`. These estimates imply absolute global summability and a
strictly positive weighted sum, allowing finitely many exceptional primes.
-/

namespace Erdos975

noncomputable section

namespace RootCorrection

/-- Bounded coefficients give absolute convergence at the reciprocal of a prime. -/
theorem summable_abs_div_pow_of_bounded (u : ℕ → ℝ) {p : ℕ} (hp : p.Prime)
    {C : ℝ} (hbound : ∀ k, |u k| ≤ C) :
    Summable (fun k : ℕ ↦ |u k| / (p : ℝ) ^ k) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hgeo := (summable_geometric_of_lt_one (by positivity : 0 ≤ 1 / (p : ℝ))
    ((div_lt_iff₀ hp0).mpr (by simpa using hp1))).mul_left C
  apply hgeo.of_nonneg_of_le (fun k ↦ by positivity)
  intro k
  simpa only [one_div_pow, mul_one_div] using
    div_le_div_of_nonneg_right (hbound k) (pow_nonneg hp0.le k)

/-- An absolutely convergent real power series may be multiplied by a polynomial
and evaluated by its ordinary coefficient sum. -/
theorem tsum_coeff_mul_polynomial (F : PowerSeries ℝ) (P : Polynomial ℝ) (x : ℝ)
    (hF : Summable (fun k : ℕ ↦ ‖PowerSeries.coeff k F * x ^ k‖)) :
    (∑' k : ℕ, PowerSeries.coeff k (F * P.toPowerSeries) * x ^ k) =
      (∑' k : ℕ, PowerSeries.coeff k F * x ^ k) * P.eval x := by
  have hP : Summable (fun k : ℕ ↦ ‖P.coeff k * x ^ k‖) := by
    apply summable_of_ne_finset_zero (s := P.support)
    intro k hk
    simp [Polynomial.notMem_support_iff.mp hk]
  have heval : (∑' k : ℕ, P.coeff k * x ^ k) = P.eval x := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply tsum_eq_sum
    intro k hk
    simp [Polynomial.notMem_support_iff.mp hk]
  rw [← heval, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hP]
  apply tsum_congr
  intro k
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add, Polynomial.coeff_coe]
  ring

/-- A vanishing linear term and uniformly bounded higher coefficients give a
quadratic absolute-tail bound, with an explicit constant valid for every prime. -/
theorem eulerAbsTail_le_of_prime_eq_zero (b : ArithmeticFunction ℝ)
    {p : ℕ} (hp : p.Prime) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k, |b (p ^ k)| ≤ C) (hzero : b p = 0) :
    eulerAbsTail b p ≤ 2 * C / (p : ℝ) ^ 2 := by
  have hsum := summable_abs_div_pow_of_bounded (fun k ↦ b (p ^ k)) hp hbound
  have hsum2 : Summable (fun k : ℕ ↦ |b (p ^ (k + 2))| / (p : ℝ) ^ (k + 2)) :=
    (summable_nat_add_iff 2).mpr hsum
  have htail : eulerAbsTail b p =
      ∑' k : ℕ, |b (p ^ (k + 2))| / (p : ℝ) ^ (k + 2) := by
    have hshift : Summable
        (fun k : ℕ ↦ |b (p ^ ((k + 1) + 1))| / (p : ℝ) ^ ((k + 1) + 1)) := by
      simpa only [Nat.add_assoc] using hsum2
    rw [eulerAbsTail, tsum_eq_zero_add'
      (f := fun k : ℕ ↦ |b (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)) hshift]
    simp only [zero_add, pow_one, hzero, abs_zero, zero_div, Nat.add_assoc]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hmajor := summable_geometric_two.mul_left (C / (p : ℝ) ^ 2)
  have hterm (k : ℕ) : |b (p ^ (k + 2))| / (p : ℝ) ^ (k + 2) ≤
      C / (p : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k := by
    calc
      _ ≤ C / (p : ℝ) ^ (k + 2) :=
        div_le_div_of_nonneg_right (hbound _) (by positivity)
      _ = C / (p : ℝ) ^ 2 * (1 / (p : ℝ)) ^ k := by
        rw [pow_add, div_mul_eq_div_div, one_div_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr k)
        (div_nonneg hC (by positivity))
  calc
    eulerAbsTail b p = _ := htail
    _ ≤ ∑' k : ℕ, C / (p : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k :=
      hsum2.tsum_le_tsum hterm hmajor
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; ring

end RootCorrection

variable (K : Type*) [Field K] [NumberField K] (f : Polynomial ℤ)

/-- The root bound times the denominator's coefficient ℓ¹ bound controls every
local correction coefficient. -/
theorem abs_rootCorrection_prime_pow_le {p : ℕ} (hp : p.Prime) {C : ℝ}
    (hroot : ∀ k : ℕ, polynomialRootArithmetic f (p ^ k) ≤ C) (k : ℕ) :
    |rootCorrection K f (p ^ k)| ≤ C * (2 : ℝ) ^ Module.finrank ℚ K := by
  have hC : 0 ≤ C := (polynomialRootArithmetic_nonneg f _).trans (hroot 0)
  rw [rootCorrection_prime_pow K f hp, rootCorrectionLocalSeries]
  apply abs_coeff_mul_idealLocalPolynomial_le K hp _ hC
  intro i _
  simpa only [coeff_polynomialRootLocalSeries,
    abs_of_nonneg (polynomialRootArithmetic_nonneg f _)] using hroot i

/-- Local absolute summability, including the constant term and including bad primes. -/
theorem rootCorrection_summable_abs_prime_pow_div {p : ℕ} (hp : p.Prime) {C : ℝ}
    (hroot : ∀ k : ℕ, polynomialRootArithmetic f (p ^ k) ≤ C) :
    Summable (fun k : ℕ ↦ |rootCorrection K f (p ^ k)| / (p : ℝ) ^ k) :=
  RootCorrection.summable_abs_div_pow_of_bounded _ hp
    (abs_rootCorrection_prime_pow_le K f hp hroot)

/-- Evaluation of the local correction factor as `R_p(1/p) P_p(1/p)`. -/
theorem rootCorrection_eulerFactor_eq {p : ℕ} (hp : p.Prime) {C : ℝ}
    (hroot : ∀ k : ℕ, polynomialRootArithmetic f (p ^ k) ≤ C) :
    eulerFactor (rootCorrection K f) p =
      (∑' k : ℕ, polynomialRootArithmetic f (p ^ k) / (p : ℝ) ^ k) *
        (idealLocalPolynomial K p).eval (1 / (p : ℝ)) := by
  have hsum : Summable (fun k : ℕ ↦
      |polynomialRootArithmetic f (p ^ k)| / (p : ℝ) ^ k) :=
    RootCorrection.summable_abs_div_pow_of_bounded _ hp
      (fun k ↦ by simpa only [abs_of_nonneg (polynomialRootArithmetic_nonneg f _)] using hroot k)
  have hnorm : Summable (fun k : ℕ ↦
      ‖PowerSeries.coeff k (polynomialRootLocalSeries f p) * (1 / (p : ℝ)) ^ k‖) := by
    simpa only [coeff_polynomialRootLocalSeries, one_div_pow, mul_one_div,
      Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using hsum
  have heval := RootCorrection.tsum_coeff_mul_polynomial (polynomialRootLocalSeries f p)
    (idealLocalPolynomial K p) (1 / (p : ℝ)) hnorm
  simpa only [eulerFactor, rootCorrection_prime_pow K f hp, rootCorrectionLocalSeries,
    coeff_polynomialRootLocalSeries, one_div_pow, mul_one_div] using heval

/-- Every local correction factor is strictly positive. The root series has
nonnegative terms and constant term one; the ideal denominator is positive at `1/p`. -/
theorem rootCorrection_eulerFactor_pos {p : ℕ} (hp : p.Prime) {C : ℝ}
    (hroot : ∀ k : ℕ, polynomialRootArithmetic f (p ^ k) ≤ C) :
    0 < eulerFactor (rootCorrection K f) p := by
  rw [rootCorrection_eulerFactor_eq K f hp hroot]
  have hsum : Summable (fun k : ℕ ↦ polynomialRootArithmetic f (p ^ k) / (p : ℝ) ^ k) := by
    simpa only [abs_of_nonneg (polynomialRootArithmetic_nonneg f _)] using
      RootCorrection.summable_abs_div_pow_of_bounded (fun k ↦ polynomialRootArithmetic f (p ^ k)) hp
        (fun k ↦ by simpa only [abs_of_nonneg (polynomialRootArithmetic_nonneg f _)] using hroot k)
  have hrootone : 1 ≤ ∑' k : ℕ, polynomialRootArithmetic f (p ^ k) / (p : ℝ) ^ k := by
    simpa only [pow_zero, polynomialRootArithmetic_one, div_one] using
      hsum.le_tsum 0 (fun k _ ↦ div_nonneg (polynomialRootArithmetic_nonneg f _) (by positivity))
  apply mul_pos (lt_of_lt_of_le zero_lt_one hrootone)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact eval_idealLocalPolynomial_pos K p (by positivity)
    ((div_lt_iff₀ hp0).mpr (by simpa using hp1))

/-- Explicit good-prime tail estimate. Only positive-power root coefficients
need the common bound `d`; the constant coefficient is handled by `max 1 d`. -/
theorem rootCorrection_eulerAbsTail_le {p : ℕ} (hp : p.Prime) (d : ℝ)
    (hroot : ∀ k : ℕ, 1 ≤ k → polynomialRootArithmetic f (p ^ k) ≤ d)
    (hgood : polynomialRootArithmetic f p = idealNormArithmetic K p) :
    eulerAbsTail (rootCorrection K f) p ≤
      2 * (max 1 d * (2 : ℝ) ^ Module.finrank ℚ K) / (p : ℝ) ^ 2 := by
  have hb : ∀ k : ℕ, polynomialRootArithmetic f (p ^ k) ≤ max 1 d := by
    intro k
    by_cases hk : k = 0
    · simpa only [hk, pow_zero, polynomialRootArithmetic_one] using le_max_left (1 : ℝ) d
    · exact (hroot k (by omega)).trans (le_max_right _ _)
  exact RootCorrection.eulerAbsTail_le_of_prime_eq_zero _ hp (by positivity)
    (abs_rootCorrection_prime_pow_le K f hp hb) (rootCorrection_prime_eq_zero K f hp hgood)

/-- Generic comparison with finitely many bad primes. The local root bounds may
vary with the prime (and need not be uniform on the exceptional set). Outside
`bad`, a common bound at positive powers and agreement only at the first prime
coefficient suffice for global absolute convergence and a positive weighted sum. -/
theorem rootCorrection_summable_and_pos_of_bounds (bad : Finset ℕ) (d : ℝ)
    (hlocal : ∀ p : ℕ, p.Prime → ∃ C : ℝ,
      ∀ k : ℕ, polynomialRootArithmetic f (p ^ k) ≤ C)
    (hbound : ∀ p : ℕ, p.Prime → p ∉ bad →
      ∀ k : ℕ, 1 ≤ k → polynomialRootArithmetic f (p ^ k) ≤ d)
    (hgood : ∀ p : ℕ, p.Prime → p ∉ bad →
      polynomialRootArithmetic f p = idealNormArithmetic K p) :
    Summable (fun n : ℕ ↦ |rootCorrection K f n| / (n : ℝ)) ∧
      0 < ∑' n : ℕ, rootCorrection K f n / (n : ℝ) := by
  have hloc : ∀ p : ℕ, p.Prime → Summable (fun k : ℕ ↦
      |rootCorrection K f (p ^ (k + 1))| / (p : ℝ) ^ (k + 1)) := by
    intro p hp
    obtain ⟨C, hC⟩ := hlocal p hp
    exact (summable_nat_add_iff 1).mpr (rootCorrection_summable_abs_prime_pow_div K f hp hC)
  have htail : ∀ p : ℕ, p.Prime → p ∉ bad → eulerAbsTail (rootCorrection K f) p ≤
      (2 * (max 1 d * (2 : ℝ) ^ Module.finrank ℚ K)) / (p : ℝ) ^ 2 := by
    intro p hp hpb
    exact rootCorrection_eulerAbsTail_le K f hp d (hbound p hp hpb) (hgood p hp hpb)
  constructor
  · exact summable_abs_div_of_local_tails_le_inv_sq _ (rootCorrection_isMultiplicative K f)
      hloc bad _ htail
  · apply tsum_div_pos_of_local_factors_pos_of_le_inv_sq _ (rootCorrection_isMultiplicative K f)
      hloc bad _ htail
    intro p hp
    obtain ⟨C, hC⟩ := hlocal p hp
    exact rootCorrection_eulerFactor_pos K f hp hC

end

end Erdos975
