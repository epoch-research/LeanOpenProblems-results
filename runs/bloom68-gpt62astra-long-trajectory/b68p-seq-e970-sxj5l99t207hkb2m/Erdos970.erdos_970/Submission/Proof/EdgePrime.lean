import Submission.Proof.HighTailMertens
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Harmonic prime mass on a real interval

The sum is over the actual primes in `(x,y]`: both cuts use `Nat.primesLE` at
natural floors. Removing all higher prime powers from the bounded-error
Mangoldt estimate costs an absolute constant. Abel summation against `1/log`
then costs only a constant divided by the logarithm of the lower endpoint.
-/

namespace Erdos970.Research.Brun.Edge

open Finset MeasureTheory
open scoped ArithmeticFunction
noncomputable section

/-- Membership in the cut used below, including when an endpoint is a prime. -/
theorem mem_primesLE_sdiff_floor {p : ℕ} {x y : ℝ} :
    p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ ↔
      p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_cases hp : p.Prime
  · simp [Finset.mem_sdiff, Nat.mem_primesLE, hp, Nat.le_floor_iff' hp.ne_zero, and_comm]
  · simp [Finset.mem_sdiff, Nat.mem_primesLE, hp]

private def powerTerm (n : ℕ) : ℝ := (if n.Prime then 0 else Λ n) / (n : ℝ)

private theorem powerTerm_nonneg (n : ℕ) : 0 ≤ powerTerm n := by
  unfold powerTerm
  positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

/-- The unique residue class modulo one is all of ℕ, so the summability lemma
for the non-prime part applies without a residue restriction. -/
private theorem summable_powerTerm : Summable powerTerm := by
  apply (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).congr
  intro n
  simp [powerTerm, ArithmeticFunction.vonMangoldt.residueClass,
    Subsingleton.elim (n : ZMod 1) 0]

/-- Absolute error bound for the log-weighted prime prefix. The series is the
finite total mass of all higher prime powers with weight `Λ(n)/n`. -/
def primeLogBound : ℝ := 9 + ∑' n, powerTerm n

theorem primeLogBound_pos : 0 < primeLogBound :=
  add_pos_of_pos_of_nonneg (by norm_num) (tsum_nonneg powerTerm_nonneg)

private def primeCoeff (n : ℕ) : ℝ := if n.Prime then Real.log n / (n : ℝ) else 0

private theorem primeCoeff_add_powerTerm (n : ℕ) : primeCoeff n + powerTerm n = Λ n / (n : ℝ) := by
  by_cases hp : n.Prime
  · simp [primeCoeff, powerTerm, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · simp [primeCoeff, powerTerm, hp]

/-- Flooring a real endpoint at least one changes its logarithm by at most one. -/
private theorem log_floor_bounds {t : ℝ} (ht : 1 ≤ t) :
    Real.log t - 1 ≤ Real.log ⌊t⌋₊ ∧ Real.log ⌊t⌋₊ ≤ Real.log t := by
  have hm : (1 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff t).mpr ht
  have hm₀ := zero_lt_one.trans_le hm
  have h := Real.log_le_log (zero_lt_one.trans_le ht) ((Nat.lt_floor_add_one t).le.trans
    (show (⌊t⌋₊ : ℝ) + 1 ≤ 2 * ⌊t⌋₊ by linarith only [hm]))
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hm₀.ne'] at h
  exact ⟨by linarith only [h, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)],
    Real.log_le_log hm₀ (Nat.floor_le (zero_le_one.trans ht))⟩

/-- Mertens' bounded-error log-weight sum, for primes only and a real cutoff. -/
theorem prime_log_prefix_estimate {t : ℝ} (ht : 1 ≤ t) :
    |(∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / (p : ℝ)) - Real.log t| ≤ primeLogBound := by
  have hm := HighTail.mangoldt_interval_estimate (u := 1) le_rfl ((Nat.one_le_floor_iff t).mpr ht)
  rw [Nat.cast_one, Real.log_one, sub_zero] at hm
  let s := Ioc 1 ⌊t⌋₊
  have hp₀ : 0 ≤ ∑ n ∈ s, powerTerm n := sum_nonneg fun n _ => powerTerm_nonneg n
  have hp₁ := summable_powerTerm.sum_le_tsum s (fun n _ => powerTerm_nonneg n)
  have hsplit : (∑ n ∈ s, primeCoeff n) + (∑ n ∈ s, powerTerm n) = ∑ n ∈ s, Λ n / (n : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => primeCoeff_add_powerTerm n
  obtain ⟨hf₁, hf₂⟩ := log_floor_bounds ht
  rw [Nat.primesLE_eq_filter_Ioc_one, sum_filter]
  change |(∑ n ∈ s, primeCoeff n) - Real.log t| ≤ 9 + ∑' n, powerTerm n
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp hm
  have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  exact abs_le.mpr ⟨by linarith only [hsplit, hp₁, hf₁, hm₁, h₄],
    by linarith only [hsplit, hp₀, hp₁, hf₂, hm₂, h₄]⟩

/-- Natural cut notation for the same prime band. -/
theorem primesLE_sdiff_eq_filter_Ioc (m n : ℕ) :
    Nat.primesLE n \ Nat.primesLE m = (Ioc m n).filter Nat.Prime := by
  ext p
  by_cases hp : p.Prime
  · simp [Finset.mem_sdiff, Nat.mem_primesLE, hp, and_comm]
  · simp [Finset.mem_sdiff, Nat.mem_primesLE, hp]

/-! ## Partial summation -/

private def logMass (t : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊t⌋₊, primeCoeff n

private theorem logMass_estimate {t : ℝ} (ht : 1 ≤ t) :
    |logMass t - Real.log t| ≤ primeLogBound := by
  simpa only [logMass, primeCoeff, Nat.primesLE_eq_filter_Icc_zero, sum_filter] using
    prime_log_prefix_estimate ht

/-- The negative derivative of `1 / log t`. -/
private def invLogKernel (t : ℝ) : ℝ := t⁻¹ / Real.log t ^ 2

private theorem invLogKernel_continuousOn {x y : ℝ} (hx : 1 < x) :
    ContinuousOn invLogKernel (Set.Icc x y) := by
  intro t ht
  have ht₁ := hx.trans_le ht.1
  have ht₀ := zero_lt_one.trans ht₁
  have hl := Real.log_pos ht₁
  unfold invLogKernel
  fun_prop (disch := positivity)

/-- Abel summation with the exact half-open endpoint convention. -/
private theorem reciprocal_abel {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) =
      (Real.log y)⁻¹ * logMass y - (Real.log x)⁻¹ * logMass x +
        ∫ t in x..y, invLogKernel t * logMass t := by
  calc
    _ = ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, (Real.log p)⁻¹ * primeCoeff p := by
      rw [primesLE_sdiff_eq_filter_Ioc, sum_filter]
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : p.Prime
      · have hl := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt : 1 < (p : ℝ))
        simp [primeCoeff, hp, div_eq_mul_inv, hl.ne']
      · simp [primeCoeff, hp]
    _ = _ := by
      rw [sum_mul_eq_sub_sub_integral_mul (f := fun t : ℝ => (Real.log t)⁻¹) primeCoeff
        (zero_lt_one.trans hx).le hxy (fun t ht => Real.differentiableOn_inv_log.differentiableAt
          (Ioi_mem_nhds (hx.trans_le ht.1))) ?_, ← intervalIntegral.integral_of_le hxy]
      · simp only [Real.deriv_inv_log_apply, neg_div, neg_mul, intervalIntegral.integral_neg,
          sub_neg_eq_add, logMass, invLogKernel]
      · rw [Real.deriv_inv_log]
        have hi : IntegrableOn (fun t => -invLogKernel t) (Set.Icc x y) volume :=
          (invLogKernel_continuousOn hx).neg.integrableOn_Icc
        simpa only [neg_div, invLogKernel] using hi

/-- Replacing `logMass` by `log` in the integral costs `B` times the exact
integral of the positive kernel. -/
private theorem reciprocal_integral_error {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    |(∫ t in x..y, invLogKernel t * logMass t) - Real.log (Real.log y / Real.log x)| ≤
      ((Real.log x)⁻¹ - (Real.log y)⁻¹) * primeLogBound := by
  have hy := hx.trans_le hxy
  have hmain : (∫ t in x..y, t⁻¹ / Real.log t) = Real.log (Real.log y / Real.log x) := by
    rw [integral_inv_div_log hx hy, Real.log_div (Real.log_pos hy).ne' (Real.log_pos hx).ne']
  have hc := invLogKernel_continuousOn (y := y) hx
  have hi : IntervalIntegrable (fun t => invLogKernel t * logMass t) volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (integrableOn_mul_sum_Icc primeCoeff (zero_lt_one.trans hx).le hc.integrableOn_Icc)
  have hj : IntervalIntegrable (fun t : ℝ => t⁻¹ / Real.log t) volume x y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hxy
    intro t ht
    have ht₁ := hx.trans_le ht.1
    have ht₀ := zero_lt_one.trans ht₁
    have hl := Real.log_pos ht₁
    fun_prop (disch := positivity)
  rw [← hmain, ← intervalIntegral.integral_sub hi hj]
  calc
    _ ≤ ∫ t in x..y, |invLogKernel t * logMass t - t⁻¹ / Real.log t| :=
      intervalIntegral.abs_integral_le_integral_abs hxy
    _ ≤ ∫ t in x..y, invLogKernel t * primeLogBound := by
      refine intervalIntegral.integral_mono_on hxy (hi.sub hj).abs
        ((hc.intervalIntegrable_of_Icc hxy).mul_const _) fun t ht => ?_
      have ht₁ := hx.trans_le ht.1
      have ht₀ := zero_lt_one.trans ht₁
      have hl := Real.log_pos ht₁
      have hk : 0 ≤ invLogKernel t := div_nonneg (inv_nonneg.mpr ht₀.le) (sq_nonneg _)
      have hmodel : t⁻¹ / Real.log t = invLogKernel t * Real.log t := by
        unfold invLogKernel
        field_simp
      rw [hmodel, ← mul_sub, abs_mul, abs_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left (logMass_estimate ht₁.le) hk
    _ = _ := by
      rw [intervalIntegral.integral_mul_const]
      exact congrArg (· * primeLogBound) (integral_inv_div_log_sq hx hy)

private theorem boundary_error {t : ℝ} (ht : 1 < t) :
    |(Real.log t)⁻¹ * logMass t - 1| ≤ (Real.log t)⁻¹ * primeLogBound := by
  have hl := Real.log_pos ht
  rw [show (Real.log t)⁻¹ * logMass t - 1 = (Real.log t)⁻¹ * (logMass t - Real.log t) by
    rw [mul_sub, inv_mul_cancel₀ hl.ne'], abs_mul, abs_of_nonneg (inv_nonneg.mpr hl.le)]
  exact mul_le_mul_of_nonneg_left (logMass_estimate ht.le) (inv_nonneg.mpr hl.le)

/-- One absolute constant for all the reciprocal-prime estimates below. -/
def primeReciprocalConst : ℝ := 2 * primeLogBound

theorem primeReciprocalConst_pos : 0 < primeReciprocalConst :=
  mul_pos zero_lt_two primeLogBound_pos

/-- Uniform harmonic mass of the primes strictly above `x` and at most `y`.
Only the finite prime cuts are floored; the main term uses the real endpoints. -/
theorem prime_reciprocal_interval_bound {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    |(∑ p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log y / Real.log x)| ≤
      primeReciprocalConst / Real.log x := by
  have hx₁ := one_lt_two.trans_le hx
  obtain ⟨hylo, hyhi⟩ := abs_le.mp (boundary_error (hx₁.trans_le hxy))
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp (boundary_error hx₁)
  obtain ⟨hilo, hihi⟩ := abs_le.mp (reciprocal_integral_error hx₁ hxy)
  rw [reciprocal_abel hx₁ hxy, primeReciprocalConst, div_eq_mul_inv (2 * primeLogBound)]
  exact abs_le.mpr ⟨by linarith only [hylo, hxhi, hilo], by linarith only [hyhi, hxlo, hihi]⟩

/-- Existential version, with the absolute constant outside both endpoints. -/
theorem prime_reciprocal_interval_estimate :
    ∃ C > (0 : ℝ), ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - Real.log (Real.log y / Real.log x)| ≤
        C / Real.log x :=
  ⟨primeReciprocalConst, primeReciprocalConst_pos, fun _ _ hx hxy => prime_reciprocal_interval_bound hx hxy⟩

/-- Specialization to natural cutoffs, with no floors left in the prime set. -/
theorem prime_reciprocal_interval_bound_nat {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    |(∑ p ∈ Nat.primesLE n \ Nat.primesLE m, (p : ℝ)⁻¹) - Real.log (Real.log n / Real.log m)| ≤
      primeReciprocalConst / Real.log m := by
  simpa only [Nat.floor_natCast] using prime_reciprocal_interval_bound (x := (m : ℝ))
    (by exact_mod_cast hm) (Nat.cast_le.mpr hmn)

/-- In edge parameters the prime interval runs in the reverse order to `[u,v]`.
The error scales with `v+1`, the parameter at the *lower* prime cutoff. -/
theorem prime_reciprocal_rpow_interval_bound {T u v : ℝ} (hT : 1 < T) (hu : -1 < u)
    (huv : u ≤ v) (hx : 2 ≤ T ^ (1 / (v + 1))) :
    |(∑ p ∈ Nat.primesLE ⌊T ^ (1 / (u + 1))⌋₊ \ Nat.primesLE ⌊T ^ (1 / (v + 1))⌋₊, (p : ℝ)⁻¹) -
      Real.log ((v + 1) / (u + 1))| ≤ primeReciprocalConst * (v + 1) / Real.log T := by
  have hu₀ : 0 < u + 1 := by linarith only [hu]
  have hv₀ := hu₀.trans_le (add_le_add huv (le_refl 1))
  have hL := Real.log_pos hT
  have hxy := Real.rpow_le_rpow_of_exponent_le hT.le
    (one_div_le_one_div_of_le hu₀ (add_le_add huv (le_refl 1)))
  have h₁ : (1 / (u + 1) * Real.log T) / (1 / (v + 1) * Real.log T) = (v + 1) / (u + 1) := by
    field_simp
  have h₂ : primeReciprocalConst / (1 / (v + 1) * Real.log T) =
      primeReciprocalConst * (v + 1) / Real.log T := by field_simp
  simpa only [Real.log_rpow (zero_lt_one.trans hT), h₁, h₂] using prime_reciprocal_interval_bound hx hxy

end
end Erdos970.Research.Brun.Edge
