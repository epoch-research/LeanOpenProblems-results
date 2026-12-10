import Submission.CubicArithmetic

/-!
# Uniformity needed for a logarithmic bound

A fixed logarithmic-power bound is equivalent to power bounds with constants
polynomial in the reciprocal exponent, uniformly in that exponent. This
criterion does not assert the required uniform bounds for cube representations.
-/

open AdditiveCombinatorics Asymptotics Filter

namespace Erdos829.Arithmetic

private theorem log_pow_le_factorial_inv_pow_rpow (C : ℕ) {x ε : ℝ}
    (hx : 1 ≤ x) (hε : 0 < ε) :
    (Real.log x) ^ C ≤ (C.factorial : ℝ) * (ε⁻¹) ^ C * x ^ ε := by
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hf : (0 : ℝ) < C.factorial := by exact_mod_cast Nat.factorial_pos C
  have h := Real.pow_div_factorial_le_exp (ε * Real.log x) (mul_nonneg hε.le hl) C
  have hpow : (ε * Real.log x) ^ C ≤ (C.factorial : ℝ) * x ^ ε := by
    rw [div_le_iff₀ hf] at h
    rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hx)]
    simpa [mul_comm] using h
  have hscaled := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ (ε⁻¹) ^ C by positivity)
  calc
    (Real.log x) ^ C = (ε⁻¹) ^ C * (ε * Real.log x) ^ C := by
      rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    _ ≤ (ε⁻¹) ^ C * ((C.factorial : ℝ) * x ^ ε) := hscaled
    _ = (C.factorial : ℝ) * (ε⁻¹) ^ C * x ^ ε := by ring

/-- A logarithmic bound is equivalent to power bounds with polynomially controlled
constants, uniformly in the positive real exponent. -/
theorem polylog_iff_uniform_power_bounds (C : ℕ) :
    ((fun n : ℕ => (sumRep cubeSet n : ℝ)) =O[atTop]
      (fun n : ℕ => (Real.log n) ^ C)) ↔
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n : ℕ, N ≤ n → ∀ ε : ℝ, 0 < ε →
        (sumRep cubeSet n : ℝ) ≤ K * (ε⁻¹) ^ C * (n : ℝ) ^ ε := by
  rw [bigO_iff_explicit]
  constructor
  · rintro ⟨K, hK, N, hN, h⟩
    refine ⟨K * (C.factorial : ℝ), by positivity, N, hN, ?_⟩
    intro n hn ε hε
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    calc
      (sumRep cubeSet n : ℝ) ≤ K * (Real.log n) ^ C := h n hn
      _ ≤ K * ((C.factorial : ℝ) * (ε⁻¹) ^ C * (n : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left (log_pow_le_factorial_inv_pow_rpow C hn1 hε) hK.le
      _ = K * (C.factorial : ℝ) * (ε⁻¹) ^ C * (n : ℝ) ^ ε := by ring
  · rintro ⟨K, hK, N, hN, h⟩
    refine ⟨K * Real.exp 1, by positivity, N, hN, ?_⟩
    intro n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hl : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have h' := h n hn (Real.log (n : ℝ))⁻¹ (inv_pos.mpr hl)
    rw [inv_inv, Real.rpow_inv_log (lt_trans zero_lt_one hn1) hn1.ne'] at h'
    calc
      (sumRep cubeSet n : ℝ) ≤ K * (Real.log n) ^ C * Real.exp 1 := h'
      _ = K * Real.exp 1 * (Real.log n) ^ C := by ring

end Erdos829.Arithmetic

