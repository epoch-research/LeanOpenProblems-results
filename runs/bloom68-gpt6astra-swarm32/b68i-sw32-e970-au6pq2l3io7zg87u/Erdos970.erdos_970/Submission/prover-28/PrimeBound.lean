import FormalConjecturesUtil
/-! A coarse explicit quadratic bound for the nth prime, from Chebyshev's
prime-counting inequality already available in Mathlib. -/
namespace Erdos970

/-- There are at least `t` primes up to `32t²`. -/
theorem primeCounting_square_bound (t : ℕ) (ht : 1 ≤ t) :
    t ≤ (32 * t ^ 2).primeCounting := by
  let N : ℕ := 32 * t ^ 2
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  have hN : (N : ℝ) = 32 * (t : ℝ) ^ 2 := by dsimp [N]; push_cast; rfl
  have hN32 : (32 : ℝ) ≤ N := by nlinarith [sq_nonneg ((t : ℝ) - 1)]
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog2lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2hi : Real.log 2 ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    exact h
  have hlogt : Real.log (t : ℝ) ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]
    norm_num
  have hlogN : Real.log (N : ℝ) = 5 * Real.log 2 + 2 * Real.log (t : ℝ) := by
    rw [hN, Real.log_mul (by norm_num) (by positivity), hlog32, Real.log_pow]
    norm_num
  have hlogNb : Real.log (N : ℝ) ≤ 2 * t + 3 := by linarith
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 2 * t + 4 := by
    have h := Real.log_le_log (show (0 : ℝ) < N + 1 by positivity)
      (show (N : ℝ) + 1 ≤ 2 * N by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    linarith
  have hnum : (t : ℝ) * Real.log (N : ℝ) ≤
      (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) := by
    have h₁ := mul_le_mul_of_nonneg_left hlogNb ht0.le
    have h₂ := mul_le_mul_of_nonneg_left hlog2lo (show (0 : ℝ) ≤ N by positivity)
    have htSq : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hreal : (t : ℝ) ≤ (N.primeCounting : ℝ) :=
    ((le_div_iff₀ hlogNpos).mpr hnum).trans (Chebyshev.pi_ge N)
  exact_mod_cast hreal

/-- A convenient all-index bound for Mathlib's zero-based nth prime. -/
theorem nth_prime_le_thirty_two_square (k : ℕ) :
    Nat.nth Nat.Prime k ≤ 32 * (k + 1) ^ 2 := by
  have hπ := primeCounting_square_bound (k + 1) (by omega)
  by_contra h
  have hle : 32 * (k + 1) ^ 2 + 1 ≤ Nat.nth Nat.Prime k := by omega
  have hc := Nat.monotone_primeCounting' hle
  rw [Nat.primeCounting'_nth_eq] at hc
  change (32 * (k + 1) ^ 2).primeCounting ≤ k at hc
  omega

end Erdos970
