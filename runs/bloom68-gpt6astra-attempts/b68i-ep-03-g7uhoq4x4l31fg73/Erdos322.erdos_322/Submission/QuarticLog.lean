import Submission.QuarticUnbounded
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic lower bounds for quartic representation counts

The mean bound at scale `t` gives an integer between `3^(4*t)` and
`4*(3^(4*t))^4` with count at least `t/108`. Its logarithm is at most
`52*t`, so infinitely many integers have count at least their logarithm
divided by `5616`.

This is only a logarithmic lower bound. The much stronger polynomial-growth
conclusion is not proved here.
-/

namespace Erdos322

/-- Above every size threshold, the ordered positive quartic representation
count is at least the logarithm of the represented integer divided by `5616`. -/
theorem quartic_log_bound_above (B : ℕ) :
    ∃ n : ℕ, B < n ∧
      Real.log (n : ℝ) ≤ 5616 * (quarticRepresentationCount n : ℝ) := by
  let t := B + 1
  have ht : 0 < t := by dsimp [t]; omega
  obtain ⟨n, hnl, hnu, _, hcount⟩ := quartic_count_mean_bound t ht
  have hBn : B < n := by
    calc
      B < 4 * t := by dsimp [t]; omega
      _ < 3 ^ (4 * t) := Nat.lt_pow_self (by decide)
      _ ≤ n := hnl
  have hn : (0 : ℝ) < n := by
    exact_mod_cast (Nat.zero_le B).trans_lt hBn
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast (Nat.succ_le_of_lt ht)
  have hcountR : (t : ℝ) ≤ 108 * (quarticRepresentationCount n : ℝ) := by
    exact_mod_cast hcount
  refine ⟨n, hBn, ?_⟩
  calc
    Real.log (n : ℝ) ≤ Real.log (4 * ((3 : ℝ) ^ (4 * t)) ^ 4) :=
      Real.log_le_log hn (by exact_mod_cast hnu)
    _ = Real.log 4 + 16 * (t : ℝ) * Real.log 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      push_cast
      ring
    _ ≤ 4 + 16 * (t : ℝ) * 3 :=
      add_le_add (Real.log_le_self (by norm_num))
        (mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (by positivity))
    _ = 4 + 48 * (t : ℝ) := by ring
    _ ≤ 52 * (t : ℝ) := by linarith
    _ ≤ 5616 * (quarticRepresentationCount n : ℝ) := by linarith

/-- Infinitely many integers have a logarithmically large ordered positive
quartic representation count. This does not assert polynomial growth. -/
theorem quartic_log_infinitely_many :
    {n : ℕ | Real.log (n : ℝ) ≤
      5616 * (quarticRepresentationCount n : ℝ)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, hlog⟩ := quartic_log_bound_above B
  exact ⟨n, hlog, hn⟩

end Erdos322
