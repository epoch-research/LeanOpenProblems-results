import Mathlib

/-! A fully explicit dyadic upper bound for harmonic numbers. -/
namespace Erdos773Harmonic

/-- The bit length of a positive natural is at most the natural itself. -/
theorem bitlength_le_self (N : ℕ) (hN : 0 < N) : 1 + Nat.log 2 N ≤ N := by
  have h := Nat.log_lt_self 2 (by omega : N ≠ 0)
  omega

/-- The harmonic number is at most the bit length. -/
theorem harmonic_le_bitlength (N : ℕ) (hN : 0 < N) :
    (harmonic N : ℝ) ≤ (1 + Nat.log 2 N : ℕ) := by
  by_cases h8 : 8 ≤ N
  · let k := Nat.log 2 N
    have hk : 3 ≤ k := by
      dsimp [k]
      apply (Nat.le_log_iff_pow_le (by decide : (1 : ℕ) < 2) (by omega : N ≠ 0)).mpr
      norm_num
      omega
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
    have hNlt : N < 2 ^ (k + 1) := by
      dsimp [k]
      simpa only [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : (1 : ℕ) < 2) N
    have hNle' : (N : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast (le_of_lt hNlt)
    have hlog : Real.log (N : ℝ) ≤ (k + 1 : ℕ) * Real.log 2 := by
      calc
        Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log hNpos hNle'
        _ = (k + 1 : ℕ) * Real.log 2 := Real.log_pow 2 _
    have hlogtwo : Real.log 2 ≤ (3 / 4 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hp := mul_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity)
      (show 0 ≤ (3 / 4 : ℝ) - Real.log 2 by linarith)
    have hlogbound : Real.log (N : ℝ) ≤ k := by
      push_cast at hlog
      nlinarith
    have hh := harmonic_le_one_add_log N
    have hres : (harmonic N : ℝ) ≤ 1 + (k : ℝ) := by linarith
    dsimp [k] at hres
    simpa only [Nat.cast_add, Nat.cast_one] using hres
  · interval_cases N <;> norm_num [harmonic, Nat.log, Nat.log.go] at *

end Erdos773Harmonic
