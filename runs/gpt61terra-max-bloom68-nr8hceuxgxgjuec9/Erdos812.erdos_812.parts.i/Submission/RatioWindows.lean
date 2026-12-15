import Submission.RatioDensity

/-!
# Proportional-window density of large Ramsey ratios

This is a partial result, not a proof of Erdős 812.  For every `n ≥ 192`,
more than `n/21` indices in `[n,12n)` satisfy `R(k+1)/R(k) > 5/4`.
The proof combines the verified upper ratio `130` with the exponential
lower and upper estimates.  It does not rule out isolated flat steps.
-/

open Combinatorics
open RatioDensityRamsey

namespace Erdos812RatioWindows

local notation "R" => hypergraphRamsey 2

/-- On every sufficiently large proportional window `[n,12n)`, the number
of steps with ratio greater than `5/4` is more than `n/21`. -/
theorem five_fourths_window (n : ℕ) (hn : 192 ≤ n) :
    n < 21 * (goodIndices R n (11 * n)).card := by
  let s := (goodIndices R n (11 * n)).card
  have htel : R (n + 11 * n) ^ 3 ≤ R n ^ 3 * 2 ^ (11 * n + 21 * s) := by
    exact cube_telescope R n
      (fun k hk => Erdos812UpperRatio.upper_ratio_explicit k (by omega)) (11 * n)
  have hbase : R n ^ 3 ≤ (2 : ℕ) ^ (6 * n) := by
    calc
      R n ^ 3 ≤ ((4 : ℕ) ^ n) ^ 3 :=
        Nat.pow_le_pow_left (hypergraphRamsey_two_le_four_pow n) 3
      _ = (2 : ℕ) ^ (6 * n) := by
        have hfour : (4 : ℕ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
        rw [hfour, ← pow_mul]
        congr 1
        omega
  have hupper : R (12 * n) ^ 3 ≤ (2 : ℕ) ^ (17 * n + 21 * s) := by
    have heq : n + 11 * n = 12 * n := by omega
    rw [heq] at htel
    calc
      R (12 * n) ^ 3 ≤ R n ^ 3 * 2 ^ (11 * n + 21 * s) := htel
      _ ≤ 2 ^ (6 * n) * 2 ^ (11 * n + 21 * s) := Nat.mul_le_mul_right _ hbase
      _ = 2 ^ (17 * n + 21 * s) := by
        rw [← pow_add]
        congr 1
        omega
  have hlower : (2 : ℕ) ^ (18 * n) < R (12 * n) ^ 3 := by
    have hl := ExponentialRamsey.two_pow_half_lt_ramsey (12 * n) (by omega)
    have hc := Nat.pow_lt_pow_left hl (by decide : 3 ≠ 0)
    have heq : (12 * n) / 2 = 6 * n := by omega
    rw [heq] at hc
    calc
      (2 : ℕ) ^ (18 * n) = ((2 : ℕ) ^ (6 * n)) ^ 3 := by
        rw [← pow_mul]
        congr 1
        omega
      _ < R (12 * n) ^ 3 := hc
  have hexp : 18 * n < 17 * n + 21 * s :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlower.trans_le hupper)
  dsimp [s] at hexp
  omega

/-- Equivalently, more than one `5/4`-step per 231 window indices. -/
theorem five_fourths_window_density (n : ℕ) (hn : 192 ≤ n) :
    11 * n < 231 * (goodIndices R n (11 * n)).card := by
  have h := five_fourths_window n hn
  omega

end Erdos812RatioWindows

#print axioms Erdos812RatioWindows.five_fourths_window
#print axioms Erdos812RatioWindows.five_fourths_window_density
