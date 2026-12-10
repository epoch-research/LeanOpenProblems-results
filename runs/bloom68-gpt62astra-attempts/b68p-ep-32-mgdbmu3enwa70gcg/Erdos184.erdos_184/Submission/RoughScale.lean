import Submission.LocalDefs
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Integer scales and absorption of the logarithmic cut loss. -/

namespace Weighted184.Rough

/-- A slightly loose upper envelope `k^31` avoids any roundoff assumptions. -/
theorem choose_scale (A n : ℕ) (hn : (max A (2^30))^30 ≤ n) :
    ∃ k : ℕ, 200 ≤ k ∧ A ≤ k ∧ k^30 ≤ n ∧ n ≤ k^31 := by
  let k := Nat.nthRoot 30 n
  have hlo : max A (2^30) ≤ k := (Nat.le_nthRoot_iff (by decide)).mpr hn
  have h2 := (le_max_right A (2^30)).trans hlo
  refine ⟨k, (by decide : 200 ≤ 2^30).trans h2, (le_max_left ..).trans hlo,
    Nat.pow_nthRoot_le (Or.inl (by decide)), ?_⟩
  calc
    n ≤ (k+1)^30 := (Nat.lt_pow_nthRoot_add_one (by decide) n).le
    _ ≤ (2*k)^30 := Nat.pow_le_pow_left (by omega) _
    _ = 2^30 * k^30 := mul_pow ..
    _ ≤ k*k^30 := Nat.mul_le_mul_right _ h2
    _ = k^31 := (pow_succ' ..).symm

/-- The linear factor in the number of trims does not cost an exponent.
The cut logarithm costs half of the `1/30` saving. -/
theorem scale_bound {k n A : ℕ} (hn : 0 < n) (hlo : k^30 ≤ n) :
    (((Nat.log 2 n + 1 + 3*A)*(k^29*n) : ℕ) : ℝ) ≤
      (121+3*A : ℕ) * (n : ℝ)^(2-1/(60 : ℝ)) := by
  let x := (n : ℝ)
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ n from hn)
  have hx0 : 0 < x := by linarith
  have hscale : (k : ℝ)^29 ≤ x^((29:ℝ)/30) := calc
    _ = ((k:ℝ)^30)^((29:ℝ)/30) := by rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by dsimp [x]; exact_mod_cast hlo) (by norm_num)
  have he : 1 ≤ x^((1:ℝ)/60) := Real.one_le_rpow hx (by norm_num)
  have hlog : (Nat.log 2 n : ℝ) ≤ 120 * x^((1:ℝ)/60) := calc
    _ ≤ Real.logb 2 x := Real.natLog_le_logb n 2
    _ ≤ 2 * Real.log x := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith only [mul_nonneg (show 0 ≤ 2*Real.log 2-1 by linarith [Real.log_two_gt_d9]) (Real.log_nonneg hx)]
    _ ≤ _ := by linarith [Real.log_le_rpow_div hx0.le (by norm_num : 0 < (1:ℝ)/60)]
  have hcoef : (Nat.log 2 n : ℝ) + 1 + 3*A ≤ (121+3*(A:ℝ))*x^((1:ℝ)/60) := by
    nlinarith only [hlog,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (sub_nonneg.mpr he)]
  push_cast
  change _ ≤ _ * x^_
  calc
    _ ≤ ((121+3*(A:ℝ))*x^((1:ℝ)/60)) * (x^((29:ℝ)/30)*x) :=
      mul_le_mul hcoef (mul_le_mul_of_nonneg_right hscale hx0.le) (by positivity) (by positivity)
    _ = (121+3*(A:ℝ)) * ((x^((1:ℝ)/60)*x^((29:ℝ)/30))*x^((1:ℝ))) := by rw [Real.rpow_one]; ring
    _ = _ := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num

end Weighted184.Rough
