import Submission.Core

/-! Telescoping bound for the level counts of a squared-order maximizing block. -/

namespace EG.ScoreBlocks

open Finset

private theorem reciprocal_sqrt_sum (n : ℕ) :
    ∑ i ∈ range n, (1 / Real.sqrt ((i : ℝ) + 1)) ≤ 2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h0 : (0 : ℝ) ≤ n := by positivity
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have hs := Real.sqrt_le_sqrt (by linarith : (n : ℝ) ≤ n + 1)
    have hstep : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 h1)).2
      nlinarith [Real.sq_sqrt h0, Real.sq_sqrt h1.le,
        sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ))]
    linarith

/-- If `a i` is the size of the level with threshold `i+1`, the score
inequality gives spill at most `d*s` (retaining the `s` in `s+a i`). -/
theorem sum_levels_le {d s : ℕ} (a : ℕ → ℕ)
    (h : ∀ i < d, (i+1) * (s + a i)^2 ≤ d * s^2) :
    ∑ i ∈ range d, a i ≤ d * s := by
  have hu (i : ℕ) (hi : i < d) : (s : ℝ) + (a i : ℝ) ≤
      (Real.sqrt (d : ℝ) * s) * (1 / Real.sqrt ((i : ℝ) + 1)) := by
    have hh : ((i : ℝ)+1) * ((s : ℝ) + a i)^2 ≤ (d : ℝ) * (s : ℝ)^2 := by exact_mod_cast h i hi
    have hr := Real.sqrt_le_sqrt hh
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hr
    rw [mul_one_div]
    exact (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2 (by simpa only [mul_comm] using hr)
  have hall := Finset.sum_le_sum (s := range d) (fun i hi => hu i (mem_range.mp hi))
  rw [sum_add_distrib, ← mul_sum] at hall
  have hsum := mul_le_mul_of_nonneg_left (reciprocal_sqrt_sum d)
    (show 0 ≤ Real.sqrt (d : ℝ) * s by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
  have ht := hall.trans hsum
  simp only [sum_const, card_range, nsmul_eq_mul] at ht
  have hres : ∑ i ∈ range d, (a i : ℝ) ≤ (d : ℝ) * s := by
    calc
      ∑ i ∈ range d, (a i : ℝ) ≤ (Real.sqrt (d : ℝ) * s) * (2 * Real.sqrt (d : ℝ)) - d * s := by linarith
      _ = (d : ℝ) * s := by linear_combination 2 * (s : ℝ) * hsq
  exact_mod_cast hres

end EG.ScoreBlocks
