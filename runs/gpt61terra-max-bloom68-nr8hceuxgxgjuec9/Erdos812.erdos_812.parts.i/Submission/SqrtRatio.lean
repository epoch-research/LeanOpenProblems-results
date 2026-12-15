import Submission.EvenRamsey
import Submission.Frequency

/-!
# Ratios exceeding `√2` arbitrarily far out

The normalized even subsequence `R(2m) / 2^m` tends to infinity.  A new
record for this sequence must be larger than its immediate predecessor; thus
`R(2m+2) > 2 * R(2m)` holds for arbitrarily large `m`.  For such a pair of
steps, at least one of the two successive ratios must strictly exceed `√2`.
This is a frequent, not an eventual, statement and does not prove the
uniform multiplicative-gap question.
-/

open Combinatorics Filter

namespace SqrtRatioRamsey

/-- A sequence tending to infinity has arbitrarily late strict increases. -/
theorem frequently_succ_gt_of_tendsto_atTop {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) : ∃ᶠ n : ℕ in atTop, u n < u (n + 1) := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨j, hj, hrecord⟩ := Filter.high_scores hu (N + 1)
  refine ⟨j - 1, by omega, ?_⟩
  have h := hrecord (j - 1) (by omega)
  have hj' : j - 1 + 1 = j := by omega
  simpa only [hj'] using h

/-- On arbitrarily late even pairs of indices, the diagonal Ramsey number
more than doubles. -/
theorem ramsey_even_doubling_frequently :
    ∃ᶠ m : ℕ in atTop,
      2 * hypergraphRamsey 2 (2 * m) < hypergraphRamsey 2 (2 * (m + 1)) := by
  have hn := frequently_succ_gt_of_tendsto_atTop EvenRamsey.normalized_even_tendsto_atTop
  refine hn.mono ?_
  intro m h
  change (hypergraphRamsey 2 (2 * m) : ℝ) / (2 : ℝ) ^ m <
    (hypergraphRamsey 2 (2 * (m + 1)) : ℝ) / (2 : ℝ) ^ (m + 1) at h
  have hd1 : (0 : ℝ) < 2 ^ m := by positivity
  have hd2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hcross := (div_lt_div_iff₀ hd1 hd2).mp h
  rw [pow_succ] at hcross
  have hcross' : (2 * (hypergraphRamsey 2 (2 * m) : ℝ)) * 2 ^ m <
      (hypergraphRamsey 2 (2 * (m + 1)) : ℝ) * 2 ^ m := by
    calc
      _ = (hypergraphRamsey 2 (2 * m) : ℝ) * (2 ^ m * 2) := by ring
      _ < (hypergraphRamsey 2 (2 * (m + 1)) : ℝ) * 2 ^ m := hcross
  have hreal : 2 * (hypergraphRamsey 2 (2 * m) : ℝ) <
      (hypergraphRamsey 2 (2 * (m + 1)) : ℝ) :=
    lt_of_mul_lt_mul_right hcross' hd1.le
  exact_mod_cast hreal

/-- The ratio of consecutive diagonal Ramsey numbers is strictly greater
than `√2` arbitrarily far out. -/
theorem ramsey_ratio_frequently_gt_sqrt_two :
    ∃ᶠ n : ℕ in atTop,
      Real.sqrt 2 < (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨m, hm, hgrowth⟩ :=
    Filter.frequently_atTop.mp ramsey_even_doubling_frequently (max N 1)
  have hmN : N ≤ m := le_trans (le_max_left _ _) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
  let n := 2 * m
  have hnN : N ≤ n := by dsimp [n]; omega
  have hnpos : 0 < n := by dsimp [n]; omega
  have hrpos : (0 : ℝ) < (hypergraphRamsey 2 n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hnpos (FrequencyRamsey.le_ramsey n)
  have hr1pos : (0 : ℝ) < (hypergraphRamsey 2 (n + 1) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (show 0 < n + 1 by omega)
      (FrequencyRamsey.le_ramsey (n + 1))
  have hrealgrowth : 2 * (hypergraphRamsey 2 n : ℝ) <
      (hypergraphRamsey 2 (n + 2) : ℝ) := by
    have h : (2 : ℝ) * (hypergraphRamsey 2 (2 * m) : ℝ) <
        (hypergraphRamsey 2 (2 * (m + 1)) : ℝ) := by exact_mod_cast hgrowth
    simpa only [n, Nat.mul_add, Nat.mul_one] using h
  by_cases hfirst : Real.sqrt 2 <
      (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ)
  · exact ⟨n, hnN, hfirst⟩
  · have hsecond : Real.sqrt 2 <
        (hypergraphRamsey 2 ((n + 1) + 1) : ℝ) /
          (hypergraphRamsey 2 (n + 1) : ℝ) := by
      by_contra hs
      have hfirst_le := le_of_not_gt hfirst
      have hsecond_le := le_of_not_gt hs
      have hfirst_bound : (hypergraphRamsey 2 (n + 1) : ℝ) ≤
          Real.sqrt 2 * (hypergraphRamsey 2 n : ℝ) :=
        (div_le_iff₀ hrpos).mp hfirst_le
      have hsecond_bound : (hypergraphRamsey 2 (n + 2) : ℝ) ≤
          Real.sqrt 2 * (hypergraphRamsey 2 (n + 1) : ℝ) := by
        simpa only [Nat.add_assoc] using (div_le_iff₀ hr1pos).mp hsecond_le
      have hsqrt_sq : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) := by
        simpa only [pow_two] using Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have hupper : (hypergraphRamsey 2 (n + 2) : ℝ) ≤
          2 * (hypergraphRamsey 2 n : ℝ) := by
        calc
          (hypergraphRamsey 2 (n + 2) : ℝ) ≤
              Real.sqrt 2 * (hypergraphRamsey 2 (n + 1) : ℝ) := hsecond_bound
          _ ≤ Real.sqrt 2 * (Real.sqrt 2 * (hypergraphRamsey 2 n : ℝ)) :=
            mul_le_mul_of_nonneg_left hfirst_bound (Real.sqrt_nonneg 2)
          _ = 2 * (hypergraphRamsey 2 n : ℝ) := by rw [← mul_assoc, hsqrt_sq]
      exact (not_lt_of_ge hupper) hrealgrowth
    exact ⟨n + 1, by omega, hsecond⟩

/-- In particular, the requested weak inequality occurs arbitrarily far out. -/
theorem ramsey_ratio_frequently_ge_sqrt_two :
    ∃ᶠ n : ℕ in atTop,
      Real.sqrt 2 ≤ (hypergraphRamsey 2 (n + 1) : ℝ) / (hypergraphRamsey 2 n : ℝ) :=
  ramsey_ratio_frequently_gt_sqrt_two.mono (fun _ h => h.le)

#print axioms frequently_succ_gt_of_tendsto_atTop
#print axioms ramsey_even_doubling_frequently
#print axioms ramsey_ratio_frequently_gt_sqrt_two
#print axioms ramsey_ratio_frequently_ge_sqrt_two

end SqrtRatioRamsey
