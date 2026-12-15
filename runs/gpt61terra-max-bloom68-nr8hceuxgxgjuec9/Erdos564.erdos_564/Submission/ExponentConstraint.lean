import Submission.CanonicalUpper

/-!
# A necessary restriction on the conjectured exponent

The classical upper bound rules out constants `c ≥ 4` in Erdős problem 564.
This does not settle the conjecture, which asks whether some positive `c` works.
-/

namespace Erdos564.ExponentConstraint

open Filter Erdos564.CanonicalUpperNew

/-- The shifted Erdős–Rado upper bound, cast to the real numbers. -/
theorem upper_real_succ (n : ℕ) :
    (Combinatorics.hypergraphRamsey 3 (n + 1) : ℝ) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ (4 * (n : ℝ))) := by
  have hn := hypergraphRamsey_three_succ_le_double_exp n
  calc
    (Combinatorics.hypergraphRamsey 3 (n + 1) : ℝ)
        ≤ ((2 ^ (2 ^ (4 * n)) : ℕ) : ℝ) := by exact_mod_cast hn
    _ = (2 : ℝ) ^ ((2 ^ (4 * n) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    _ = (2 : ℝ) ^ ((2 : ℝ) ^ (4 * (n : ℝ))) := by
      congr 1
      rw [show (4 : ℝ) * (n : ℝ) = ((4 * n : ℕ) : ℝ) by push_cast; rfl]
      rw [Real.rpow_natCast]
      norm_cast

/-- No constant at least four can satisfy the desired inequality at a positive
integer. -/
theorem not_lower_bound_of_four_le (c : ℝ) (hc : 4 ≤ c) (n : ℕ) (hn : 1 ≤ n) :
    (Combinatorics.hypergraphRamsey 3 n : ℝ) <
      (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hUpper := upper_real_succ m
  apply lt_of_le_of_lt hUpper
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := by linarith
  push_cast
  nlinarith

/-- Every constant satisfying the eventual inequality must be less than four.
This does not rule out smaller positive constants. -/
theorem candidate_lt_four (c : ℝ)
    (h : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((2 : ℝ) ^ (c * (n : ℝ))) ≤ Combinatorics.hypergraphRamsey 3 n) :
    c < 4 := by
  by_contra hc
  have hc' : 4 ≤ c := le_of_not_gt hc
  obtain ⟨n, hn, hh⟩ := (Filter.eventually_ge_atTop 1 |>.and h).exists
  exact (not_le_of_gt (not_lower_bound_of_four_le c hc' n hn)) hh

#print axioms upper_real_succ
#print axioms not_lower_bound_of_four_le
#print axioms candidate_lt_four

end Erdos564.ExponentConstraint
