import Submission.PairSieve

/-!
# Fixed-power inverse-totient multiplicity

An unconditional partial result for Erdős Problem 821.  The exponent here is
fixed and positive; no assertion is made about the original all-ε endpoint.
-/

namespace Erdos821

/-- Infinitely many totient fibers have cardinality greater than the
`1/1710001`-th power of their target. -/
theorem infinitely_many_g_gt_explicit_fixed_power :
    {n : ℕ | (n : ℝ) ^ (1 / (1710001 : ℝ)) < (g n : ℝ)}.Infinite :=
  PairSieve.infinitely_many_g_gt_explicit_power

/-- There is a fixed `c > 0` such that `g(n) > n^c` for infinitely many `n`. -/
theorem exists_fixed_power_infinitely_often :
    ∃ c : ℝ, 0 < c ∧ {n : ℕ | (n : ℝ) ^ c < (g n : ℝ)}.Infinite :=
  PairSieve.exists_fixed_power_unconditional

/-- The original superlevel assertion holds for every `ε` at least
`1 - 1/1710001`. This does not address the remaining smaller values. -/
theorem original_superlevel_infinite_of_large_epsilon (ε : ℝ)
    (hε : 1 - 1 / (1710001 : ℝ) ≤ ε) :
    {n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hn, hN⟩ := infinitely_many_g_gt_explicit_fixed_power.exists_gt (max N 1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 / (1710001 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  exact ⟨n, hpow.trans_lt hn, by omega⟩

#print axioms Erdos821.infinitely_many_g_gt_explicit_fixed_power
#print axioms Erdos821.exists_fixed_power_infinitely_often
#print axioms Erdos821.original_superlevel_infinite_of_large_epsilon

end Erdos821
