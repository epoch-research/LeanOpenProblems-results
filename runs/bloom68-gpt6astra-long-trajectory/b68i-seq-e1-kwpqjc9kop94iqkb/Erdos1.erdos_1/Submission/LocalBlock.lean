import Submission.LocalLattice

/-!
# Arbitrarily efficient local parity blocks

The physical row has `n+1` pairs. Its two-dimensional periods have exact index
`2 * (4^n + F_(n+1) + F_n)`. Integer carries and kernel-checked finite transition
certificates prove the short-height property for every `n ≥ 6`. The elementary
bound `F_(n+1) ≤ 3^n` then supplies arbitrarily small excess cost.

This module proves only the local block theorem, not the final Erdős conjecture implication.
-/

open scoped BigOperators
open Filter

namespace Erdos1Disproof

/-- Finite-index parity blocks attain normalized cost arbitrarily close to one. -/
theorem exists_efficient_block (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ ∃ B : ParityBlock d, 2 * latticeDensity B.lattice < 1 + δ := by
  have hlim : Tendsto (fun n : ℕ => 2 * (3 / 4 : ℝ) ^ n) atTop (nhds 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num)).const_mul 2
    simpa using hh
  obtain ⟨n, hnδ, hn⟩ := ((hlim.eventually_lt_const hδ).and (eventually_ge_atTop 6)).exists
  refine ⟨(n + 1) * 2, by omega, Local.block n hn, ?_⟩
  rw [Local.block_cost]
  have hF0 : (Local.F n : ℝ) ≤ (3 : ℝ) ^ n := by exact_mod_cast Local.F_bound n
  have hF1 : (Local.F (n + 1) : ℝ) ≤ (3 : ℝ) ^ n := by
    exact_mod_cast Local.F_succ_bound n
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have herror : ((Local.F (n + 1) : ℝ) + (Local.F n : ℝ)) / (4 : ℝ) ^ n ≤
      2 * (3 / 4 : ℝ) ^ n := by
    calc
      _ ≤ (2 * (3 : ℝ) ^ n) / (4 : ℝ) ^ n :=
        div_le_div_of_nonneg_right (by linarith) h4.le
      _ = 2 * (3 / 4 : ℝ) ^ n := by rw [div_pow]; ring
  linarith

end Erdos1Disproof
