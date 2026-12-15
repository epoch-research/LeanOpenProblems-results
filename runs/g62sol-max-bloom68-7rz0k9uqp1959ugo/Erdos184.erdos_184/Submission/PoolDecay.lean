import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Numerical budgets for reservoir growth and hitting

The combinatorial lemmas take geometric decay bounds. These estimates let a
caller supply logarithmic budgets: `q = d / 2` for growth of the ranks, and
`q` equal to a lower bound on the density of each surviving list for hitting.
-/

namespace Erdos184.Pool

/-- A logarithmic condition implies the geometric decay condition used for
both growing ranks and hitting lists. -/
theorem geometric_decay_of_log_lt {q M : ℝ} {t : ℕ} (hq : q ≤ 1) (hM : 0 < M)
    (ht : Real.log M < q * (t : ℝ)) : (1 - q)^t * M < 1 := by
  have h : 1 - q ≤ Real.exp (-q) := by linarith only [Real.add_one_le_exp (-q)]
  have he : Real.exp (-q)^t = Real.exp (-(q * (t : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    _ ≤ Real.exp (-q)^t * M :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hq) h t) hM.le
    _ < Real.exp (-(q * (t : ℝ))) * Real.exp (q * (t : ℝ)) := by
      rw [he]
      exact mul_lt_mul_of_pos_left ((Real.log_lt_iff_lt_exp hM).mp ht) (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- For positive density a natural budget of `⌈log M / q⌉₊ + 1` suffices. -/
theorem geometric_decay_at_ceiling {q M : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hM : 0 < M) :
    (1 - q)^(⌈Real.log M / q⌉₊ + 1) * M < 1 := by
  apply geometric_decay_of_log_lt hq' hM
  have hc : Real.log M / q ≤ (⌈Real.log M / q⌉₊ : ℝ) := Nat.le_ceil _
  have hle := (div_le_iff₀ hq).mp hc
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  linarith only [hle, hq]

end Erdos184.Pool
