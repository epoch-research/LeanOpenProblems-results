import Submission.Bounds

/-!
# Superlogarithmic growth from a polynomial cardinality bound

A fixed polynomial upper bound for `n` in terms of `f n + 1`, together with
`f n → ∞`, implies `f n / log n → ∞`. The polynomial cardinality estimate is
an explicit hypothesis; this file is independent of its combinatorial proof.
-/

open Filter
open scoped Topology

namespace Erdos126Bounds

/-- Any fixed polynomial bound implies superlogarithmic growth for a function
already tending to infinity. The additive `1` allows the exceptional element
`0` in a finite set of natural numbers. -/
theorem polynomial_bound_tendsto_of_tendsto
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (C : ℝ) (hC : 0 < C) (k : ℕ)
    (hpoly : ∀ n : ℕ, (n : ℝ) ≤ C * ((f n : ℝ) + 1) ^ k + 1) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hfR : Tendsto (fun n => (f n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hf
  have hfR1 : Tendsto (fun n => (f n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hfR
  have hlog : Tendsto (fun n => Real.log ((f n : ℝ) + 1) / (f n : ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_neg_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hfR1
  have hupper : Tendsto
      (fun n => (Real.log (C + 1) + (k : ℝ) * Real.log ((f n : ℝ) + 1)) /
        (f n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      (hfR.const_div_atTop (Real.log (C + 1))).add (hlog.const_mul (k : ℝ))
  have hlog_bound : ∀ n : ℕ, 2 ≤ n →
      Real.log (n : ℝ) ≤ Real.log (C + 1) + (k : ℝ) * Real.log ((f n : ℝ) + 1) := by
    intro n hn
    have hpow : (1 : ℝ) ≤ ((f n : ℝ) + 1) ^ k :=
      one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have hb : (n : ℝ) ≤ (C + 1) * ((f n : ℝ) + 1) ^ k := by
      nlinarith [hpoly n]
    have hn0 : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    have hC1 : C + 1 ≠ 0 := ne_of_gt (by linarith)
    have hf1 : (f n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    calc
      Real.log (n : ℝ) ≤ Real.log ((C + 1) * ((f n : ℝ) + 1) ^ k) :=
        Real.log_le_log hn0 hb
      _ = Real.log (C + 1) + (k : ℝ) * Real.log ((f n : ℝ) + 1) := by
        rw [Real.log_mul hC1 (pow_ne_zero _ hf1), Real.log_pow]
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (f n : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hf.eventually_ge_atTop 1] with n hn hfn
    exact div_pos (log_pos hn) (by exact_mod_cast (show 0 < f n by omega))
  have hzero : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (f n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (hpos.mono fun _ h => h.le) ?_ hupper
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact div_le_div_of_nonneg_right (hlog_bound n hn) (Nat.cast_nonneg _)
  have hzero' : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (f n : ℝ))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp hzero'

/-- The natural-number polynomial bound needed for the extremal function.
No assertion of the polynomial bound itself is made here. -/
theorem polynomial_bound_tendsto (f : ℕ → ℕ) (hf : IsOptimal f)
    (hpoly : ∀ n, n ≤ 100 * (f n + 1) ^ 8 + 1) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  apply polynomial_bound_tendsto_of_tendsto f (tendsto_optimal_atTop hf)
    100 (by norm_num) 8
  intro n
  exact_mod_cast hpoly n

end Erdos126Bounds
