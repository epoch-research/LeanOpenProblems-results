import FormalConjecturesUtil

/-!
# The logarithmic limit from a polynomial bound

The eventual inequality `n ≤ 8 * (f n) ^ 4 + 2` forces `f n → ∞` and then
`log n ≤ log 10 + 4 * log (f n)` eventually.  Since `log x = o(x)`, it follows
that `log n / f n → 0` through positive values.  Inverting gives the desired
limit.  This argument is independent of the Erdős problem's specification.
-/

namespace E126Limit

open Filter
open scoped Topology

/-- The polynomial bound alone forces the natural-valued function to diverge. -/
lemma tendsto_atTop_of_eventually_bound (f : ℕ → ℕ)
    (hbound : ∀ᶠ n in atTop, n ≤ 8 * (f n) ^ 4 + 2) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hbound, eventually_ge_atTop (8 * b ^ 4 + 3)] with n hn hb
  by_contra hf
  have hpow : (f n) ^ 4 ≤ b ^ 4 := Nat.pow_le_pow_left (by omega) 4
  omega

/-- An eventual polynomial bound suffices for the logarithmic endpoint limit. -/
lemma completeLean_of_eventually (f : ℕ → ℕ)
    (hbound : ∀ᶠ n in atTop, n ≤ 8 * (f n) ^ 4 + 2) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  have hf : Tendsto (fun n => (f n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_of_eventually_bound f hbound)
  have hlog : Tendsto (fun n => Real.log (f n : ℝ) / (f n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf
  have hconst : Tendsto (fun n => Real.log 10 / (f n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  have hupper : Tendsto
      (fun n => (Real.log 10 + 4 * Real.log (f n : ℝ)) / (f n : ℝ))
      atTop (𝓝 0) := by
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      hconst.add (hlog.const_mul 4)
  have hlog_bound : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) ≤ Real.log 10 + 4 * Real.log (f n : ℝ) := by
    filter_upwards [hbound, hf.eventually_ge_atTop 1,
      eventually_ge_atTop (3 : ℕ)] with n hn hfn hn3
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    have hn' : (n : ℝ) ≤ 8 * (f n : ℝ) ^ 4 + 2 := by exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (f n : ℝ) ^ 4 := one_le_pow₀ hfn
    have hb : (n : ℝ) ≤ 10 * (f n : ℝ) ^ 4 := by nlinarith
    have hfn_pos : (0 : ℝ) < f n := lt_of_lt_of_le zero_lt_one hfn
    calc
      Real.log (n : ℝ) ≤ Real.log (10 * (f n : ℝ) ^ 4) :=
        Real.log_le_log hn_pos hb
      _ = Real.log 10 + 4 * Real.log (f n : ℝ) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero 4 hfn_pos.ne'), Real.log_pow]
        norm_num
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (f n : ℝ) := by
    filter_upwards [hf.eventually_gt_atTop 0,
      eventually_ge_atTop (3 : ℕ)] with n hfn hn
    have hn1 : (1 : ℝ) < n := by
      exact_mod_cast (show 1 < n by omega)
    exact div_pos (Real.log_pos hn1) hfn
  have hratio : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (f n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' (hpos.mono fun _ h => h.le) ?_ hupper
    filter_upwards [hlog_bound] with n hn
    exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
  have hratio_pos : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (f n : ℝ))
      atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hratio, hpos⟩
  simpa only [Function.comp_def, inv_div] using
    tendsto_inv_nhdsGT_zero.comp hratio_pos

/-- The polynomial bound implies that `f n / log n` tends to positive infinity. -/
lemma completeLean (f : ℕ → ℕ) (hbound : ∀ n, n ≤ 8 * (f n) ^ 4 + 2) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop :=
  completeLean_of_eventually f (Eventually.of_forall hbound)

end E126Limit
