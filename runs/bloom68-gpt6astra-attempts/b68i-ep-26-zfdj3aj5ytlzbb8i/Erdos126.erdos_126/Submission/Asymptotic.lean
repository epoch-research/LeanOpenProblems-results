import FormalConjecturesUtil

/-!
# An asymptotic consequence of a polynomial cardinality bound

A natural-valued function satisfying `n ≤ C * (f n + 1) ^ k` grows faster than
`log n`. No monotonicity of the function is needed. In particular, this applies
to the bound `n ≤ 128 * (f n + 1) ^ 4 + 3`, independently of its arithmetic proof.
-/

open Filter
open scoped Topology

namespace Erdos126

/-- A polynomial upper bound for the index forces the function to tend to infinity. -/
theorem tendsto_atTop_of_polynomial_bound (f : ℕ → ℕ) (C k : ℕ)
    (hf : ∀ n, n ≤ C * (f n + 1) ^ k) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ?_
  refine ⟨C * (b + 1) ^ k + 1, fun n hn => ?_⟩
  by_contra h
  have hfb : f n + 1 ≤ b + 1 := by omega
  have hbound := (hf n).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hfb k))
  omega

/-- Any fixed polynomial bound for the index implies growth faster than the logarithm. -/
theorem tendsto_div_log_atTop_of_polynomial_bound (f : ℕ → ℕ) (C k : ℕ)
    (hC : 0 < C) (hf : ∀ n, n ≤ C * (f n + 1) ^ k) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  have hC' : 0 < (C : ℝ) := by exact_mod_cast hC
  have hfTop : Tendsto (fun n => (f n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_of_polynomial_bound f C k hf)
  have hf1Top : Tendsto (fun n => (f n : ℝ) + 1) atTop atTop :=
    hfTop.atTop_add tendsto_const_nhds
  have hf1pos (n : ℕ) : 0 < (f n : ℝ) + 1 := by positivity
  have hlogBound : ∀ᶠ n : ℕ in atTop,
      Real.log n ≤ Real.log C + (k : ℝ) * Real.log ((f n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hbound : (n : ℝ) ≤ (C : ℝ) * ((f n : ℝ) + 1) ^ k := by
      exact_mod_cast hf n
    calc
      Real.log n ≤ Real.log ((C : ℝ) * ((f n : ℝ) + 1) ^ k) :=
        Real.log_le_log hnpos hbound
      _ = Real.log C + (k : ℝ) * Real.log ((f n : ℝ) + 1) := by
        rw [Real.log_mul (ne_of_gt hC') (pow_ne_zero _ (ne_of_gt (hf1pos n))),
          Real.log_pow]
  have hlogRatio : Tendsto
      (fun n => Real.log ((f n : ℝ) + 1) / ((f n : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hf1Top
  have hupper : Tendsto
      (fun n => (Real.log C + (k : ℝ) * Real.log ((f n : ℝ) + 1)) /
        ((f n : ℝ) + 1)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun n => Real.log C / ((f n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hf1Top
    simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
      hconst.add (hlogRatio.const_mul (k : ℝ))
  have hpositive : ∀ᶠ n : ℕ in atTop, 0 < Real.log n / ((f n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact div_pos (Real.log_pos hn') (hf1pos n)
  have hzero : Tendsto (fun n : ℕ => Real.log n / ((f n : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero' (hpositive.mono fun _ hn => le_of_lt hn) ?_ hupper
    filter_upwards [hlogBound] with n hn
    exact div_le_div_of_nonneg_right hn (le_of_lt (hf1pos n))
  have hright : Tendsto (fun n : ℕ => Real.log n / ((f n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hzero, hpositive⟩
  have hreciprocal : Tendsto (fun n => ((f n : ℝ) + 1) / Real.log n) atTop atTop := by
    have hi := hright.inv_tendsto_nhdsGT_zero
    change Tendsto (fun n : ℕ => (Real.log n / ((f n : ℝ) + 1))⁻¹) atTop atTop at hi
    simpa only [inv_div] using hi
  have hinvLog : Tendsto (fun n : ℕ => (1 : ℝ) / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [add_div, add_neg_cancel_right] using hreciprocal.atTop_add hinvLog.neg

/-- The quartic bound needed for Erdős Problem 126 implies the desired logarithmic growth. -/
theorem tendsto_div_log_atTop_of_quartic_bound (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 128 * (f n + 1) ^ 4 + 3) :
    Tendsto (fun n => (f n : ℝ) / Real.log n) atTop atTop := by
  apply tendsto_div_log_atTop_of_polynomial_bound f 512 4 (by norm_num)
  intro n
  have hpow : 1 ≤ (f n + 1) ^ 4 := Nat.one_le_pow 4 (f n + 1) (by omega)
  have hn := hf n
  omega

end Erdos126
