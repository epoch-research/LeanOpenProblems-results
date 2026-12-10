import FormalConjecturesUtil

/-!
# A polynomial lower bound implies growth faster than the logarithm

This analytic step is independent of the arithmetic construction: an eventual bound
`n ≤ 1 + K * (f n + 1)^d`, with fixed positive `K` and `d`, forces
`f n / log n → ∞`. No monotonicity assumption on `f` is needed.
-/

open Filter

namespace SumPrime

/-- An eventual polynomial bound on `n` in terms of `f n` forces `f n / log n`
to tend to infinity. The exponent and coefficient may be any fixed positive values. -/
theorem ratio_log_tendsto_of_eventually_polynomial_bound
    (f : ℕ → ℕ) (K : ℝ) (d : ℕ) (hK : 0 < K) (hd : 0 < d)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ 1 + K * ((f n : ℝ) + 1) ^ d) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  let C : ℝ := max M 0 + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hsmall : (fun x : ℝ => 1 + K * (C * Real.log x) ^ d) =o[atTop]
      (fun x => x) := by
    simpa only [mul_pow, mul_assoc] using!
      (Asymptotics.isLittleO_const_id_atTop (1 : ℝ)).add
        ((Real.isLittleO_pow_log_id_atTop (n := d)).const_mul_left (K * C ^ d))
  have hsmallNat :=
    (hsmall.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  have hlog : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (0 : ℝ))
  filter_upwards [h, hsmallNat, hlog, hpos] with n hn hsmalln hlogn hnpos
  have hsmalln' : 1 + K * (C * Real.log (n : ℝ)) ^ d ≤ (1 / 2 : ℝ) * n := by
    apply (le_abs_self _).trans
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs,
      abs_of_pos hnpos] using hsmalln
  have hpower : (C * Real.log (n : ℝ)) ^ d < ((f n : ℝ) + 1) ^ d := by
    nlinarith
  have hbase : C * Real.log (n : ℝ) < (f n : ℝ) + 1 :=
    (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (Nat.ne_of_gt hd)).mp hpower
  apply (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).2
  have hMC : M + 1 ≤ C := by
    dsimp [C]
    linarith [le_max_left M 0]
  have hMlog := mul_le_mul_of_nonneg_right hMC (by linarith : 0 ≤ Real.log (n : ℝ))
  nlinarith

/-- A polynomial bound valid for every natural number implies growth faster than
`log n`, without any monotonicity hypothesis on `f`. -/
theorem ratio_log_tendsto_of_polynomial_bound
    (f : ℕ → ℕ) (K : ℝ) (d : ℕ) (hK : 0 < K) (hd : 0 < d)
    (h : ∀ n : ℕ, (n : ℝ) ≤ 1 + K * ((f n : ℝ) + 1) ^ d) :
    Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop :=
  ratio_log_tendsto_of_eventually_polynomial_bound f K d hK hd (Eventually.of_forall h)

end SumPrime
