import Submission.GPY.ArithmeticPerron

/-!
# Explicit arithmetic truncation error for Perron inversion

For a nonintegral cutoff, the finite-height vertical integral differs from
the sharp finite coefficient sum by a convergent, explicit positive series
of the familiar `1/(H |log(x/n)|)` form.  All series interchanges and
summability claims are proved here.  A uniform estimate in the growing
cutoff, and the contour shift and zero-free region required for
Siegel--Walfisz, are separate analytic tasks.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral Finset
open scoped Topology BigOperators LSeries.notation ArithmeticFunction
set_option maxHeartbeats 9000000
namespace GPY.PerronError
open GPY.PerronKernel GPY.ArithmeticPerron GPY.PrimePowersCharacters

/-- Individual terms of the truncated arithmetic Perron series. -/
noncomputable def kernelTerm (f : ℕ → ℂ) (x c H : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else f n * truncatedPerronKernel (x / (n : ℝ)) c H

/-- Individual terms of the limiting sharp cutoff. -/
noncomputable def stepTerm (f : ℕ → ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else f n * perronStep (x / (n : ℝ))

/-- The explicit nonnegative term in the arithmetic Perron remainder. -/
noncomputable def errorWeight (f : ℕ → ℂ) (x c : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ‖f n‖ * (x / (n : ℝ)) ^ c / |Real.log (x / (n : ℝ))|

theorem errorWeight_nonneg (f : ℕ → ℂ) (x c : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ errorWeight f x c n := by
  unfold errorWeight
  split_ifs
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg hx (Nat.cast_nonneg _)) _))
      (abs_nonneg _)

/-- On the tail `n ≥ 2x`, the logarithmic denominator is uniformly bounded
away from zero. -/
theorem log_two_le_abs_log_div (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 2 * x ≤ (n : ℝ)) :
    Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
  have hnr : (0 : ℝ) < n := by linarith
  have hdivpos : 0 < x / (n : ℝ) := div_pos hx hnr
  have hdivle : x / (n : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hnr).2
    linarith
  have hlog := Real.log_le_log hdivpos hdivle
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hhalf] at hlog
  have habs := neg_le_abs (Real.log (x / (n : ℝ)))
  linarith

/-- The explicit error series converges absolutely for any fixed positive
cutoff as soon as the Dirichlet series converges on the line.  This uses
only the far tail; no nonintegrality assumption is needed for summability. -/
theorem summable_errorWeight (f : ℕ → ℂ) (x c : ℝ) (hx : 0 < x)
    (hf : LSeriesSummable f (c : ℂ)) : Summable (errorWeight f x c) := by
  let C : ℝ := x ^ c / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmajor : Summable (fun n : ℕ => C * ‖LSeries.term f (c : ℂ) n‖) :=
    (summable_norm_iff.mpr hf).mul_left C
  apply hmajor.of_norm_bounded_eventually_nat
  have hbig : ∀ᶠ n : ℕ in atTop, 2 * x + 1 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * x + 1)
  filter_upwards [hbig] with n hn
  have hnr : (0 : ℝ) < n := by linarith
  have hn0 : n ≠ 0 := by exact_mod_cast hnr.ne'
  have hden : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := log_two_le_abs_log_div x hx n (by linarith)
  have hinv : |Real.log (x / (n : ℝ))|⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog2 hden
  have hnorm : ‖LSeries.term f (c : ℂ) n‖ = ‖f n‖ / (n : ℝ) ^ c := by
    rw [LSeries.norm_term_eq, if_neg hn0]
    simp only [Complex.ofReal_re]
  rw [Real.norm_eq_abs, abs_of_nonneg (errorWeight_nonneg f x c hx.le n)]
  rw [errorWeight, if_neg hn0, Real.div_rpow hx.le (Nat.cast_nonneg n), hnorm]
  calc
    _ = (‖f n‖ * (x ^ c / (n : ℝ) ^ c)) * |Real.log (x / (n : ℝ))|⁻¹ := by ring
    _ ≤ (‖f n‖ * (x ^ c / (n : ℝ) ^ c)) * (Real.log 2)⁻¹ := by
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = C * (‖f n‖ / (n : ℝ) ^ c) := by dsimp [C]; ring

/-- A sharp step can be nonzero only at a positive integer at most the
floor of the cutoff. -/
theorem stepTerm_eq_zero_of_not_mem (f : ℕ → ℂ) (x : ℝ) (hx : 0 < x)
    (n : ℕ) (hn : n ∉ Finset.Icc 1 ⌊x⌋₊) : stepTerm f x n = 0 := by
  by_cases hn0 : n = 0
  · simp [stepTerm, hn0]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnlarge : ⌊x⌋₊ < n := by
      have : ¬(1 ≤ n ∧ n ≤ ⌊x⌋₊) := by simpa only [Finset.mem_Icc] using hn
      omega
    have hxlt : x < (n : ℝ) := (Nat.floor_lt hx.le).mp hnlarge
    have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hdiv : x / (n : ℝ) < 1 := (div_lt_one hnr).2 hxlt
    simp [stepTerm, hn0, perronStep_of_lt_one hdiv]

theorem summable_stepTerm (f : ℕ → ℂ) (x : ℝ) (hx : 0 < x) : Summable (stepTerm f x) :=
  summable_of_ne_finset_zero (stepTerm_eq_zero_of_not_mem f x hx)

/-- At a nonintegral cutoff, the sharp step series is exactly the finite
sum of coefficients through its floor. -/
theorem tsum_stepTerm_eq_sum (f : ℕ → ℂ) (x : ℝ) (hx : 0 < x)
    (hnonint : ∀ n : ℕ, x ≠ (n : ℝ)) :
    (∑' n : ℕ, stepTerm f x n) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n := by
  rw [tsum_eq_sum (stepTerm_eq_zero_of_not_mem f x hx)]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hle : (n : ℝ) ≤ x := (show (n : ℝ) ≤ (⌊x⌋₊ : ℝ) by exact_mod_cast hn'.2).trans (Nat.floor_le hx.le)
  have hlt : (n : ℝ) < x := lt_of_le_of_ne hle (Ne.symm (hnonint n))
  have hdiv : 1 < x / (n : ℝ) := (one_lt_div hnr).2 hlt
  simp [stepTerm, hn0, perronStep_of_one_lt hdiv]

/-- Termwise error bound from the verified scalar Perron kernel. -/
theorem norm_kernelTerm_sub_stepTerm_le (f : ℕ → ℂ) (x c H : ℝ)
    (hx : 0 < x) (hc : 0 < c) (hH : 0 < H)
    (hnonint : ∀ n : ℕ, x ≠ (n : ℝ)) (n : ℕ) :
    ‖kernelTerm f x c H n - stepTerm f x n‖ ≤
      (Real.pi * H)⁻¹ * errorWeight f x c n := by
  by_cases hn : n = 0
  · simp [kernelTerm, stepTerm, errorWeight, hn]
  · have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have harg : 0 < x / (n : ℝ) := div_pos hx hnr
    have harg1 : x / (n : ℝ) ≠ 1 := by
      intro he
      have := (div_eq_one_iff_eq hnr.ne').mp he
      exact hnonint n this
    have hk := norm_truncatedPerronKernel_sub_step_le harg harg1 hc hH
    rw [kernelTerm, stepTerm, errorWeight, if_neg hn, if_neg hn, if_neg hn, ← mul_sub, norm_mul]
    calc
      _ ≤ ‖f n‖ * ((x / (n : ℝ)) ^ c / (Real.pi * H * |Real.log (x / (n : ℝ))|)) :=
        mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = _ := by ring

/-- The difference series and the kernel series are summable at a
nonintegral cutoff. -/
theorem summable_kernelTerm (f : ℕ → ℂ) (x c H : ℝ) (hx : 0 < x) (hc : 0 < c) (hH : 0 < H)
    (hnonint : ∀ n : ℕ, x ≠ (n : ℝ)) (hf : LSeriesSummable f (c : ℂ)) :
    Summable (kernelTerm f x c H) := by
  have hmajor := (summable_errorWeight f x c hx hf).mul_left (Real.pi * H)⁻¹
  have hdiff : Summable (fun n => kernelTerm f x c H n - stepTerm f x n) :=
    hmajor.of_norm_bounded (norm_kernelTerm_sub_stepTerm_le f x c H hx hc hH hnonint)
  have h := hdiff.add (summable_stepTerm f x hx)
  simpa only [sub_add_cancel] using h

/-- Explicit finite-height Perron error for a general absolutely convergent
Dirichlet series at a nonintegral cutoff. -/
theorem norm_arithmetic_perron_sub_sum_le (f : ℕ → ℂ) (x c H : ℝ)
    (hx : 0 < x) (hc : 0 < c) (hH : 0 < H)
    (hnonint : ∀ n : ℕ, x ≠ (n : ℝ)) (hf : LSeriesSummable f (c : ℂ)) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ in (-H)..H, LSeries f (verticalLine c t) * perronIntegrand x c t) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
      (Real.pi * H)⁻¹ * ∑' n : ℕ, errorWeight f x c n := by
  rw [arithmetic_perron_eq_tsum f x c H hx hc hH.le hf, ← tsum_stepTerm_eq_sum f x hx hnonint]
  change ‖(∑' n : ℕ, kernelTerm f x c H n) - (∑' n : ℕ, stepTerm f x n)‖ ≤ _
  have hk := summable_kernelTerm f x c H hx hc hH hnonint hf
  have hs := summable_stepTerm f x hx
  rw [← hk.tsum_sub hs]
  have hdiff := hk.sub hs
  have hmajor := (summable_errorWeight f x c hx hf).mul_left (Real.pi * H)⁻¹
  calc
    _ ≤ ∑' n : ℕ, ‖kernelTerm f x c H n - stepTerm f x n‖ := norm_tsum_le_tsum_norm hdiff.norm
    _ ≤ ∑' n : ℕ, (Real.pi * H)⁻¹ * errorWeight f x c n :=
      Summable.tsum_le_tsum (norm_kernelTerm_sub_stepTerm_le f x c H hx hc hH hnonint)
        hdiff.norm hmajor
    _ = _ := tsum_mul_left

#print axioms log_two_le_abs_log_div
#print axioms summable_errorWeight
#print axioms stepTerm_eq_zero_of_not_mem
#print axioms tsum_stepTerm_eq_sum
#print axioms norm_kernelTerm_sub_stepTerm_le
#print axioms summable_kernelTerm
#print axioms norm_arithmetic_perron_sub_sum_le
end GPY.PerronError
