import Submission.GPY.HighSmoothParameters
import Submission.GPY.BetaConstants

/-!
# Smoothing the critical GPY model without losing its coefficient

For fixed positive `ell` and arbitrary `q`, the functions
`y^ell / ell! * (1 - (1-y)^N)^q` vanish to high order at zero and converge
in the two GPY beta quadratic forms to the original monomial.  This file is
an unconditional analytic approximation result.  The transfer from these
model functions to actual prime moments is a separate task.
-/

open Complex Real Finset Filter Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 6000000
namespace GPY.SmoothApproximation
open GPY.BetaConstants GPY.LocalScaling

/-- The critical monomial for the `k`th derivative of a GPY weight. -/
noncomputable def baseDerivative (ell : ℕ) (y : ℝ) : ℝ :=
  y ^ ell / (ell.factorial : ℝ)

/-- A derivative model with an arbitrarily high zero at the origin. -/
noncomputable def smoothDerivative (ell q N : ℕ) (y : ℝ) : ℝ :=
  baseDerivative ell y * (1 - (1 - y) ^ N) ^ q

/-- The previous derivative level is the primitive of the smoothed model. -/
noncomputable def smoothPrimitive (ell q N : ℕ) (y : ℝ) : ℝ :=
  ∫ t : ℝ in 0..y, smoothDerivative ell q N t

/-- The original primitive. -/
noncomputable def basePrimitive (ell : ℕ) (y : ℝ) : ℝ :=
  y ^ (ell + 1) / ((ell + 1).factorial : ℝ)

/-- The beta weight of degree `d`. -/
noncomputable def betaWeight (d : ℕ) (y : ℝ) : ℝ :=
  (1 - y) ^ d / (d.factorial : ℝ)

/-- Mass and inside model forms.  For `k ≥ 2` these are precisely the two
quadratic beta forms appearing in GPY. -/
noncomputable def massModel (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ in Set.Icc 0 1, betaWeight (k - 1) y * (f y) ^ 2

noncomputable def insideModel (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ y : ℝ in Set.Icc 0 1, betaWeight (k - 2) y * (f y) ^ 2

/-- Every factorial, viewed in the reals, is at least one. -/
theorem factorial_ge_one (n : ℕ) : (1 : ℝ) ≤ (n.factorial : ℝ) := by
  exact_mod_cast Nat.factorial_pos n

theorem baseDerivative_continuous (ell : ℕ) : Continuous (baseDerivative ell) := by
  unfold baseDerivative
  fun_prop

theorem smoothDerivative_continuous (ell q N : ℕ) : Continuous (smoothDerivative ell q N) := by
  unfold smoothDerivative baseDerivative
  fun_prop

theorem smoothPrimitive_continuous (ell q N : ℕ) : Continuous (smoothPrimitive ell q N) := by
  unfold smoothPrimitive
  apply intervalIntegral.continuous_primitive
  intro a b
  exact (smoothDerivative_continuous ell q N).intervalIntegrable a b

/-- Both derivative models lie in `[0,1]` on the unit interval. -/
theorem baseDerivative_bounds (ell : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ baseDerivative ell y ∧ baseDerivative ell y ≤ 1 := by
  have hf : (1 : ℝ) ≤ (ell.factorial : ℝ) := factorial_ge_one ell
  have hp : 0 ≤ y ^ ell := pow_nonneg hy.1 _
  have hp1 : y ^ ell ≤ 1 := pow_le_one₀ hy.1 hy.2
  unfold baseDerivative
  constructor
  · exact div_nonneg hp (by linarith)
  · exact (div_le_one (by linarith : (0 : ℝ) < ell.factorial)).2 (hp1.trans hf)

theorem smoothDerivative_bounds (ell q N : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ smoothDerivative ell q N y ∧ smoothDerivative ell q N y ≤ 1 := by
  have hbase := baseDerivative_bounds ell hy
  have hz : 0 ≤ 1 - y := by linarith [hy.2]
  have hz1 : 1 - y ≤ 1 := by linarith [hy.1]
  have hp0 : 0 ≤ (1 - y) ^ N := pow_nonneg hz _
  have hp1 : (1 - y) ^ N ≤ 1 := pow_le_one₀ hz hz1
  have hq0 : 0 ≤ (1 - (1 - y) ^ N) ^ q := pow_nonneg (by linarith) _
  have hq1 : (1 - (1 - y) ^ N) ^ q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold smoothDerivative
  constructor
  · exact mul_nonneg hbase.1 hq0
  · calc
      _ ≤ 1 * 1 := mul_le_mul hbase.2 hq1 hq0 (by norm_num)
      _ = 1 := by ring

theorem betaWeight_bounds (d : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ betaWeight d y ∧ betaWeight d y ≤ 1 := by
  have hf : (1 : ℝ) ≤ (d.factorial : ℝ) := factorial_ge_one d
  have hz : 0 ≤ 1 - y := by linarith [hy.2]
  have hz1 : 1 - y ≤ 1 := by linarith [hy.1]
  have hp : 0 ≤ (1 - y) ^ d := pow_nonneg hz _
  have hp1 : (1 - y) ^ d ≤ 1 := pow_le_one₀ hz hz1
  unfold betaWeight
  constructor
  · exact div_nonneg hp (by linarith)
  · exact (div_le_one (by linarith : (0 : ℝ) < d.factorial)).2 (hp1.trans hf)

/-- For positive `ell`, the smoothed derivative tends pointwise to the
critical monomial even at zero. -/
theorem tendsto_smoothDerivative (ell q : ℕ) (hell : 0 < ell) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    Tendsto (fun N : ℕ => smoothDerivative ell q N y) atTop (𝓝 (baseDerivative ell y)) := by
  by_cases hy0 : y = 0
  · subst y
    have hzero : baseDerivative ell 0 = 0 := by simp [baseDerivative, ne_of_gt hell]
    simp only [smoothDerivative, hzero, zero_mul]
    exact tendsto_const_nhds
  · have hypos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have hpow : Tendsto (fun N : ℕ => (1 - y) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [hy.2]) (by linarith)
    have hs : Tendsto (fun N : ℕ => (1 - (1 - y) ^ N) ^ q) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hpow).pow q
    simpa only [smoothDerivative, mul_one] using hs.const_mul (baseDerivative ell y)

/-- The base primitive is the integral of the base derivative. -/
theorem integral_baseDerivative (ell : ℕ) (y : ℝ) :
    (∫ t : ℝ in 0..y, baseDerivative ell t) = basePrimitive ell y := by
  unfold baseDerivative basePrimitive
  rw [intervalIntegral.integral_div, integral_pow]
  have hf : (((ell + 1).factorial : ℕ) : ℝ) = ((ell : ℝ) + 1) * (ell.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hf]
  simp only [zero_pow (by omega : ell + 1 ≠ 0), sub_zero]
  rw [div_div]

/-- The smoothed primitive lies in `[0,1]` on the unit interval. -/
theorem smoothPrimitive_bounds (ell q N : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ smoothPrimitive ell q N y ∧ smoothPrimitive ell q N y ≤ 1 := by
  have hf : IntervalIntegrable (smoothDerivative ell q N) volume 0 y :=
    (smoothDerivative_continuous ell q N).intervalIntegrable 0 y
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 y := intervalIntegrable_const
  have hpt : ∀ t ∈ Set.Icc 0 y, t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hy.2⟩
  constructor
  · exact intervalIntegral.integral_nonneg hy.1 (fun t ht => (smoothDerivative_bounds ell q N (hpt t ht)).1)
  · have h := intervalIntegral.integral_mono_on hy.1 hf hc
      (fun t ht => (smoothDerivative_bounds ell q N (hpt t ht)).2)
    have hc' : (∫ _t : ℝ in 0..y, (1 : ℝ)) = y := by simp
    rw [hc'] at h
    exact h.trans hy.2

/-- The original primitive has the same simple interval bound. -/
theorem basePrimitive_bounds (ell : ℕ) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    0 ≤ basePrimitive ell y ∧ basePrimitive ell y ≤ 1 := by
  have hf : (1 : ℝ) ≤ ((ell + 1).factorial : ℝ) := factorial_ge_one (ell + 1)
  have hp : 0 ≤ y ^ (ell + 1) := pow_nonneg hy.1 _
  have hp1 : y ^ (ell + 1) ≤ 1 := pow_le_one₀ hy.1 hy.2
  unfold basePrimitive
  constructor
  · exact div_nonneg hp (by linarith)
  · exact (div_le_one (by linarith : (0 : ℝ) < (ell + 1).factorial)).2 (hp1.trans hf)

/-- The primitive model converges pointwise, by dominated convergence on
`[0,y]`. -/
theorem tendsto_smoothPrimitive (ell q : ℕ) (hell : 0 < ell) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    Tendsto (fun N : ℕ => smoothPrimitive ell q N y) atTop (𝓝 (basePrimitive ell y)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 y)
  have hmeas (N : ℕ) : AEStronglyMeasurable (smoothDerivative ell q N) μ :=
    (smoothDerivative_continuous ell q N).aestronglyMeasurable
  have hbound : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
    exact integrableOn_const (measure_Icc_lt_top.ne)
  have hb (N : ℕ) : ∀ᵐ t ∂μ, ‖smoothDerivative ell q N t‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hy.2⟩
    have h := smoothDerivative_bounds ell q N ht'
    simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun N : ℕ => smoothDerivative ell q N t)
      atTop (𝓝 (baseDerivative ell t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact tendsto_smoothDerivative ell q hell ⟨ht.1, ht.2.trans hy.2⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ)) hmeas hbound hb hlim
  have heq (f : ℝ → ℝ) : (∫ t : ℝ, f t ∂μ) = ∫ t : ℝ in 0..y, f t := by
    change (∫ t : ℝ in Set.Icc 0 y, f t) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.1]
  simp_rw [heq] at h
  simpa only [smoothPrimitive, integral_baseDerivative] using h

/-- Uniform boundedness and pointwise convergence imply convergence of the
mass beta form. -/
theorem tendsto_massModel (k ell q : ℕ) (hell : 0 < ell) :
    Tendsto (fun N : ℕ => massModel k (smoothDerivative ell q N)) atTop
      (𝓝 (massModel k (baseDerivative ell))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let F : ℕ → ℝ → ℝ := fun N y => betaWeight (k - 1) y * (smoothDerivative ell q N y) ^ 2
  let f : ℝ → ℝ := fun y => betaWeight (k - 1) y * (baseDerivative ell y) ^ 2
  have hmeas (N : ℕ) : AEStronglyMeasurable (F N) μ := by
    have hc : Continuous (F N) := by
      dsimp [F, betaWeight, smoothDerivative, baseDerivative]
      fun_prop
    exact hc.aestronglyMeasurable
  have hbound : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrableOn_const (measure_Icc_lt_top.ne)
  have hb (N : ℕ) : ∀ᵐ y ∂μ, ‖F N y‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hw := betaWeight_bounds (k - 1) hy
    have hg := smoothDerivative_bounds ell q N hy
    have hs : (smoothDerivative ell q N y) ^ 2 ≤ 1 := pow_le_one₀ hg.1 hg.2
    have hn : 0 ≤ F N y := by dsimp [F]; exact mul_nonneg hw.1 (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [F]
    calc
      _ ≤ 1 * 1 := mul_le_mul hw.2 hs (sq_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun N : ℕ => F N y) atTop (𝓝 (f y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ((tendsto_smoothDerivative ell q hell hy).pow 2).const_mul _
  exact tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ)) hmeas hbound hb hlim

/-- The corresponding inside-shift beta form converges too. -/
theorem tendsto_insideModel (k ell q : ℕ) (hell : 0 < ell) :
    Tendsto (fun N : ℕ => insideModel k (smoothPrimitive ell q N)) atTop
      (𝓝 (insideModel k (basePrimitive ell))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let F : ℕ → ℝ → ℝ := fun N y => betaWeight (k - 2) y * (smoothPrimitive ell q N y) ^ 2
  let f : ℝ → ℝ := fun y => betaWeight (k - 2) y * (basePrimitive ell y) ^ 2
  have hmeas (N : ℕ) : AEStronglyMeasurable (F N) μ := by
    have hw : Continuous (betaWeight (k - 2)) := by unfold betaWeight; fun_prop
    have hc : Continuous (F N) := hw.mul ((smoothPrimitive_continuous ell q N).pow 2)
    exact hc.aestronglyMeasurable
  have hbound : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrableOn_const (measure_Icc_lt_top.ne)
  have hb (N : ℕ) : ∀ᵐ y ∂μ, ‖F N y‖ ≤ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hw := betaWeight_bounds (k - 2) hy
    have hg := smoothPrimitive_bounds ell q N hy
    have hs : (smoothPrimitive ell q N y) ^ 2 ≤ 1 := pow_le_one₀ hg.1 hg.2
    have hn : 0 ≤ F N y := by dsimp [F]; exact mul_nonneg hw.1 (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    dsimp [F]
    calc
      _ ≤ 1 * 1 := mul_le_mul hw.2 hs (sq_nonneg _) (by norm_num)
      _ = 1 := by ring
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun N : ℕ => F N y) atTop (𝓝 (f y)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ((tendsto_smoothPrimitive ell q hell hy).pow 2).const_mul _
  exact tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ)) hmeas hbound hb hlim

#print axioms tendsto_smoothDerivative
#print axioms integral_baseDerivative
#print axioms smoothPrimitive_bounds
#print axioms tendsto_smoothPrimitive
#print axioms tendsto_massModel
#print axioms tendsto_insideModel
end GPY.SmoothApproximation
