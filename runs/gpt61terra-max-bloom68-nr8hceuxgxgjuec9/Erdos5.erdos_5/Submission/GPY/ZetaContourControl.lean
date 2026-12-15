import Submission.GPY.ZetaLogDerivative
import Submission.GPY.ZetaLowHeight
import Submission.GPY.ZetaContourScale
import Submission.GPY.ContourToSW

/-!
# Unconditional principal contour control and quantitative PNT

The logarithmic-power zero-free zeta strip, the corresponding logarithmic-
derivative bound, and a fixed low-height compactness argument together cover
the slow Perron contour.  This discharges the principal contour input and
proves the quantitative prime number theorem used by the GPY reduction.
The nonprincipal Siegel--Walfisz input remains separate and is not assumed or
proved here.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.ZetaContourControl
open GPY.ZetaLogDerivative GPY.ZetaLowHeight GPY.ZetaContourScale
open GPY.ZetaZeroFreeConstants GPY.ZetaThreeFourOne GPY.ContourToSW
open GPY.ContourScale GPY.ContourShift GPY.ScaleBounds GPY.PrincipalContour
open GPY.SWComponents GPY.SmallConductors GPY.CombinedSmallGaps

/-- The slow contour eventually lies to the right of any fixed line
`Re s = 1-d`. -/
theorem eventually_contourLeft_ge_fixed (d : ℝ) (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, 1 - d ≤ contourLeft 1 N := by
  filter_upwards [tendsto_sqrt_succ_logScale.eventually_ge_atTop (4 / d),
    eventually_contour_sizes 1 (by norm_num)] with N hs hsizes
  let Q := logScale (N + 1)
  have hQ : 0 < Q := by have := logScale_ge_one (N + 1); dsimp [Q]; linarith
  have hsqrt : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hmain : 4 / Real.sqrt Q ≤ d := by
    apply (div_le_iff₀ hsqrt).2
    have h := mul_le_mul_of_nonneg_left hs hd.le
    have he : d * (4 / d) = 4 := by field_simp
    rw [he] at h
    linarith
  change 1 - d ≤ 1 - 4 * 1 / Real.sqrt Q
  linarith

/-- The Perron starting line is eventually below `3/2`. -/
theorem eventually_contourRight_le_three_halves :
    ∀ᶠ N : ℕ in atTop, contourRight N ≤ 3 / 2 := by
  filter_upwards [tendsto_succ_logScale.eventually_ge_atTop 2] with N hQ
  let Q := logScale (N + 1)
  have hQp : 0 < Q := by linarith
  have hinv : Q⁻¹ ≤ 1 / 2 := by
    apply (inv_le_iff_one_le_mul₀ hQp).2
    linarith
  change 1 + Q⁻¹ ≤ 3 / 2
  linarith

/-- The principal zero-free rectangle and logarithmic-derivative control
required by the Perron-to-PNT reduction are unconditional. -/
theorem zetaContourControl : ZetaContourControl := by
  obtain ⟨A, hA, hreal⟩ := exists_zeta_real_norm_bound
  obtain ⟨d, C₀, hd, hC₀, hlow⟩ := exists_low_height_zeta_control
  let C₁ : ℝ := 1 + 2 * zetaD * zetaK A
  let C : ℝ := C₀ + C₁ * 7 ^ 9
  have hA0 : 0 ≤ A := by linarith
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    have := zetaD_pos
    have := zetaK_pos A hA0
    positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1, C, 9, by norm_num, hC, ?_⟩
  filter_upwards [eventually_contourLeft_ge_fixed d hd,
    eventually_contourLeft_in_zeta_strip A hA0, eventually_contourRight_le_three_halves]
    with N hleft0 hleft1 hright s hs
  let Q := logScale (N + 1)
  let H := contourHeight 1 N
  let M := zetaHeightIndex N
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQ9 : 1 ≤ Q ^ 9 := one_le_pow₀ hQ
  have hM : 1 ≤ M := zetaHeightIndex_pos N
  have hrect := Complex.mem_reProdIm.mp hs
  have hrelo : contourLeft 1 N ≤ s.re := hrect.1.1
  have hrehi : s.re ≤ contourRight N := hrect.1.2
  have him : |s.im| ≤ H := abs_le.mpr hrect.2
  have hre3 : s.re ≤ 3 / 2 := hrehi.trans hright
  by_cases ht : |s.im| ≤ 2
  · obtain ⟨hz, hb⟩ := hlow s (hleft0.trans hrelo) hre3 ht
    refine ⟨hz, hb.trans ?_⟩
    have hlow' : C₀ ≤ C₀ * Q ^ 9 := by
      nlinarith [mul_nonneg hC₀ (sub_nonneg.mpr hQ9)]
    have hextra : 0 ≤ C₁ * 7 ^ 9 * Q ^ 9 := by positivity
    dsimp [C]
    nlinarith
  · have ht2 : 2 ≤ |s.im| := (lt_of_not_ge ht).le
    have htwice : 2 * |s.im| ≤ (M : ℝ) - 1 := by
      exact (mul_le_mul_of_nonneg_left him (by norm_num)).trans (twice_contourHeight_le_index N)
    obtain ⟨hz, hb⟩ := regularized_logderiv_bound_in_strip A hA hreal M hM s
      (hleft1.trans hrelo) hre3 ht2 htwice
    refine ⟨hz, hb.trans ?_⟩
    have hpow : logScale (M + 1) ^ 9 ≤ 7 ^ 9 * Q ^ 9 := log_zetaHeightIndex_pow_le N
    have hmain := mul_le_mul_of_nonneg_left hpow hC₁
    have hextra : 0 ≤ C₀ * Q ^ 9 := by positivity
    dsimp [C, C₁] at *
    nlinarith

/-- Quantitative prime number theorem for `ψ`, with every fixed
logarithmic saving, proved without distribution hypotheses. -/
theorem quantitativePNT : QuantitativePNT :=
  quantitativePNT_of_contourControl zetaContourControl

/-- The only remaining distribution input for the verified GPY reduction is
the nonprincipal primitive-character Siegel--Walfisz estimate. -/
theorem small_gap_of_nonprincipal_SW (hSW : NonprincipalSiegelWalfisz) :
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
      ∃ n ≥ N, Erdos5.normalizedGap n < ε := by
  apply small_gap_of_small_conductor_SW
  exact maximalSW_iff_components.mpr ⟨quantitativePNT, hSW⟩

/-- The same remaining input yields a strictly increasing subsequence whose
normalized gaps tend to exactly zero. -/
theorem zero_subsequence_of_nonprincipal_SW (hSW : NonprincipalSiegelWalfisz) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => Erdos5.normalizedGap (n i)) atTop (𝓝 0) := by
  apply zero_subsequence_of_small_conductor_SW
  exact maximalSW_iff_components.mpr ⟨quantitativePNT, hSW⟩

#print axioms eventually_contourLeft_ge_fixed
#print axioms eventually_contourRight_le_three_halves
#print axioms zetaContourControl
#print axioms quantitativePNT
#print axioms small_gap_of_nonprincipal_SW
#print axioms zero_subsequence_of_nonprincipal_SW
end GPY.ZetaContourControl
