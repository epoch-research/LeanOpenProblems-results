import Submission.GPY.SiegelContourLines
import Submission.GPY.SiegelHorizontalDecay

/-!
# Vanishing horizontal edges for character products

The explicit linear-height bounds and ninth-order kernel prove the horizontal
edge condition needed for the two-pole contour shift.  This uses no
zero-free-region or prime-distribution hypothesis.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelContourEdges
open GPY.ArithmeticPerron GPY.SiegelTwoPoleContour GPY.SiegelSmoothing
open GPY.SiegelCharacterProduct GPY.SiegelSmoothedNumerator GPY.SiegelKernelBounds
open GPY.SiegelContourPointwise GPY.SiegelContourLines GPY.SiegelHorizontalDecay

/-- Uniform reciprocal-height control on both horizontal edges. -/
theorem norm_twoPole_horizontal_le {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (β x : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) (hx : 1 ≤ x)
    (u t : ℝ) (hu : u ∈ Set.Icc (leftLine β) (rightLine β)) (ht : 1 ≤ |t|) :
    ‖twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) (verticalLine u t)‖ ≤
      (contourConstant * (q : ℝ) ^ 6 * x ^ rightLine β) / |t| := by
  have hxpos : 0 < x := by linarith
  have htpos : 0 < |t| := by linarith
  have hdom : verticalLine u t ∈ contourDomain := by
    have hb := (leftLine_hypotheses β hβlo hβhi).1
    change -(1 / 2 : ℝ) < (verticalLine u t).re
    rw [verticalLine_re]
    linarith [hu.1]
  have him : (verticalLine u t).im = t := by simp [verticalLine]
  have hz : verticalLine u t ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp only [him, Complex.zero_im] at h'
    rw [h', abs_zero] at ht
    norm_num at ht
  have hzα : verticalLine u t ≠ ((1 - β : ℝ) : ℂ) := by
    intro h
    have h' := congrArg Complex.im h
    simp only [him, Complex.ofReal_im] at h'
    rw [h', abs_zero] at ht
    norm_num at ht
  have hslo : 3 / 4 ≤ ((β : ℂ) + verticalLine u t).re := by
    simp only [Complex.add_re, Complex.ofReal_re, verticalLine_re]
    have h := hu.1
    dsimp [leftLine] at h
    linarith
  have hshi : ((β : ℂ) + verticalLine u t).re ≤ 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, verticalLine_re]
    have h := hu.2
    dsimp [rightLine] at h
    linarith
  have hdist : (1 / 4 : ℝ) ≤ ‖(β : ℂ) + verticalLine u t - 1‖ := by
    have h := Complex.abs_im_le_norm ((β : ℂ) + verticalLine u t - 1)
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, him,
      Complex.one_im, zero_add, sub_zero] at h
    linarith
  have hkernel : ‖smoothKernel (verticalLine u t)‖ ≤
      16 ^ (9 : ℕ) / (1 + |(verticalLine u t).im|) ^ 9 := by
    rw [him]
    calc
      _ ≤ 2 ^ (9 : ℕ) / (1 + |t|) ^ 9 := by
        simpa [him] using norm_smoothKernel_high (verticalLine u t) (by simpa [him] using ht)
      _ ≤ 16 ^ (9 : ℕ) / (1 + |t|) ^ 9 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        norm_num
  have hpoint := norm_twoPole_le_cauchy χ hχ hm β x hxpos (verticalLine u t)
    hdom hz hzα hslo hshi hdist hkernel
  have hxpow : x ^ u ≤ x ^ rightLine β := Real.rpow_le_rpow_of_exponent_le hx hu.2
  have hdecay := cauchy_le_inv_abs t htpos
  have hc : 0 ≤ contourConstant * (q : ℝ) ^ 6 :=
    mul_nonneg contourConstant_pos.le (by positivity)
  have hxpow0 : 0 ≤ x ^ u := Real.rpow_nonneg hxpos.le _
  have hright0 : 0 ≤ x ^ rightLine β := Real.rpow_nonneg hxpos.le _
  have hpowbd : contourConstant * (q : ℝ) ^ 6 * x ^ u ≤
      contourConstant * (q : ℝ) ^ 6 * x ^ rightLine β :=
    mul_le_mul_of_nonneg_left hxpow hc
  simp only [verticalLine_re, him] at hpoint
  calc
    _ ≤ contourConstant * (q : ℝ) ^ 6 * x ^ u * (1 + t ^ 2)⁻¹ := hpoint
    _ ≤ contourConstant * (q : ℝ) ^ 6 * x ^ rightLine β * |t|⁻¹ :=
      mul_le_mul hpowbd hdecay (inv_nonneg.mpr (by positivity)) (mul_nonneg hc hright0)
    _ = _ := by ring

/-- Both horizontal contributions of the holomorphic regularizer vanish. -/
theorem smoothed_regularizer_edges_tendsto_zero {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (β x : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) (hx : 1 ≤ x) :
    Tendsto (fun H : ℝ =>
      (∫ u : ℝ in leftLine β..rightLine β,
        twoPoleRegularizer (smoothedNumerator χ β x) (1 - β) (verticalLine u (-H))) -
      (∫ u : ℝ in leftLine β..rightLine β,
        twoPoleRegularizer (smoothedNumerator χ β x) (1 - β) (verticalLine u H)))
      atTop (𝓝 0) := by
  have hα : 1 - β ≠ 0 := by linarith
  have hbc : leftLine β ≤ rightLine β := by dsimp [leftLine, rightLine]; linarith
  have hK : 0 ≤ contourConstant * (q : ℝ) ^ 6 * x ^ rightLine β :=
    mul_nonneg (mul_nonneg contourConstant_pos.le (by positivity)) (Real.rpow_nonneg (by linarith) _)
  exact regularizer_edges_tendsto_zero (smoothedNumerator χ β x) (1 - β)
    (leftLine β) (rightLine β) _ hα hbc hK
    (fun u hu t ht => norm_twoPole_horizontal_le χ hχ hm β x hβlo hβhi hx u t hu ht)

#print axioms norm_twoPole_horizontal_le
#print axioms smoothed_regularizer_edges_tendsto_zero
end GPY.SiegelContourEdges
