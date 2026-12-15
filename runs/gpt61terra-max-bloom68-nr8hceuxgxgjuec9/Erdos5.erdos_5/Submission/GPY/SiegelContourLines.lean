import Submission.GPY.SiegelContourPointwise
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Absolute vertical contour bounds

For a fixed strip line away from both poles, the positive-smoothed character
product is absolutely integrable.  Its normalized integral is bounded by an
explicit constant times `q^6 x^d`.  The two lines needed for the Siegel
argument satisfy these hypotheses unconditionally.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 15000000
namespace GPY.SiegelContourLines
open GPY.ArithmeticPerron GPY.SiegelTwoPoleContour GPY.SiegelSmoothing
open GPY.SiegelCharacterProduct GPY.SiegelSmoothedNumerator GPY.SiegelKernelBounds
open GPY.SiegelContourPointwise

/-- The left and right lines correspond respectively to `Re s = 3/4` and
`Re s = 2`. -/
noncomputable def leftLine (β : ℝ) : ℝ := 3 / 4 - β
noncomputable def rightLine (β : ℝ) : ℝ := 2 - β

/-- The original integrand is continuous on any pole-avoiding vertical line
inside the domain. -/
theorem continuous_twoPole_vertical (G : ℂ → ℂ) (α d : ℝ)
    (hd : -(1 / 2 : ℝ) < d) (hd0 : d ≠ 0) (hdα : d ≠ α)
    (hG : DifferentiableOn ℂ G contourDomain) :
    Continuous (fun t : ℝ => twoPoleIntegrand G α (verticalLine d t)) := by
  have hnum : Continuous (fun t : ℝ => G (verticalLine d t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hmem : verticalLine d t ∈ contourDomain := by simpa [contourDomain, verticalLine_re] using hd
    exact ((hG.differentiableAt (isOpen_contourDomain.mem_nhds hmem)).continuousAt.comp
      (continuous_verticalLine d).continuousAt)
  have hden : Continuous (fun t : ℝ => verticalLine d t * (verticalLine d t - (α : ℂ))) :=
    (continuous_verticalLine d).mul ((continuous_verticalLine d).sub continuous_const)
  unfold twoPoleIntegrand
  apply hnum.div₀ hden
  intro t
  apply mul_ne_zero
  · intro h
    have h' := congrArg Complex.re h
    simp only [verticalLine_re, Complex.zero_re] at h'
    exact hd0 h'
  · apply sub_ne_zero.mpr
    intro h
    have h' := congrArg Complex.re h
    simp only [verticalLine_re, Complex.ofReal_re] at h'
    exact hdα h'

/-- A fixed-line pointwise bound with an integrable Cauchy majorant. -/
theorem norm_twoPole_vertical_le {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (β x d : ℝ) (hx : 0 < x)
    (hd : -(1 / 2 : ℝ) < d) (hd0 : d ≠ 0) (hdα : d ≠ 1 - β)
    (hslo : 3 / 4 ≤ β + d) (hshi : β + d ≤ 2)
    (hpole : (1 / 4 : ℝ) ≤ |β + d - 1|)
    (hkernel : ∀ t : ℝ, ‖smoothKernel (verticalLine d t)‖ ≤
      16 ^ (9 : ℕ) / (1 + |t|) ^ 9) (t : ℝ) :
    ‖twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) (verticalLine d t)‖ ≤
      contourConstant * (q : ℝ) ^ 6 * x ^ d * (1 + t ^ 2)⁻¹ := by
  have hdom : verticalLine d t ∈ contourDomain := by simpa [contourDomain, verticalLine_re] using hd
  have hz : verticalLine d t ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [verticalLine_re, Complex.zero_re] at h'
    exact hd0 h'
  have hzα : verticalLine d t ≠ ((1 - β : ℝ) : ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp only [verticalLine_re, Complex.ofReal_re] at h'
    exact hdα h'
  have hσ : ((β : ℂ) + verticalLine d t).re = β + d := by simp [verticalLine_re]
  have him : (verticalLine d t).im = t := by simp [verticalLine]
  have hdist : (1 / 4 : ℝ) ≤ ‖(β : ℂ) + verticalLine d t - 1‖ := by
    have h := Complex.abs_re_le_norm ((β : ℂ) + verticalLine d t - 1)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, verticalLine_re,
      Complex.one_re] at h
    exact hpole.trans h
  have h := norm_twoPole_le_cauchy χ hχ hm β x hx (verticalLine d t) hdom hz hzα
    (by rw [hσ]; exact hslo) (by rw [hσ]; exact hshi) hdist (by simpa [him] using hkernel t)
  simpa [verticalLine_re, him] using h

/-- The same vertical line is absolutely integrable. -/
theorem integrable_twoPole_vertical {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (β x d : ℝ) (hx : 0 < x)
    (hd : -(1 / 2 : ℝ) < d) (hd0 : d ≠ 0) (hdα : d ≠ 1 - β)
    (hslo : 3 / 4 ≤ β + d) (hshi : β + d ≤ 2)
    (hpole : (1 / 4 : ℝ) ≤ |β + d - 1|)
    (hkernel : ∀ t : ℝ, ‖smoothKernel (verticalLine d t)‖ ≤
      16 ^ (9 : ℕ) / (1 + |t|) ^ 9) :
    Integrable (fun t : ℝ =>
      twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) (verticalLine d t)) := by
  let A : ℝ := contourConstant * (q : ℝ) ^ 6 * x ^ d
  have hmajor : Integrable (fun t : ℝ => A * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul A
  have hcont := continuous_twoPole_vertical (smoothedNumerator χ β x) (1 - β) d hd hd0 hdα
    (differentiableOn_smoothedNumerator χ hχ β x hx)
  refine hmajor.mono' hcont.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall
    (norm_twoPole_vertical_le χ hχ hm β x d hx hd hd0 hdα hslo hshi hpole hkernel)

/-- The normalized whole-line integral is bounded by half the Cauchy
majorant constant (because its integral is `π`). -/
theorem norm_normalized_integral_twoPole_vertical_le {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (β x d : ℝ) (hx : 0 < x)
    (hd : -(1 / 2 : ℝ) < d) (hd0 : d ≠ 0) (hdα : d ≠ 1 - β)
    (hslo : 3 / 4 ≤ β + d) (hshi : β + d ≤ 2)
    (hpole : (1 / 4 : ℝ) ≤ |β + d - 1|)
    (hkernel : ∀ t : ℝ, ‖smoothKernel (verticalLine d t)‖ ≤
      16 ^ (9 : ℕ) / (1 + |t|) ^ 9) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) (verticalLine d t))‖ ≤
        (contourConstant * (q : ℝ) ^ 6 * x ^ d) / 2 := by
  let F : ℝ → ℂ := fun t =>
    twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) (verticalLine d t)
  let A : ℝ := contourConstant * (q : ℝ) ^ 6 * x ^ d
  have hA : 0 ≤ A := by dsimp [A]; exact mul_nonneg (mul_nonneg contourConstant_pos.le (by positivity)) (Real.rpow_nonneg hx.le _)
  have hF : Integrable F :=
    integrable_twoPole_vertical χ hχ hm β x d hx hd hd0 hdα hslo hshi hpole hkernel
  have hmajor : Integrable (fun t : ℝ => A * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul A
  have hint : (∫ t : ℝ, ‖F t‖) ≤ A * Real.pi := by
    calc
      _ ≤ ∫ t : ℝ, A * (1 + t ^ 2)⁻¹ := integral_mono hF.norm hmajor
        (norm_twoPole_vertical_le χ hχ hm β x d hx hd hd0 hdα hslo hshi hpole hkernel)
      _ = A * Real.pi := by rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
  have hn : ‖∫ t : ℝ, F t‖ ≤ ∫ t : ℝ, ‖F t‖ := norm_integral_le_integral_norm F
  have hpi : 0 < Real.pi := Real.pi_pos
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, F t)‖ ≤ A / 2
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (A * Real.pi) :=
      mul_le_mul_of_nonneg_left (hn.trans hint) (inv_nonneg.mpr (by positivity))
    _ = A / 2 := by field_simp

/-- The left line satisfies all the uniform kernel and strip hypotheses. -/
theorem leftLine_hypotheses (β : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) :
    -(1 / 2 : ℝ) < leftLine β ∧ leftLine β ≠ 0 ∧ leftLine β ≠ 1 - β ∧
      3 / 4 ≤ β + leftLine β ∧ β + leftLine β ≤ 2 ∧
      (1 / 4 : ℝ) ≤ |β + leftLine β - 1| ∧
      (∀ t : ℝ, ‖smoothKernel (verticalLine (leftLine β) t)‖ ≤
        16 ^ (9 : ℕ) / (1 + |t|) ^ 9) := by
  have hlo : -(1 / 4 : ℝ) ≤ leftLine β := by dsimp [leftLine]; linarith
  have hhi : leftLine β ≤ -(1 / 8 : ℝ) := by dsimp [leftLine]; linarith
  refine ⟨by linarith, by linarith, by dsimp [leftLine]; linarith,
    by dsimp [leftLine]; linarith, by dsimp [leftLine]; linarith, ?_, ?_⟩
  · have he : β + leftLine β - 1 = -(1 / 4 : ℝ) := by dsimp [leftLine]; ring
    rw [he]
    norm_num
  · exact fun t => norm_smoothKernel_left (leftLine β) t hlo hhi

/-- The right line satisfies all the uniform kernel and strip hypotheses. -/
theorem rightLine_hypotheses (β : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) :
    -(1 / 2 : ℝ) < rightLine β ∧ rightLine β ≠ 0 ∧ rightLine β ≠ 1 - β ∧
      3 / 4 ≤ β + rightLine β ∧ β + rightLine β ≤ 2 ∧
      (1 / 4 : ℝ) ≤ |β + rightLine β - 1| ∧
      (∀ t : ℝ, ‖smoothKernel (verticalLine (rightLine β) t)‖ ≤
        16 ^ (9 : ℕ) / (1 + |t|) ^ 9) := by
  have hc : 1 ≤ rightLine β := by dsimp [rightLine]; linarith
  refine ⟨by linarith, by linarith, by dsimp [rightLine]; linarith,
    by dsimp [rightLine]; linarith, by dsimp [rightLine]; linarith, ?_, ?_⟩
  · have he : β + rightLine β - 1 = (1 : ℝ) := by dsimp [rightLine]; ring
    rw [he]
    norm_num
  · intro t
    calc
      _ ≤ 2 ^ (9 : ℕ) / (1 + |t|) ^ 9 := norm_smoothKernel_right (rightLine β) t hc
      _ ≤ 16 ^ (9 : ℕ) / (1 + |t|) ^ 9 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        norm_num

#print axioms continuous_twoPole_vertical
#print axioms norm_twoPole_vertical_le
#print axioms integrable_twoPole_vertical
#print axioms norm_normalized_integral_twoPole_vertical_le
#print axioms leftLine_hypotheses
#print axioms rightLine_hypotheses
end GPY.SiegelContourLines
