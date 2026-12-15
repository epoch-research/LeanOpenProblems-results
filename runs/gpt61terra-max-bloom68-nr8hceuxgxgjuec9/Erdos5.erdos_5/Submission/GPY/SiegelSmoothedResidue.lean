import Submission.GPY.SiegelContourEdges
import Submission.GPY.SiegelWeightedSum
import Submission.GPY.SiegelArithmeticInversion

/-!
# Smoothed character-product residue formula

Absolute inversion and the unconditional contour estimates give an exact
formula for any Dirichlet series equal to `ζ` times at most three
nonprincipal character L-functions.  With nonnegative coefficients and a
nonpositive regular value, this yields a quantitative lower bound on the
product of the `L(1)` values.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 15000000
namespace GPY.SiegelSmoothedResidue
open GPY.ArithmeticPerron GPY.SiegelTwoPoleContour GPY.SiegelSmoothing
open GPY.SiegelCharacterProduct GPY.SiegelSmoothedNumerator GPY.SiegelKernelBounds
open GPY.SiegelContourPointwise GPY.SiegelContourLines GPY.SiegelContourEdges
open GPY.SiegelWeightedSum GPY.SiegelArithmeticInversion

/-- An unconditional exact residue formula for any series with the stated
character-product identity on its half-plane of absolute convergence. -/
theorem smoothed_residue_formula {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (f : ℕ → ℂ) (hf : LSeriesSummable f (2 : ℂ))
    (hidentity : ∀ s : ℂ, 1 < s.re → LSeries f s = riemannZeta s * characterProduct χ s)
    (β x : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) (hx : 1 ≤ x) :
    weightedSum f β x =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, twoPoleIntegrand (smoothedNumerator χ β x) (1 - β)
          (verticalLine (leftLine β) t)) +
      (characterProduct χ 1 * (x : ℂ) ^ ((1 - β : ℝ) : ℂ)) /
        (((1 - β : ℝ) : ℂ) * shiftProduct (((1 - β : ℝ) : ℂ))) +
      (riemannZeta (β : ℂ) * characterProduct χ (β : ℂ)) / 40320 := by
  have hxpos : 0 < x := by linarith
  obtain ⟨hbd, hb0, hbα, hbσlo, hbσhi, hbpole, hbkernel⟩ :=
    leftLine_hypotheses β hβlo hβhi
  obtain ⟨hcd, hc0, hcα, hcσlo, hcσhi, hcpole, hckernel⟩ :=
    rightLine_hypotheses β hβlo hβhi
  have hleft := integrable_twoPole_vertical χ hχ hm β x (leftLine β) hxpos
    hbd hb0 hbα hbσlo hbσhi hbpole hbkernel
  have hright := integrable_twoPole_vertical χ hχ hm β x (rightLine β) hxpos
    hcd hc0 hcα hcσlo hcσhi hcpole hckernel
  have hα : 0 < 1 - β := by linarith
  have hbneg : leftLine β < 0 := by dsimp [leftLine]; linarith
  have hcgt : 1 - β < rightLine β := by dsimp [rightLine]; linarith
  have hcge : 1 ≤ rightLine β := by dsimp [rightLine]; linarith
  have hs : β + rightLine β = 2 := by dsimp [rightLine]; ring
  have hf' : LSeriesSummable f ((β + rightLine β : ℝ) : ℂ) := by rw [hs]; exact hf
  have hinv := arithmetic_smooth_inversion f β x (rightLine β) hxpos hcge hf'
  have hline (t : ℝ) :
      twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) (verticalLine (rightLine β) t) =
        LSeries f ((β : ℂ) + verticalLine (rightLine β) t) *
          ((x : ℂ) ^ verticalLine (rightLine β) t * smoothKernel (verticalLine (rightLine β) t)) := by
    have hzdom : verticalLine (rightLine β) t ∈ contourDomain := by
      simpa [contourDomain, verticalLine_re] using hcd
    have hz : verticalLine (rightLine β) t ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [verticalLine_re, Complex.zero_re] at h'
      exact hc0 h'
    have hzα : verticalLine (rightLine β) t ≠ ((1 - β : ℝ) : ℂ) := by
      intro h
      have h' := congrArg Complex.re h
      simp only [verticalLine_re, Complex.ofReal_re] at h'
      exact hcα h'
    have hre : 1 < ((β : ℂ) + verticalLine (rightLine β) t).re := by
      simp only [Complex.add_re, Complex.ofReal_re, verticalLine_re, hs]
      norm_num
    rw [twoPole_eq_smoothed_product χ β x _ hzdom hz hzα, hidentity _ hre]
  have hrightval : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, twoPoleIntegrand (smoothedNumerator χ β x) (1 - β)
        (verticalLine (rightLine β) t)) = weightedSum f β x := by
    rw [← hinv]
    congr 1
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hline)
  have hshift := twoPole_integral_shift (smoothedNumerator χ β x) (1 - β)
    (leftLine β) (rightLine β) hα hbd hbneg hcgt
    (differentiableOn_smoothedNumerator χ hχ β x hxpos) hleft hright
    (smoothed_regularizer_edges_tendsto_zero χ hχ hm β x hβlo hβhi hx)
  rw [hrightval, residueAtAlpha_smoothedNumerator,
    residueAtZero_smoothedNumerator χ β x (by linarith) hxpos] at hshift
  exact hshift

/-- The left-line integral is a fully explicit bounded error. -/
theorem norm_smoothed_residue_error_le {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (f : ℕ → ℂ) (hf : LSeriesSummable f (2 : ℂ))
    (hidentity : ∀ s : ℂ, 1 < s.re → LSeries f s = riemannZeta s * characterProduct χ s)
    (β x : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) (hx : 1 ≤ x) :
    ‖weightedSum f β x -
      (characterProduct χ 1 * (x : ℂ) ^ ((1 - β : ℝ) : ℂ)) /
        (((1 - β : ℝ) : ℂ) * shiftProduct (((1 - β : ℝ) : ℂ))) -
      (riemannZeta (β : ℂ) * characterProduct χ (β : ℂ)) / 40320‖ ≤
        contourConstant * (q : ℝ) ^ 6 * x ^ leftLine β / 2 := by
  obtain ⟨hbd, hb0, hbα, hbσlo, hbσhi, hbpole, hbkernel⟩ :=
    leftLine_hypotheses β hβlo hβhi
  have herr := norm_normalized_integral_twoPole_vertical_le χ hχ hm β x (leftLine β)
    (by linarith) hbd hb0 hbα hbσlo hbσhi hbpole hbkernel
  have hformula := smoothed_residue_formula χ hχ hm f hf hidentity β x hβlo hβhi hx
  have heq : weightedSum f β x -
      (characterProduct χ 1 * (x : ℂ) ^ ((1 - β : ℝ) : ℂ)) /
        (((1 - β : ℝ) : ℂ) * shiftProduct (((1 - β : ℝ) : ℂ))) -
      (riemannZeta (β : ℂ) * characterProduct χ (β : ℂ)) / 40320 =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, twoPoleIntegrand (smoothedNumerator χ β x) (1 - β)
          (verticalLine (leftLine β) t)) := by linear_combination hformula
  rw [heq]
  exact herr

/-- A simple upper bound for the residue at `1 - β`. -/
theorem norm_residueAtAlpha_le {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (β x : ℝ) (hβ : β < 1) (hx : 0 < x) :
    ‖(characterProduct χ 1 * (x : ℂ) ^ ((1 - β : ℝ) : ℂ)) /
        (((1 - β : ℝ) : ℂ) * shiftProduct (((1 - β : ℝ) : ℂ)))‖ ≤
      x ^ (1 - β) / (1 - β) * ‖characterProduct χ 1‖ := by
  have hα : 0 < 1 - β := by linarith
  have hden := one_le_norm_shiftProduct_of_nonneg (1 - β) hα.le
  have hden' : 1 - β ≤
      ‖(((1 - β : ℝ) : ℂ) * shiftProduct (((1 - β : ℝ) : ℂ)))‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
    nlinarith
  rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.ofReal_re]
  calc
    _ ≤ (‖characterProduct χ 1‖ * x ^ (1 - β)) / (1 - β) :=
      div_le_div_of_nonneg_left (by positivity) hα hden'
    _ = _ := by ring

/-- A positive Dirichlet coefficient at `1`, nonnegative remaining
coefficients, and a nonpositive regular value force a lower bound on the
residue at the pole. -/
theorem smoothed_residue_lower_bound {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) (hm : m ≤ 3)
    (f : ℕ → ℂ) (hf : LSeriesSummable f (2 : ℂ))
    (hidentity : ∀ s : ℂ, 1 < s.re → LSeries f s = riemannZeta s * characterProduct χ s)
    (hnonneg : ∀ n, 0 ≤ f n) (hone : f 1 = 1)
    (β x : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) (hx : 2 ≤ x)
    (hregular : (riemannZeta (β : ℂ) * characterProduct χ (β : ℂ)).re ≤ 0) :
    (1 / 2 : ℝ) ^ 8 / 40320 ≤
      contourConstant * (q : ℝ) ^ 6 * x ^ leftLine β / 2 +
        x ^ (1 - β) / (1 - β) * ‖characterProduct χ 1‖ := by
  let A : ℂ := (characterProduct χ 1 * (x : ℂ) ^ ((1 - β : ℝ) : ℂ)) /
    (((1 - β : ℝ) : ℂ) * shiftProduct (((1 - β : ℝ) : ℂ)))
  let B : ℂ := (riemannZeta (β : ℂ) * characterProduct χ (β : ℂ)) / 40320
  have hw := weightedSum_lower f hnonneg hone β x hx
  have herr := norm_smoothed_residue_error_le χ hχ hm f hf hidentity β x hβlo hβhi (by linarith)
  have hA := norm_residueAtAlpha_le χ β x hβhi (by linarith)
  have hB : B.re ≤ 0 := by
    dsimp [B]
    simp only [Complex.div_ofNat_re]
    exact div_nonpos_of_nonpos_of_nonneg hregular (by norm_num)
  have hreA : A.re ≤ ‖A‖ := Complex.re_le_norm _
  have hreE : (weightedSum f β x - A - B).re ≤ ‖weightedSum f β x - A - B‖ := Complex.re_le_norm _
  change ‖weightedSum f β x - A - B‖ ≤ _ at herr
  change ‖A‖ ≤ _ at hA
  simp only [Complex.sub_re] at hreE
  linarith

#print axioms smoothed_residue_formula
#print axioms norm_smoothed_residue_error_le
#print axioms norm_residueAtAlpha_le
#print axioms smoothed_residue_lower_bound
end GPY.SiegelSmoothedResidue
