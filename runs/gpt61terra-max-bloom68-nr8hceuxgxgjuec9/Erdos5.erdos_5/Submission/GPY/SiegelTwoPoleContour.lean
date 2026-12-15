import Submission.GPY.ContourShift
import Submission.GPY.SiegelArithmeticInversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# A two-pole smoothed contour shift

This file proves an abstract residue formula for `G(z)/(z(z-α))`.  The two
poles are removed using analytic divided differences; the finite rectangle
shift uses the verified Cauchy--Goursat theorem.  Integrability and the
vanishing of horizontal edges are explicit hypotheses, not axioms.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelTwoPoleContour
open GPY.ContourShift GPY.ArithmeticPerron GPY.PerronKernel

/-- A half-plane containing the relevant two poles and both contour lines. -/
def contourDomain : Set ℂ := {z : ℂ | -(1 / 2 : ℝ) < z.re}

/-- The meromorphic integrand before its two pole terms are removed. -/
noncomputable def twoPoleIntegrand (G : ℂ → ℂ) (α : ℝ) (z : ℂ) : ℂ :=
  G z / (z * (z - (α : ℂ)))

/-- Residue at the positive pole. -/
noncomputable def residueAtAlpha (G : ℂ → ℂ) (α : ℝ) : ℂ := G (α : ℂ) / (α : ℂ)

/-- Residue at the origin. -/
noncomputable def residueAtZero (G : ℂ → ℂ) (α : ℝ) : ℂ := -G 0 / (α : ℂ)

/-- Removing both simple poles by analytic divided differences. -/
noncomputable def twoPoleRegularizer (G : ℂ → ℂ) (α : ℝ) (z : ℂ) : ℂ :=
  (α : ℂ)⁻¹ * (dslope G (α : ℂ) z - dslope G 0 z)

/-- The chosen half-plane is open. -/
theorem isOpen_contourDomain : IsOpen contourDomain :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The divided-difference regularizer is holomorphic on the half-plane. -/
theorem differentiableOn_twoPoleRegularizer (G : ℂ → ℂ) (α : ℝ) (hα : 0 < α)
    (hG : DifferentiableOn ℂ G contourDomain) :
    DifferentiableOn ℂ (twoPoleRegularizer G α) contourDomain := by
  have hαmem : (α : ℂ) ∈ contourDomain := by simp [contourDomain]; linarith
  have h0mem : (0 : ℂ) ∈ contourDomain := by norm_num [contourDomain]
  have hαdiff := (Complex.differentiableOn_dslope (isOpen_contourDomain.mem_nhds hαmem)).2 hG
  have h0diff := (Complex.differentiableOn_dslope (isOpen_contourDomain.mem_nhds h0mem)).2 hG
  exact (hαdiff.sub h0diff).const_mul _

/-- Away from the poles, the regularizer plus its two residues is the
original integrand. -/
theorem twoPoleIntegrand_eq_regularizer (G : ℂ → ℂ) (α : ℝ) (hα : α ≠ 0)
    (z : ℂ) (hz : z ≠ 0) (hzα : z ≠ (α : ℂ)) :
    twoPoleIntegrand G α z = twoPoleRegularizer G α z +
      residueAtAlpha G α / (z - (α : ℂ)) + residueAtZero G α / z := by
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hzα' : z - (α : ℂ) ≠ 0 := sub_ne_zero.mpr hzα
  unfold twoPoleIntegrand twoPoleRegularizer residueAtAlpha residueAtZero
  rw [dslope_of_ne G hzα, dslope_of_ne G hz, slope_def_field, slope_def_field]
  simp only [sub_zero]
  field_simp
  <;> ring

/-- The regularizer is continuous on any vertical line inside the domain. -/
theorem continuous_regularizer_vertical (G : ℂ → ℂ) (α d : ℝ) (hα : 0 < α)
    (hd : -(1 / 2 : ℝ) < d) (hG : DifferentiableOn ℂ G contourDomain) :
    Continuous (fun t : ℝ => twoPoleRegularizer G α (verticalLine d t)) := by
  have hreg := differentiableOn_twoPoleRegularizer G α hα hG
  apply continuous_iff_continuousAt.mpr
  intro t
  have hmem : verticalLine d t ∈ contourDomain := by simpa [contourDomain, verticalLine_re] using hd
  exact ((hreg.differentiableAt (isOpen_contourDomain.mem_nhds hmem)).continuousAt.comp
    (continuous_verticalLine d).continuousAt)

/-- The normalized integral of a pole on a vertical line is the scalar
Perron kernel at `1`. -/
theorem vertical_pole_integral (a d H : ℝ) (hda : d ≠ a) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ in (-H)..H, (verticalLine d t - (a : ℂ))⁻¹) =
      truncatedPerronKernel 1 (d - a) H := by
  unfold truncatedPerronKernel
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [perronIntegrand_one]
  simp only [verticalLine, Complex.ofReal_sub]
  congr 1
  ring

/-- On a vertical line avoiding the poles, decompose the finite integral
into the regularizer and its two scalar Perron contributions. -/
theorem vertical_integral_decompose (G : ℂ → ℂ) (α d H : ℝ)
    (hα : 0 < α) (hd : -(1 / 2 : ℝ) < d) (hd0 : d ≠ 0) (hdα : d ≠ α)
    (hG : DifferentiableOn ℂ G contourDomain) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ in (-H)..H, twoPoleIntegrand G α (verticalLine d t)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ in (-H)..H, twoPoleRegularizer G α (verticalLine d t)) +
      residueAtAlpha G α * truncatedPerronKernel 1 (d - α) H +
      residueAtZero G α * truncatedPerronKernel 1 d H := by
  let A := residueAtAlpha G α
  let B := residueAtZero G α
  have hR : IntervalIntegrable
      (fun t : ℝ => twoPoleRegularizer G α (verticalLine d t)) volume (-H) H :=
    (continuous_regularizer_vertical G α d hα hd hG).intervalIntegrable (-H) H
  have hPα := intervalIntegrable_perronIntegrand (by norm_num : (1 : ℝ) ≠ 0)
    (sub_ne_zero.mpr hdα) (-H) H
  have hP0 := intervalIntegrable_perronIntegrand (by norm_num : (1 : ℝ) ≠ 0) hd0 (-H) H
  have heq : (∫ t : ℝ in (-H)..H, twoPoleIntegrand G α (verticalLine d t)) =
      ∫ t : ℝ in (-H)..H, twoPoleRegularizer G α (verticalLine d t) +
        A * perronIntegrand 1 (d - α) t + B * perronIntegrand 1 d t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hz : verticalLine d t ≠ 0 := by
      intro h
      have hh := congrArg Complex.re h
      simp only [verticalLine_re, Complex.zero_re] at hh
      exact hd0 hh
    have hzα : verticalLine d t ≠ (α : ℂ) := by
      intro h
      have hh := congrArg Complex.re h
      simp only [verticalLine_re, Complex.ofReal_re] at hh
      exact hdα hh
    dsimp only
    rw [twoPoleIntegrand_eq_regularizer G α hα.ne' _ hz hzα]
    have hline : verticalLine d t - (α : ℂ) = verticalLine (d - α) t := by
      simp only [verticalLine, Complex.ofReal_sub]
      ring
    simp only [perronIntegrand_one, div_eq_mul_inv, A, B]
    change twoPoleRegularizer G α (verticalLine d t) +
      residueAtAlpha G α * (verticalLine d t - (α : ℂ))⁻¹ +
      residueAtZero G α * (verticalLine d t)⁻¹ =
      twoPoleRegularizer G α (verticalLine d t) +
      residueAtAlpha G α * (verticalLine (d - α) t)⁻¹ +
      residueAtZero G α * (verticalLine d t)⁻¹
    rw [← hline]
  rw [heq, intervalIntegral.integral_add (hR.add (hPα.const_mul A)) (hP0.const_mul B),
    intervalIntegral.integral_add hR (hPα.const_mul A),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold truncatedPerronKernel
  dsimp [A, B]
  ring

/-- At a negative real line, the Perron kernel at the endpoint tends to
`-1/2`. -/
theorem tendsto_perron_one_negative (d : ℝ) (hd : d < 0) :
    Tendsto (truncatedPerronKernel 1 d) atTop (𝓝 (-(1 / 2 : ℂ))) := by
  have hpos : 0 < -d := by linarith
  have hlim := (tendsto_truncatedPerronKernel_one hpos).neg
  have heq (H : ℝ) : truncatedPerronKernel 1 d H = -truncatedPerronKernel 1 (-d) H := by
    rw [truncatedPerronKernel_one hd.ne, truncatedPerronKernel_one hpos.ne']
    rw [div_neg, Real.arctan_neg]
    push_cast
    ring
  exact hlim.congr' (Filter.Eventually.of_forall (fun H => (heq H).symm))

/-- An abstract two-pole residue formula.  The only analytic side conditions
are absolute integrability of the original integrand on the two vertical
lines and decay of the horizontal integrals of the holomorphic regularizer. -/
theorem twoPole_integral_shift (G : ℂ → ℂ) (α b c : ℝ)
    (hα : 0 < α) (hb : -(1 / 2 : ℝ) < b) (hb0 : b < 0) (hc : α < c)
    (hG : DifferentiableOn ℂ G contourDomain)
    (hleft : Integrable (fun t : ℝ => twoPoleIntegrand G α (verticalLine b t)))
    (hright : Integrable (fun t : ℝ => twoPoleIntegrand G α (verticalLine c t)))
    (hedge : Tendsto (fun H : ℝ =>
      (∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u (-H))) -
      (∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u H))) atTop (𝓝 0)) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, twoPoleIntegrand G α (verticalLine c t)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t : ℝ, twoPoleIntegrand G α (verticalLine b t)) +
      residueAtAlpha G α + residueAtZero G α := by
  let A := residueAtAlpha G α
  let B := residueAtZero G α
  let K : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hbc : b ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hc' : -(1 / 2 : ℝ) < c := by linarith
  have hreg := differentiableOn_twoPoleRegularizer G α hα hG
  have hfinite (H : ℝ) (hH : 0 ≤ H) :
      K * (∫ t : ℝ in (-H)..H, twoPoleIntegrand G α (verticalLine c t)) =
        K * (∫ t : ℝ in (-H)..H, twoPoleIntegrand G α (verticalLine b t)) +
        A * (truncatedPerronKernel 1 (c - α) H - truncatedPerronKernel 1 (b - α) H) +
        B * (truncatedPerronKernel 1 c H - truncatedPerronKernel 1 b H) +
        K * Complex.I *
          ((∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u (-H))) -
           (∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u H))) := by
    have hrect : contourRectangle b c H ⊆ contourDomain := by
      intro z hz
      have hz' := (Complex.mem_reProdIm.mp hz).1.1
      change -(1 / 2 : ℝ) < z.re
      linarith
    have hs := verticalIntegral_shift (twoPoleRegularizer G α) b c H hbc hH
      (hreg.mono hrect)
    have hdecompc := vertical_integral_decompose G α c H hα hc' hc0.ne' (by linarith) hG
    have hdecompb := vertical_integral_decompose G α b H hα hb hb0.ne (by linarith) hG
    change K * _ = K * _ + A * _ + B * _ at hdecompc
    change K * _ = K * _ + A * _ + B * _ at hdecompb
    rw [hdecompc, hdecompb, hs]
    ring
  have htr := intervalIntegral_tendsto_integral hright
    (tendsto_neg_atTop_atBot : Tendsto (fun H : ℝ => -H) atTop atBot)
    (tendsto_id : Tendsto (fun H : ℝ => H) atTop atTop)
  have htl := intervalIntegral_tendsto_integral hleft
    (tendsto_neg_atTop_atBot : Tendsto (fun H : ℝ => -H) atTop atBot)
    (tendsto_id : Tendsto (fun H : ℝ => H) atTop atTop)
  have hka := (tendsto_truncatedPerronKernel_one (show 0 < c - α by linarith)).sub
    (tendsto_perron_one_negative (b - α) (by linarith))
  have hkb := (tendsto_truncatedPerronKernel_one hc0).sub
    (tendsto_perron_one_negative b hb0)
  have hlim := (((htl.const_mul K).add (hka.const_mul A)).add (hkb.const_mul B)).add
    (hedge.const_mul (K * Complex.I))
  have hlim' : Tendsto (fun H : ℝ =>
      K * (∫ t : ℝ in (-H)..H, twoPoleIntegrand G α (verticalLine b t)) +
        A * (truncatedPerronKernel 1 (c - α) H - truncatedPerronKernel 1 (b - α) H) +
        B * (truncatedPerronKernel 1 c H - truncatedPerronKernel 1 b H) +
        K * Complex.I *
          ((∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u (-H))) -
           (∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u H)))) atTop
      (𝓝 (K * (∫ t : ℝ, twoPoleIntegrand G α (verticalLine b t)) + A + B)) := by
    convert hlim using 1 <;> norm_num <;> ring
  have hlim'' : Tendsto (fun H : ℝ =>
      K * (∫ t : ℝ in (-H)..H, twoPoleIntegrand G α (verticalLine c t))) atTop
      (𝓝 (K * (∫ t : ℝ, twoPoleIntegrand G α (verticalLine b t)) + A + B)) := by
    apply hlim'.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with H hH
    exact (hfinite H hH).symm
  exact tendsto_nhds_unique (htr.const_mul K) hlim''

#print axioms differentiableOn_twoPoleRegularizer
#print axioms twoPoleIntegrand_eq_regularizer
#print axioms vertical_integral_decompose
#print axioms tendsto_perron_one_negative
#print axioms twoPole_integral_shift
end GPY.SiegelTwoPoleContour
