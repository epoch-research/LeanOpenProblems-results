import Submission.GPY.SiegelTwoPoleContour

/-!
# Horizontal edges for the two-pole contour

A uniform `O(1/|t|)` bound for the original integrand suffices to make the
horizontal edges of the pole-subtracted holomorphic integrand vanish.  The
simple pole corrections are bounded explicitly rather than assumed away.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelHorizontalDecay
open GPY.SiegelTwoPoleContour GPY.ArithmeticPerron GPY.ContourShift

/-- Each pole denominator dominates the imaginary height. -/
theorem abs_im_le_norm_vertical_sub (u t a : ℝ) :
    |t| ≤ ‖verticalLine u t - (a : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (verticalLine u t - (a : ℂ))
  simpa [verticalLine] using h

/-- The holomorphic regularizer inherits a uniform reciprocal-height bound
from the original integrand. -/
theorem norm_regularizer_high_le (G : ℂ → ℂ) (α u t K : ℝ)
    (hα : α ≠ 0) (ht : 1 ≤ |t|) (hK : 0 ≤ K)
    (hF : ‖twoPoleIntegrand G α (verticalLine u t)‖ ≤ K / |t|) :
    ‖twoPoleRegularizer G α (verticalLine u t)‖ ≤
      (K + ‖residueAtAlpha G α‖ + ‖residueAtZero G α‖) / |t| := by
  have htpos : 0 < |t| := by linarith
  have hzα' := abs_im_le_norm_vertical_sub u t α
  have hz0' := abs_im_le_norm_vertical_sub u t 0
  have hzα : verticalLine u t ≠ (α : ℂ) := by
    intro h
    rw [h, sub_self, norm_zero] at hzα'
    linarith
  have hz : verticalLine u t ≠ 0 := by
    intro h
    simp only [h, Complex.ofReal_zero, sub_zero, norm_zero] at hz0'
    linarith
  have heq := twoPoleIntegrand_eq_regularizer G α hα (verticalLine u t) hz hzα
  have hreg : twoPoleRegularizer G α (verticalLine u t) =
      twoPoleIntegrand G α (verticalLine u t) -
        residueAtAlpha G α / (verticalLine u t - (α : ℂ)) -
        residueAtZero G α / verticalLine u t := by
    linear_combination -heq
  have hA : ‖residueAtAlpha G α / (verticalLine u t - (α : ℂ))‖ ≤
      ‖residueAtAlpha G α‖ / |t| := by
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) htpos hzα'
  have hB : ‖residueAtZero G α / verticalLine u t‖ ≤
      ‖residueAtZero G α‖ / |t| := by
    rw [norm_div]
    apply div_le_div_of_nonneg_left (norm_nonneg _) htpos
    simpa using hz0'
  rw [hreg]
  calc
    _ ≤ ‖twoPoleIntegrand G α (verticalLine u t)‖ +
        ‖residueAtAlpha G α / (verticalLine u t - (α : ℂ))‖ +
        ‖residueAtZero G α / verticalLine u t‖ := by
          exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ K / |t| + ‖residueAtAlpha G α‖ / |t| +
        ‖residueAtZero G α‖ / |t| := by linarith
    _ = _ := by ring

/-- A uniform reciprocal-height bound makes either horizontal integral of
the regularizer tend to zero. -/
theorem regularizer_edge_tendsto_zero (G : ℂ → ℂ) (α b c K : ℝ)
    (hα : α ≠ 0) (hbc : b ≤ c) (hK : 0 ≤ K)
    (hF : ∀ u ∈ Set.Icc b c, ∀ t : ℝ, 1 ≤ |t| →
      ‖twoPoleIntegrand G α (verticalLine u t)‖ ≤ K / |t|)
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun H : ℝ =>
      ∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u (sgn * H)))
        atTop (𝓝 0) := by
  let A : ℝ := K + ‖residueAtAlpha G α‖ + ‖residueAtZero G α‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (show ∀ᶠ H : ℝ in atTop, ‖∫ u : ℝ in b..c,
        twoPoleRegularizer G α (verticalLine u (sgn * H))‖ ≤ A * (c - b) / H from ?_)
    ((tendsto_id : Tendsto (fun H : ℝ => H) atTop atTop).const_div_atTop (A * (c - b)))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with H hH
  have hHpos : 0 < H := by linarith
  have ht : |sgn * H| = H := by rw [abs_mul, hsgn, one_mul, abs_of_pos hHpos]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := b) (b := c) (C := A / H)
    (f := fun u : ℝ => twoPoleRegularizer G α (verticalLine u (sgn * H))) (by
      intro u hu
      have hu' : u ∈ Set.Icc b c := by
        have hu'' : u ∈ Set.Ioc b c := by simpa [Set.uIoc_of_le hbc] using hu
        exact ⟨hu''.1.le, hu''.2⟩
      have h := norm_regularizer_high_le G α u (sgn * H) K hα (by rw [ht]; exact hH) hK
        (hF u hu' (sgn * H) (by rw [ht]; exact hH))
      simpa only [ht] using h)
  rw [abs_of_nonneg (sub_nonneg.mpr hbc)] at hbd
  calc
    _ ≤ A / H * (c - b) := hbd
    _ = _ := by ring

/-- The combined bottom-minus-top edge tends to zero under the same
pointwise bound. -/
theorem regularizer_edges_tendsto_zero (G : ℂ → ℂ) (α b c K : ℝ)
    (hα : α ≠ 0) (hbc : b ≤ c) (hK : 0 ≤ K)
    (hF : ∀ u ∈ Set.Icc b c, ∀ t : ℝ, 1 ≤ |t| →
      ‖twoPoleIntegrand G α (verticalLine u t)‖ ≤ K / |t|) :
    Tendsto (fun H : ℝ =>
      (∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u (-H))) -
      (∫ u : ℝ in b..c, twoPoleRegularizer G α (verticalLine u H))) atTop (𝓝 0) := by
  have hminus := regularizer_edge_tendsto_zero G α b c K hα hbc hK hF (-1) (by norm_num)
  have hplus := regularizer_edge_tendsto_zero G α b c K hα hbc hK hF 1 (by norm_num)
  simpa using hminus.sub hplus

#print axioms abs_im_le_norm_vertical_sub
#print axioms norm_regularizer_high_le
#print axioms regularizer_edge_tendsto_zero
#print axioms regularizer_edges_tendsto_zero
end GPY.SiegelHorizontalDecay
