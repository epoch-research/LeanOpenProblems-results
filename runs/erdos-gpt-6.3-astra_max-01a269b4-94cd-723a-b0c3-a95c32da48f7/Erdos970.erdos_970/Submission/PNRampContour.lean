import Submission.PNDef

/-!
# Bounds for a truncated vertical integral

Truncate a quadratically decaying integrand, then bound the finite vertical
integral by the other three sides of a rectangle via Cauchy–Goursat.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN.RampContour
open MeasureTheory Real Set

lemma line_re (c t : ℝ) : (Line c t).re = c := by simp [Line]
lemma line_im (c t : ℝ) : (Line c t).im = t := by simp [Line]

private lemma norm_tail {g : ℝ → ℂ} {B H : ℝ} (hH : 0 < H)
    (hg : ∀ t : ℝ, H < t → ‖g t‖ ≤ B / t ^ 2) :
    ‖∫ t in Ioi H, g t‖ ≤ B / H := by
  calc
    _ ≤ ∫ t in Ioi H, B * t ^ (-2 : ℝ) := by
      refine norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hH).const_mul B) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [rpow_neg (hH.trans (mem_Ioi.mp ht)).le, rpow_two, ← div_eq_mul_inv]
      exact hg t ht
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hH,
        show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
      ring

/-- Both omitted tails of the vertical integral have size at most `B / H`. -/
lemma norm_full_line {g : ℝ → ℂ} {B H : ℝ} (hH : 0 < H) (hB : 0 ≤ B)
    (hg : ∀ t : ℝ, H < |t| → ‖g t‖ ≤ B / t ^ 2) :
    ‖∫ t, g t‖ ≤ ‖∫ t in -H..H, g t‖ + 2 * (B / H) := by
  by_cases hi : Integrable g
  · have h : -H ≤ H := by linarith
    have hd : Disjoint (Iic (-H)) (Ioi H) := by
      refine disjoint_left.mpr fun t ht ht' ↦ ?_
      exact (not_le.mpr (mem_Ioi.mp ht')) ((mem_Iic.mp ht).trans h)
    rw [intervalIntegral.integral_of_le h,
      ← integral_add_compl (s := Ioc (-H) H) measurableSet_Ioc hi, compl_Ioc,
      setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn,
      ← integral_comp_neg_Ioi H g]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [two_mul]
    refine (norm_add_le _ _).trans (add_le_add (norm_tail hH ?_) (norm_tail hH ?_))
    · intro t ht
      simpa only [neg_sq] using hg (-t) (by rw [abs_neg, abs_of_pos (hH.trans ht)]; exact ht)
    · intro t ht
      exact hg t (ht.trans_le (le_abs_self t))
  · rw [integral_undef hi, norm_zero]
    positivity

private lemma norm_of_boundary_zero {b u r l : ℂ}
    (h : b - u + Complex.I • r - Complex.I • l = 0) :
    ‖r‖ ≤ ‖l‖ + (‖b‖ + ‖u‖) := by
  have hr : Complex.I • r = Complex.I • l - (b - u) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact sub_eq_zero.mp h
  calc
    _ = ‖Complex.I • r‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    _ = ‖Complex.I • l - (b - u)‖ := by rw [hr]
    _ ≤ ‖Complex.I • l‖ + ‖b - u‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact add_le_add le_rfl (norm_sub_le b u)

/-- Move the right vertical segment to the left one, with a bound `Y`
for the integrand on each horizontal side and `Z` on the left. -/
lemma norm_rectangle {f : ℂ → ℂ} {L R H Y Z : ℝ} (hlr : L ≤ R) (hH : 0 < H)
    (hd : ∀ z : ℂ, z.re ∈ Icc L R → |z.im| ≤ H → DifferentiableAt ℂ f z)
    (hl : ∀ t : ℝ, |t| ≤ H → ‖f (Line L t)‖ ≤ Z)
    (hh : ∀ σ ∈ Icc L R, ∀ t : ℝ, |t| = H → ‖f (Line σ t)‖ ≤ Y) :
    ‖∫ t in -H..H, f (Line R t)‖ ≤ Z * (2 * H) + 2 * (Y * (R - L)) := by
  have h : -H ≤ H := by linarith
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f (Line L (-H)) (Line R H) (by
      intro z hz
      rw [Complex.mem_reProdIm, line_re, line_re, line_im, line_im,
        uIcc_of_le hlr, uIcc_of_le h] at hz
      exact (hd z hz.1 (abs_le.mpr hz.2)).differentiableWithinAt)
  simp only [line_re, line_im] at hc
  have hhor (t : ℝ) (ht : |t| = H) :
      ‖∫ σ in L..R, f (Line σ t)‖ ≤ Y * (R - L) := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hlr)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_
    rw [uIoc_of_le hlr] at hσ
    exact hh σ ⟨hσ.1.le, hσ.2⟩ t ht
  refine (norm_of_boundary_zero hc).trans (add_le_add ?_ ?_)
  · rw [show 2 * H = |H - -H| by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le h] at ht
    exact hl t (abs_le.mpr ⟨ht.1.le, ht.2⟩)
  · rw [two_mul]
    exact add_le_add (hhor (-H) (by rw [abs_neg, abs_of_pos hH])) (hhor H (abs_of_pos hH))

end E970.PN.RampContour
