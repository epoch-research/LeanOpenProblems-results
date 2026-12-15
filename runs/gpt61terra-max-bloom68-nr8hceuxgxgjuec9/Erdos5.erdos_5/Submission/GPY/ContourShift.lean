import Submission.GPY.CharacterPerron
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A quantitative rectangular contour shift

Cauchy--Goursat moves a finite Perron segment across a rectangle on which the
integrand is holomorphic.  We also give a simple, uniform bound in terms of
a supremum of the pole-subtracted logarithmic derivative.  This file proves
no zero-free region: analyticity and the supremum are explicit hypotheses.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.ContourShift
open GPY.ArithmeticPerron GPY.PerronKernel

/-- The closed rectangle used in the contour shift. -/
noncomputable def contourRectangle (b c H : ℝ) : Set ℂ :=
  Set.Icc b c ×ℂ Set.Icc (-H) H

/-- Reparameterized Cauchy--Goursat: shift the right vertical segment to the
left, retaining both horizontal boundary integrals. -/
theorem verticalIntegral_shift (F : ℂ → ℂ) (b c H : ℝ)
    (hbc : b ≤ c) (hH : 0 ≤ H)
    (hF : DifferentiableOn ℂ F (contourRectangle b c H)) :
    (∫ t : ℝ in (-H)..H, F (verticalLine c t)) =
      (∫ t : ℝ in (-H)..H, F (verticalLine b t)) + Complex.I *
        ((∫ u : ℝ in b..c, F (verticalLine u (-H))) -
          (∫ u : ℝ in b..c, F (verticalLine u H))) := by
  have hrect : DifferentiableOn ℂ F
      (Set.uIcc ((⟨b, -H⟩ : ℂ).re) ((⟨c, H⟩ : ℂ).re) ×ℂ
        Set.uIcc ((⟨b, -H⟩ : ℂ).im) ((⟨c, H⟩ : ℂ).im)) := by
    simpa [contourRectangle, Set.uIcc_of_le hbc, Set.uIcc_of_le (show -H ≤ H by linarith)] using hF
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (⟨b, -H⟩ : ℂ) (⟨c, H⟩ : ℂ) hrect
  simp only [smul_eq_mul] at h
  change (∫ u : ℝ in b..c, F (verticalLine u (-H))) -
      (∫ u : ℝ in b..c, F (verticalLine u H)) +
      Complex.I * (∫ t : ℝ in (-H)..H, F (verticalLine c t)) -
      Complex.I * (∫ t : ℝ in (-H)..H, F (verticalLine b t)) = 0 at h
  let bottom : ℂ := ∫ u : ℝ in b..c, F (verticalLine u (-H))
  let top : ℂ := ∫ u : ℝ in b..c, F (verticalLine u H)
  let right : ℂ := ∫ t : ℝ in (-H)..H, F (verticalLine c t)
  let left : ℂ := ∫ t : ℝ in (-H)..H, F (verticalLine b t)
  change bottom - top + Complex.I * right - Complex.I * left = 0 at h
  change right = left + Complex.I * (bottom - top)
  have heq : Complex.I * (right - left) = top - bottom := by linear_combination h
  have hi : (-Complex.I) * Complex.I = (1 : ℂ) := by simp [← pow_two, Complex.I_sq]
  have heq' : right - left = Complex.I * (bottom - top) := by
    calc
      _ = (-Complex.I) * (Complex.I * (right - left)) := by rw [← mul_assoc, hi, one_mul]
      _ = (-Complex.I) * (top - bottom) := by rw [heq]
      _ = _ := by ring
  linear_combination heq'

/-- A function times the Perron kernel before parameterizing the segment. -/
noncomputable def contourIntegrand (G : ℂ → ℂ) (x : ℝ) (s : ℂ) : ℂ :=
  G s * ((x : ℂ) ^ s / s)

theorem contourIntegrand_vertical (G : ℂ → ℂ) (x c t : ℝ) :
    contourIntegrand G x (verticalLine c t) = G (verticalLine c t) * perronIntegrand x c t := rfl

/-- Multiplication by the Perron kernel preserves holomorphy on a rectangle
whose real part is bounded away from zero. -/
theorem differentiableOn_contourIntegrand (G : ℂ → ℂ) (x b c H : ℝ)
    (hx : 0 < x) (hb : 0 < b)
    (hG : DifferentiableOn ℂ G (contourRectangle b c H)) :
    DifferentiableOn ℂ (contourIntegrand G x) (contourRectangle b c H) := by
  have hpow : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  unfold contourIntegrand
  apply hG.mul
  apply hpow.differentiableOn.div differentiableOn_id
  intro s hs
  have hs' : b ≤ s.re := (Complex.mem_reProdIm.mp hs).1.1
  change s ≠ 0
  exact Complex.ne_zero_of_re_pos (by linarith)

/-- Pointwise bound on a left vertical edge. -/
theorem norm_contourIntegrand_left_le (G : ℂ → ℂ) (x b t M : ℝ)
    (hx : 0 < x) (hb : 0 < b) (hM : 0 ≤ M)
    (hG : ‖G (verticalLine b t)‖ ≤ M) :
    ‖contourIntegrand G x (verticalLine b t)‖ ≤ M * x ^ b / b := by
  have hn : b ≤ ‖verticalLine b t‖ := by
    have h := Complex.abs_re_le_norm (verticalLine b t)
    simpa [verticalLine_re, abs_of_pos hb] using h
  rw [contourIntegrand_vertical, norm_mul]
  have hk := norm_perronIntegrand_le x b hx hb t
  calc
    _ ≤ M * (x ^ b / b) := mul_le_mul hG hk (norm_nonneg _) hM
    _ = _ := by ring

/-- Pointwise bound on a horizontal edge of height `H`. -/
theorem norm_contourIntegrand_horizontal_le (G : ℂ → ℂ) (x u c t H M : ℝ)
    (hx : 1 ≤ x) (hu : u ≤ c) (hH : 0 < H) (ht : |t| = H) (hM : 0 ≤ M)
    (hG : ‖G (verticalLine u t)‖ ≤ M) :
    ‖contourIntegrand G x (verticalLine u t)‖ ≤ M * x ^ c / H := by
  have hxp : 0 < x := by linarith
  have hn : H ≤ ‖verticalLine u t‖ := by
    have h := Complex.abs_im_le_norm (verticalLine u t)
    simpa [verticalLine, ht] using h
  have hpow : x ^ u ≤ x ^ c := Real.rpow_le_rpow_of_exponent_le hx hu
  have hk : ‖perronIntegrand x u t‖ ≤ x ^ c / H := by
    rw [perronIntegrand, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxp]
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_self, add_zero,
      zero_mul, sub_zero]
    calc
      _ ≤ x ^ u / H := div_le_div_of_nonneg_left (Real.rpow_nonneg hxp.le u) hH hn
      _ ≤ x ^ c / H := div_le_div_of_nonneg_right hpow hH.le
  rw [contourIntegrand_vertical, norm_mul]
  calc
    _ ≤ M * (x ^ c / H) := mul_le_mul hG hk (norm_nonneg _) hM
    _ = _ := by ring

/-- The shifted contour is bounded by its vertical and two horizontal edge
lengths times the corresponding supremum bounds. -/
theorem norm_verticalIntegral_le_of_rectangle (G : ℂ → ℂ) (x b c H M : ℝ)
    (hx : 1 ≤ x) (hb : 0 < b) (hbc : b ≤ c) (hH : 0 < H) (hM : 0 ≤ M)
    (hG : DifferentiableOn ℂ G (contourRectangle b c H))
    (hbound : ∀ s ∈ contourRectangle b c H, ‖G s‖ ≤ M) :
    ‖∫ t : ℝ in (-H)..H,
        G (verticalLine c t) * perronIntegrand x c t‖ ≤
      (M * x ^ b / b) * (2 * H) + 2 * ((M * x ^ c / H) * (c - b)) := by
  let F := contourIntegrand G x
  have hxpos : 0 < x := by linarith
  have hF := differentiableOn_contourIntegrand G x b c H hxpos hb hG
  have hshift := verticalIntegral_shift F b c H hbc hH.le hF
  have hleft : ‖∫ t : ℝ in (-H)..H, F (verticalLine b t)‖ ≤
      (M * x ^ b / b) * (2 * H) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := -H) (b := H) (C := M * x ^ b / b)
      (f := fun t : ℝ => F (verticalLine b t)) (by
        intro t ht
        have ht' : t ∈ Set.Ioc (-H) H := by
          simpa only [Set.uIoc_of_le (show -H ≤ H by linarith)] using ht
        have hs : verticalLine b t ∈ contourRectangle b c H := by
          simp only [contourRectangle, Complex.mem_reProdIm, Set.mem_Icc, verticalLine_re]
          have him : (verticalLine b t).im = t := by simp [verticalLine]
          rw [him]
          exact ⟨⟨le_rfl, hbc⟩, ⟨ht'.1.le, ht'.2⟩⟩
        exact norm_contourIntegrand_left_le G x b t M hxpos hb hM (hbound _ hs))
    have habs : |H - -H| = 2 * H := by
      rw [abs_of_nonneg (by linarith : 0 ≤ H - -H)]
      ring
    simpa only [habs] using h
  have hedge (t : ℝ) (ht : |t| = H) :
      ‖∫ u : ℝ in b..c, F (verticalLine u t)‖ ≤
        (M * x ^ c / H) * (c - b) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b) (b := c) (C := M * x ^ c / H)
      (f := fun u : ℝ => F (verticalLine u t)) (by
        intro u hu
        have hu' : u ∈ Set.Ioc b c := by simpa only [Set.uIoc_of_le hbc] using hu
        have hs : verticalLine u t ∈ contourRectangle b c H := by
          simp only [contourRectangle, Complex.mem_reProdIm, Set.mem_Icc, verticalLine_re]
          have him : (verticalLine u t).im = t := by simp [verticalLine]
          rw [him]
          have ht' := abs_le.mp (le_of_eq ht)
          exact ⟨⟨hu'.1.le, hu'.2⟩, ht'⟩
        exact norm_contourIntegrand_horizontal_le G x u c t H M hx hu'.2 hH ht hM (hbound _ hs))
    simpa only [abs_of_nonneg (sub_nonneg.mpr hbc)] using h
  have hbottom := hedge (-H) (by simp [abs_of_pos hH])
  have htop := hedge H (abs_of_pos hH)
  change ‖∫ t : ℝ in (-H)..H, F (verticalLine c t)‖ ≤ _
  rw [hshift]
  calc
    _ ≤ ‖∫ t : ℝ in (-H)..H, F (verticalLine b t)‖ +
        ‖Complex.I * ((∫ u : ℝ in b..c, F (verticalLine u (-H))) -
          (∫ u : ℝ in b..c, F (verticalLine u H)))‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have htri := norm_sub_le (∫ u : ℝ in b..c, F (verticalLine u (-H)))
        (∫ u : ℝ in b..c, F (verticalLine u H))
      linarith

#print axioms verticalIntegral_shift
#print axioms differentiableOn_contourIntegrand
#print axioms norm_verticalIntegral_le_of_rectangle
end GPY.ContourShift
