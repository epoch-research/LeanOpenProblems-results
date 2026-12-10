import Submission.PaletteTorus
import Submission.TorusParam
/-! Check the integer approximations to the exactly unit complex gains. -/
open Complex Erdos97Palette
namespace Torus97

private def qr (t : ℚ) := (1-t^2)/(1+t^2)
private def qi (t : ℚ) := 2*t/(1+t^2)
private theorem qr_cay (t : ℚ) : (qr t : ℝ) = (cay t).re := by
  simp [qr, cay, Complex.div_re, Complex.normSq_apply]; ring
private theorem qi_cay (t : ℚ) : (qi t : ℝ) = (cay t).im := by
  simp [qi, cay, Complex.div_im, Complex.normSq_apply]; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem cu_check : ∀ (l : Fin 4) (j : Fin 8),
    |qr (epsQ*x8Q l j/2) - (ui l j).x / (scale : ℚ)| +
    |qi (epsQ*x8Q l j/2) - (ui l j).y / (scale : ℚ)| ≤ 2/(10:ℚ)^250 := by decide +kernel

private theorem cu_round (l : Fin 4) (j : Fin 8) :
    ‖cay (eps*x8 l j/2) - cvt (ui l j)‖ ≤ 2/(10 : ℝ)^250 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have h := cu_check l j
  have ecast : (epsQ : ℝ) = eps := by norm_num [epsQ, eps]
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  simp only [Rat.cast_add, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_intCast, qr_cay, qi_cay, cast_x8Q, ecast] at hc
  simpa only [Complex.sub_re, Complex.sub_im, cvt] using hc

private theorem cu_lip (t s : ℝ) : ‖cay t - cay s‖ ≤ 2*|t-s| := by
  have den (v : ℝ) : 1 ≤ ‖1 - Complex.I * (v:ℂ)‖ := by
    have h := Complex.abs_re_le_norm (1 - I*(v:ℂ)); simpa using h
  have he : cay t - cay s = ((2:ℂ)*I*(↑(t-s) : ℂ)) / ((1-I*(t:ℂ))*(1-I*(s:ℂ))) := by
    unfold cay; push_cast; field_simp [cay_dem_ne]; ring
  rw [he, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_one]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (den t) (den s))

theorem u_approx (x : Fin 4 → Fin 8 → ℝ)
    (hx : ∀ l j, |x l j - x8 l j| ≤ 1/10^195) (l : Fin 4) (j : Fin 8) :
    ‖cay (eps*x l j/2) - cvt (ui l j)‖ ≤ 1/(10 : ℝ)^245 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cay (eps*x8 l j/2)) _).trans ?_
  apply (add_le_add (cu_lip _ _) (cu_round l j)).trans
  rw [show eps*x l j/2-eps*x8 l j/2 = (eps/2)*(x l j-x8 l j) by ring,
    abs_mul, abs_of_nonneg (show 0 ≤ eps/2 by norm_num [eps])]
  have h := mul_le_mul_of_nonneg_left (hx l j) (show 0 ≤ eps/2 by norm_num [eps])
  norm_num [eps] at h ⊢; linarith
end Torus97
