import Submission.PNRampContour

/-!
# Shifting the Perron integral

The rectangle has left edge `1 - 1/T^100`, right edge `1 + 1/log x`,
and height parameter `T^k`. The three terms in `ramp_estimate` come from
the left edge, the horizontal edges and the tails, respectively.
-/

set_option autoImplicit false
noncomputable section
namespace E970.PN.RampContour
open MeasureTheory Real Set

variable {x T : ℝ} {s : ℂ} {F : ℂ → ℂ}

private lemma diff_integrand (hx : 0 < x) (hs : 0 < s.re) (hF : DifferentiableAt ℂ F s) :
    DifferentiableAt ℂ (integrand F x) s := by
  have hid : DifferentiableAt ℂ (fun z : ℂ ↦ z) s := differentiableAt_id
  have hp := hid.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  exact (hp.fun_mul hF).fun_div (hid.fun_mul (hid.add_const 1))
    (mul_ne_zero (Complex.ne_zero_of_re_pos hs)
      (Complex.ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; positivity)))

private lemma norm_integrand_le {X B D : ℝ} (hx : 0 < x)
    (hpow : x ^ s.re ≤ X) (hF : ‖F s‖ ≤ B) (hD : 0 < D)
    (hden : D ≤ ‖s‖ * ‖s + 1‖) : ‖integrand F x s‖ ≤ X * B / D := by
  have hX := (rpow_nonneg hx.le s.re).trans hpow
  rw [integrand, norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  exact div_le_div₀ (mul_nonneg hX ((norm_nonneg _).trans hF))
    (mul_le_mul hpow hF (norm_nonneg _) hX) hD hden

private lemma den_im (s : ℂ) : |s.im| ^ 2 ≤ ‖s‖ * ‖s + 1‖ := by
  rw [sq]
  refine mul_le_mul (Complex.abs_im_le_norm s) ?_ (abs_nonneg _) (norm_nonneg _)
  simpa only [Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (s + 1)

private lemma den_re (hs : 1/2 ≤ s.re) : 1/2 ≤ ‖s‖ * ‖s + 1‖ := by
  have h₁ := hs.trans (Complex.re_le_norm s)
  have h₂ : 1 ≤ ‖s + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]
    linarith
  exact h₁.trans (le_mul_of_one_le_right (norm_nonneg _) h₂)

private lemma pow_right {σ : ℝ} (hx : 0 < x) (hl : 0 < log x)
    (hσ : σ ≤ 1 + 1 / log x) : x ^ σ ≤ 3 * x := by
  calc
    _ ≤ x ^ (1 + 1 / log x) := rpow_le_rpow_of_exponent_le ((log_pos_iff hx.le).mp hl).le hσ
    _ = x * exp 1 := by
      rw [rpow_def_of_pos hx, mul_add, mul_one, mul_one_div_cancel hl.ne', exp_add, exp_log hx]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right exp_one_lt_three.le hx.le

private lemma pow_left (hx : 0 < x) (hT : 0 < T) (hl : T^200 ≤ log x) :
    x ^ (1 - 1 / T^100) ≤ x * exp (-(T^100)) := by
  have h : T^100 ≤ log x * (1 / T^100) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), ← pow_add]
    exact hl
  rw [rpow_def_of_pos hx, mul_sub, mul_one, sub_eq_add_neg, exp_add, exp_log hx]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) hx.le

private lemma norm_ramp_le_integral (hm : MellinFormula) {a : ℕ → ℂ} {R : ℝ}
    (hx : 0 < x) (hR : 1 < R) (ha : Small a)
    (heq : ∀ t : ℝ, F (Line R t) = LSeries a (Line R t)) :
    ‖ramp x a‖ ≤ ‖∫ t : ℝ, integrand F x (Line R t)‖ := by
  have h : (fun t : ℝ ↦ integrand (LSeries a) x (Line R t)) =
      (fun t : ℝ ↦ integrand F x (Line R t)) := by
    funext t
    rw [integrand, integrand, heq]
  rw [hm x R hx hR a ha, h, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos, div_le_iff₀ (by positivity)]
  linarith [pi_gt_three]

/-- Quantitative form of the contour shift, before absorbing powers of `T`. -/
lemma ramp_estimate (hm : MellinFormula) {a : ℕ → ℂ} {k : ℕ}
    (hT : 2 ≤ T) (hx : 0 < x) (hx₁ : T^200 ≤ log x) (hx₂ : log x ≤ 2*T^200)
    (ha : Small a) (hn : Nice a T k)
    (hb : ∀ t : ℝ, ‖LSeries a (Line (1 + 1 / log x) t)‖ ≤ (log x)^4) :
    ‖ramp x a‖ ≤ 2 * (x * exp (-(T^100)) * T^200) * (2 * T^k) +
      2 * (3 * x * T^200 / (T^k)^2) + 2 * (3 * x * (2*T^200)^4 / T^k) := by
  obtain ⟨F, hF, hband⟩ := hn
  let L := 1 - 1 / T^100
  let R := 1 + 1 / log x
  let H := T^k
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
  have hlog : 0 < log x := lt_of_lt_of_le (by positivity) hx₁
  have hH : 0 < H := pow_pos hT₀ _
  have hδ : 1 / T^100 ≤ 1/2 := one_div_le_one_div_of_le (by norm_num)
    (hT.trans (le_self_pow₀ hT₁ (by norm_num)))
  have hε : 1 / log x ≤ 1 / T^100 := one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ hT₁ (by norm_num : (100 : ℕ) ≤ 200)).trans hx₁)
  have hL : 1/2 ≤ L := by dsimp [L]; linarith only [hδ]
  have hR : 1 < R := lt_add_of_pos_right 1 (by positivity)
  have hlr : L ≤ R := (sub_le_self _ (by positivity : 0 ≤ 1 / T^100)).trans hR.le
  have hw : R - L ≤ 1 := by dsimp [L, R]; linarith only [hδ, hε]
  have hrect (z : ℂ) (hr : z.re ∈ Icc L R) (hi : |z.im| ≤ H) :
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ T^200 := by
    apply hband
    refine ⟨abs_le.mpr ?_, hi⟩
    dsimp only [L, R, mem_Icc] at hr
    constructor <;> linarith only [hr.1, hr.2, hε]
  have heq (t : ℝ) : F (Line R t) = LSeries a (Line R t) :=
    hF _ (by rwa [line_re])
  have htail (t : ℝ) (ht : H < |t|) :
      ‖integrand F x (Line R t)‖ ≤ 3 * x * (2*T^200)^4 / t^2 := by
    have hf : ‖F (Line R t)‖ ≤ (2*T^200)^4 := by
      rw [heq]
      exact (hb t).trans (pow_le_pow_left₀ hlog.le hx₂ _)
    refine norm_integrand_le hx (pow_right hx hlog (by rw [line_re])) hf ?_ ?_
    · rw [← sq_abs]; exact pow_pos (hH.trans ht) 2
    · simpa only [line_im, sq_abs] using den_im (Line R t)
  have hfinite : ‖∫ t in -H..H, integrand F x (Line R t)‖ ≤
      2 * (x * exp (-(T^100)) * T^200) * (2 * H) +
        2 * (3 * x * T^200 / H^2 * (R - L)) := by
    refine norm_rectangle hlr hH ?_ ?_ ?_
    · intro z hr hi
      exact diff_integrand hx (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (hL.trans hr.1))
        (hrect z hr hi).1
    · intro t ht
      have hf := (hrect (Line L t) (by rw [line_re]; exact ⟨le_rfl, hlr⟩) (by rwa [line_im])).2
      have hp : x ^ (Line L t).re ≤ x * exp (-(T^100)) := by
        rw [line_re]; exact pow_left hx hT₀ hx₁
      have hd := den_re (s := Line L t) (by rwa [line_re])
      exact (norm_integrand_le hx hp hf (by norm_num) hd).trans_eq (by ring)
    · intro σ hσ t ht
      have hi : |(Line σ t).im| = H := by rwa [line_im]
      have hf := (hrect (Line σ t) (by rwa [line_re]) hi.le).2
      refine norm_integrand_le hx (pow_right hx hlog (by rw [line_re]; exact hσ.2)) hf
        (by positivity) ?_
      rw [← hi]
      exact den_im _
  refine (norm_ramp_le_integral hm hx hR ha heq).trans ?_
  refine (norm_full_line hH (by positivity) htail).trans (add_le_add ?_ le_rfl)
  refine hfinite.trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hw) (by norm_num)

end E970.PN.RampContour
