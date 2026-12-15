import Mathlib

/-!
# Newman–Korevaar Laplace Tauberian Theorem via Rectangular Contours

We prove the complex-analytic Laplace Tauberian theorem (Newman 1980, Korevaar 1982, Zagier 1997)
using purely rectangular Cauchy contours: if $f : \mathbb{R} \to \mathbb{R}$ is measurable and
bounded on $[0, \infty)$, and its Laplace transform
$$
G(z) = \int_0^\infty f(t) e^{-z t}\,dt \quad (\operatorname{Re} z > 0)
$$
extends holomorphically to an open neighborhood of $\{z \in \mathbb{C} : \operatorname{Re} z \ge 0\}$,
then $\int_0^T f(t)\,dt \to \operatorname{Re} G(0)$ as $T \to \infty$.
-/

namespace Erdos241.Tauberian

open Complex Filter MeasureTheory Real Set Topology
open scoped Interval

/-! ### Section 1: Boundary integrals on rectangles and Cauchy's formula at `0` -/

/-- Boundary integral of `f : ℂ → ℂ` around the rectangle with corners `z` and `w`, matching
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`. -/
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) -
    (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

private def RectBorderIntegrable (f : ℂ → ℂ) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ ↦ f (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x : ℝ ↦ f (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y : ℝ ↦ f (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y : ℝ ↦ f (z.re + y * I)) volume z.im w.im

private lemma rectBoundaryIntegral_congr {f g : ℂ → ℂ} {z w : ℂ}
    (hb : ∀ x ∈ uIcc z.re w.re, f (x + z.im * I) = g (x + z.im * I))
    (ht : ∀ x ∈ uIcc z.re w.re, f (x + w.im * I) = g (x + w.im * I))
    (hr : ∀ y ∈ uIcc z.im w.im, f (w.re + y * I) = g (w.re + y * I))
    (hl : ∀ y ∈ uIcc z.im w.im, f (z.re + y * I) = g (z.re + y * I)) :
    rectBoundaryIntegral f z w = rectBoundaryIntegral g z w := by
  unfold rectBoundaryIntegral
  rw [intervalIntegral.integral_congr hb,
    intervalIntegral.integral_congr ht,
    intervalIntegral.integral_congr hr,
    intervalIntegral.integral_congr hl]

private lemma rectBoundaryIntegral_add {f g : ℂ → ℂ} {z w : ℂ}
    (hf : RectBorderIntegrable f z w) (hg : RectBorderIntegrable g z w) :
    rectBoundaryIntegral (fun s ↦ f s + g s) z w =
      rectBoundaryIntegral f z w + rectBoundaryIntegral g z w := by
  unfold rectBoundaryIntegral
  rw [intervalIntegral.integral_add hf.1 hg.1,
    intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  simp only [smul_add]
  ring

private lemma sq_add_sq_ne_zero {x y : ℝ} (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]

private lemma continuous_self_div_sq_add_sq {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ ↦ x / (x ^ 2 + y ^ 2) :=
  continuous_id.div ((continuous_id.pow 2).add continuous_const) fun _ ↦ sq_add_sq_ne_zero hy

private lemma integral_self_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
      Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let F : ℝ → ℝ := fun x ↦ Real.log (x ^ 2 + y ^ 2) / 2
  have hderiv : ∀ x : ℝ, HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
    intro x
    have hpow := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
    refine ((hpow.log (sq_add_sq_ne_zero hy)).div_const 2).congr_deriv ?_
    field_simp [sq_add_sq_ne_zero hy]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    ((continuous_self_div_sq_add_sq hy).intervalIntegrable x₁ x₂)

private lemma integral_const_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) =
      Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  let F : ℝ → ℝ := fun x ↦ Real.arctan (x / y)
  have hderiv : ∀ x : ℝ, HasDerivAt F (y / (x ^ 2 + y ^ 2)) x := by
    intro x
    have h1 := ((hasDerivAt_id x).div_const y).arctan
    refine h1.congr_deriv ?_
    simp only [id_eq]
    field_simp [hy, sq_add_sq_ne_zero hy]
    ring
  have hcont : Continuous (fun x : ℝ ↦ y / (x ^ 2 + y ^ 2)) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const) fun _ ↦ sq_add_sq_ne_zero hy
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable x₁ x₂)

private lemma integral_const_div_re_add_im {x₁ x₂ y : ℝ} {A : ℂ} (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
      A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
      A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have hpoint : ∀ x : ℝ, A / (x + y * I) =
      A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    intro x
    have hinv : ((x : ℂ) + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
      rw [Complex.inv_def, div_eq_mul_inv]
      congr 1 <;> simp [Complex.conj_ofReal, Complex.normSq] <;> ring
    calc A / ((x : ℂ) + y * I)
      _ = A * ((x : ℂ) + y * I)⁻¹ := div_eq_mul_inv _ _
      _ = A * ((x - I * y) / (x ^ 2 + y ^ 2)) := by rw [hinv]
      _ = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by ring
  have h₁ : IntervalIntegrable (fun x : ℝ ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    have : (fun x : ℝ ↦ A * (x : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) =
        fun x : ℝ ↦ A * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      ext x; push_cast; ring
    rw [this]
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have h₂ : IntervalIntegrable (fun x : ℝ ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) fun x ↦ ?_
    exact_mod_cast sq_add_sq_ne_zero hy
  rw [intervalIntegral.integral_congr (fun x _ ↦ hpoint x),
    intervalIntegral.integral_sub h₁ h₂]
  have heq1 : (∫ x : ℝ in x₁..x₂, A * x / (x ^ 2 + y ^ 2)) =
      A * ((∫ x : ℝ in x₁..x₂, x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast; ring
  have heq2 : (∫ x : ℝ in x₁..x₂, A * I * y / (x ^ 2 + y ^ 2)) =
      A * I * ((∫ x : ℝ in x₁..x₂, y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast; ring
  rw [heq1, heq2, integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]
  push_cast
  ring

private lemma integral_const_div_re_add_self {y₁ y₂ x : ℝ} {A : ℂ} (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
      A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
      A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have hpoint : ∀ y : ℝ, A / ((x : ℂ) + y * I) = (A / I) / ((y : ℂ) + ((-x : ℝ) : ℂ) * I) := by
    intro y
    have hrel : I * ((y : ℂ) + ((-x : ℝ) : ℂ) * I) = (x : ℂ) + y * I := by
      push_cast
      calc I * ((y : ℂ) + -(x : ℂ) * I) = (y : ℂ) * I - (x : ℂ) * (I * I) := by ring
        _ = (x : ℂ) + (y : ℂ) * I := by rw [I_mul_I]; ring
    rw [div_div, hrel]
  have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [intervalIntegral.integral_congr (fun y _ ↦ hpoint y)]
  exact integral_const_div_re_add_im (x₁ := y₁) (x₂ := y₂) (A := A / I) hneg

/-- Boundary integral of `s ↦ c / s` around a rectangle containing `0` in its interior is
`2 * π * I * c`. -/
private lemma rectBoundaryIntegral_const_div_id {z w c : ℂ}
    (hzre : z.re < 0) (hzim : z.im < 0) (hwre : 0 < w.re) (hwim : 0 < w.im) :
    rectBoundaryIntegral (fun s ↦ c / s) z w = 2 * (Real.pi : ℂ) * I * c := by
  unfold rectBoundaryIntegral
  simp only [smul_eq_mul]
  rw [integral_const_div_re_add_im hzim.ne,
    integral_const_div_re_add_im hwim.ne',
    integral_const_div_re_add_self hwre.ne',
    integral_const_div_re_add_self hzre.ne]
  have h1 : Real.arctan (z.im / -w.re) = -Real.arctan (z.im / w.re) := by
    rw [div_neg, Real.arctan_neg]
  have h2 : Real.arctan (w.im / -w.re) = -Real.arctan (w.im / w.re) := by
    rw [div_neg, Real.arctan_neg]
  have h3 : Real.arctan (z.im / -z.re) = -Real.arctan (z.im / z.re) := by
    rw [div_neg, Real.arctan_neg]
  have h4 : Real.arctan (w.im / -z.re) = -Real.arctan (w.im / z.re) := by
    rw [div_neg, Real.arctan_neg]
  rw [h1, h2, h3, h4]
  have ha1 : Real.arctan (z.im / w.re) = -Real.pi / 2 - Real.arctan (w.re / z.im) := by
    have := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hwre hzim)
    rw [inv_div] at this
    linarith
  have ha2 : Real.arctan (w.im / w.re) = Real.pi / 2 - Real.arctan (w.re / w.im) := by
    have := Real.arctan_inv_of_pos (div_pos hwre hwim)
    rwa [inv_div] at this
  have ha3 : Real.arctan (z.im / z.re) = Real.pi / 2 - Real.arctan (z.re / z.im) := by
    have := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg hzre hzim)
    rwa [inv_div] at this
  have ha4 : Real.arctan (w.im / z.re) = -Real.pi / 2 - Real.arctan (z.re / w.im) := by
    have := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hzre hwim)
    rw [inv_div] at this
    linarith
  rw [ha1, ha2, ha3, ha4]
  have hsq1 : w.im ^ 2 + (-w.re) ^ 2 = w.re ^ 2 + w.im ^ 2 := by ring
  have hsq2 : z.im ^ 2 + (-w.re) ^ 2 = w.re ^ 2 + z.im ^ 2 := by ring
  have hsq3 : w.im ^ 2 + (-z.re) ^ 2 = z.re ^ 2 + w.im ^ 2 := by ring
  have hsq4 : z.im ^ 2 + (-z.re) ^ 2 = z.re ^ 2 + z.im ^ 2 := by ring
  rw [hsq1, hsq2, hsq3, hsq4]
  simp only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [I_ne_zero]
  ring

/-- Newman's contour kernel $K_R(z) = \frac{1}{z} + \frac{z}{R^2}$. -/
noncomputable def newmanKernel (R : ℝ) (z : ℂ) : ℂ :=
  1 / z + z / (R : ℂ) ^ 2

/-- Cauchy's integral formula on `[a, b] × [-R, R]` (`a < 0 < b`, `0 < R`) with Newman's kernel:
for `F` holomorphic on an open set `U` containing the closed rectangle, the boundary integral of
`z ↦ F z * newmanKernel R z` equals `2 * π * I * F 0`. -/
private lemma rectBoundaryIntegral_mul_newmanKernel {F : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hsub : Icc a b ×ℂ Icc (-R) R ⊆ U) (hF : DifferentiableOn ℂ F U) :
    rectBoundaryIntegral (fun z ↦ F z * newmanKernel R z)
      ((a : ℂ) + (-R : ℝ) * I) ((b : ℂ) + (R : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * F 0 := by
  let z₀ : ℂ := (a : ℂ) + (-R : ℝ) * I
  let w₀ : ℂ := (b : ℂ) + (R : ℂ) * I
  have hzre : z₀.re = a := by simp [z₀]
  have hzim : z₀.im = -R := by simp [z₀]
  have hwre : w₀.re = b := by simp [w₀]
  have hwim : w₀.im = R := by simp [w₀]
  have huIcc_x : uIcc z₀.re w₀.re = Icc a b := by
    rw [hzre, hwre, uIcc_of_le (by linarith)]
  have huIcc_y : uIcc z₀.im w₀.im = Icc (-R) R := by
    rw [hzim, hwim, uIcc_of_le (by linarith)]
  have hrect_eq : ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) = Icc a b ×ℂ Icc (-R) R := by
    rw [huIcc_x, huIcc_y]
  have h0_mem : (0 : ℂ) ∈ U := hsub ⟨by simp [ha.le, hb.le], by simp [hR.le]⟩
  let H : ℂ → ℂ := fun z ↦ dslope F 0 z + F z * (z / (R : ℂ) ^ 2)
  have hdslope : DifferentiableOn ℂ (dslope F 0) U :=
    (differentiableOn_dslope (hU.mem_nhds h0_mem)).mpr hF
  have hH_diff : DifferentiableOn ℂ H U :=
    hdslope.add (hF.mul (differentiableOn_id.div_const _))
  have hH_rect : DifferentiableOn ℂ H ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) :=
    hH_diff.mono (hrect_eq ▸ hsub)
  have hH_zero : rectBoundaryIntegral H z₀ w₀ = 0 :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z₀ w₀ hH_rect
  have hpoint : ∀ s : ℂ, s ≠ 0 → F s * newmanKernel R s = F 0 / s + H s := by
    intro s hs
    simp only [H, newmanKernel, dslope_of_ne F hs, slope_def_field, sub_zero]
    field_simp [hs]
    ring
  have hpole_int : RectBorderIntegrable (fun s ↦ F 0 / s) z₀ w₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.div (by fun_prop) fun x _ ↦ ?_
      intro h; have := congrArg Complex.im h; simp [hzim, hR.ne'] at this
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.div (by fun_prop) fun x _ ↦ ?_
      intro h; have := congrArg Complex.im h; simp [hwim, hR.ne'] at this
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.div (by fun_prop) fun y _ ↦ ?_
      intro h; have := congrArg Complex.re h; simp [hwre, hb.ne'] at this
    · apply ContinuousOn.intervalIntegrable
      refine continuousOn_const.div (by fun_prop) fun y _ ↦ ?_
      intro h; have := congrArg Complex.re h; simp [hzre, ha.ne] at this
  have hH_cont : ContinuousOn H ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) := hH_rect.continuousOn
  have hH_int : RectBorderIntegrable H z₀ w₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (hH_cont.comp (by fun_prop) fun x hx ↦ ?_).intervalIntegrable
      exact ⟨by simpa using hx, by simp⟩
    · refine (hH_cont.comp (by fun_prop) fun x hx ↦ ?_).intervalIntegrable
      exact ⟨by simpa using hx, by simp⟩
    · refine (hH_cont.comp (by fun_prop) fun y hy ↦ ?_).intervalIntegrable
      exact ⟨by simp, by simpa using hy⟩
    · refine (hH_cont.comp (by fun_prop) fun y hy ↦ ?_).intervalIntegrable
      exact ⟨by simp, by simpa using hy⟩
  have hcongr : rectBoundaryIntegral (fun z ↦ F z * newmanKernel R z) z₀ w₀ =
      rectBoundaryIntegral (fun s ↦ F 0 / s + H s) z₀ w₀ := by
    refine rectBoundaryIntegral_congr (fun x _ ↦ hpoint _ ?_) (fun x _ ↦ hpoint _ ?_)
      (fun y _ ↦ hpoint _ ?_) (fun y _ ↦ hpoint _ ?_)
    · intro h; have := congrArg Complex.im h; simp [hzim, hR.ne'] at this
    · intro h; have := congrArg Complex.im h; simp [hwim, hR.ne'] at this
    · intro h; have := congrArg Complex.re h; simp [hwre, hb.ne'] at this
    · intro h; have := congrArg Complex.re h; simp [hzre, ha.ne] at this
  rw [hcongr, rectBoundaryIntegral_add hpole_int hH_int, hH_zero, add_zero]
  exact rectBoundaryIntegral_const_div_id (hzre ▸ ha) (hzim ▸ neg_lt_zero.mpr hR)
    (hwre ▸ hb) (hwim ▸ hR)

/-! ### Section 2: Pointwise bounds on `newmanKernel` along horizontal and vertical edges -/

/-- Along the top and bottom horizontal lines `y = ±R` (`|y| = R`) for `|x| ≤ R`,
Newman's kernel satisfies `‖newmanKernel R (x + y * I)‖ ≤ 3 * |x| / R ^ 2`, vanishing at `x = 0`! -/
private lemma norm_newmanKernel_horiz_le {R x y : ℝ} (hR : 0 < R)
    (hx : |x| ≤ R) (hy : |y| = R) :
    ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * |x| / R ^ 2 := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_im : z.im = y := by simp [z]
  have hz_norm_ge : R ≤ ‖z‖ := by
    calc R = |y| := hy.symm
      _ = |z.im| := by rw [hz_im]
      _ ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hR.trans_le hz_norm_ge)
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hy_sq : y ^ 2 = R ^ 2 := by rw [← sq_abs, hy]
  have hid : newmanKernel R z = ((x : ℂ) * ((x : ℂ) + 2 * (y : ℂ) * I)) / ((R : ℂ) ^ 2 * z) := by
    unfold newmanKernel
    rw [div_add_div _ _ hz_ne (pow_ne_zero 2 hR_ne)]
    congr 1
    · simp only [z]
      have hsq : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy_sq
      calc 1 * (R : ℂ) ^ 2 + ((x : ℂ) + (y : ℂ) * I) * ((x : ℂ) + (y : ℂ) * I)
        _ = (R : ℂ) ^ 2 + (x : ℂ) ^ 2 + 2 * (x : ℂ) * (y : ℂ) * I + (y : ℂ) ^ 2 * (I * I) := by ring
        _ = (R : ℂ) ^ 2 + (x : ℂ) ^ 2 + 2 * (x : ℂ) * (y : ℂ) * I - (R : ℂ) ^ 2 := by
          rw [I_mul_I, hsq]; ring
        _ = (x : ℂ) * ((x : ℂ) + 2 * (y : ℂ) * I) := by ring
    · ring
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hnum : ‖(x : ℂ) + 2 * (y : ℂ) * I‖ ≤ 3 * R := by
    calc ‖(x : ℂ) + 2 * (y : ℂ) * I‖
      _ ≤ ‖(x : ℂ)‖ + ‖2 * (y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + 2 * |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + 2 * R := by linarith [hy]
      _ = 3 * R := by ring
  have hden : R ^ 3 ≤ R ^ 2 * ‖z‖ := by
    calc R ^ 3 = R ^ 2 * R := by ring
      _ ≤ R ^ 2 * ‖z‖ := mul_le_mul_of_nonneg_left hz_norm_ge (sq_nonneg R)
  calc |x| * ‖(x : ℂ) + 2 * (y : ℂ) * I‖ / (R ^ 2 * ‖z‖)
    _ ≤ |x| * (3 * R) / (R ^ 2 * ‖z‖) := by
      gcongr
    _ ≤ |x| * (3 * R) / R ^ 3 := by
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = 3 * |x| / R ^ 2 := by
      field_simp [hR.ne']

/-- Along the vertical edges `x = ±R` (`|x| = R`) for `|y| ≤ R`,
`‖newmanKernel R (x + y * I)‖ ≤ 3 / R`. -/
private lemma norm_newmanKernel_vert_le {R x y : ℝ} (hR : 0 < R)
    (hx : |x| = R) (hy : |y| ≤ R) :
    ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 / R := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_re : z.re = x := by simp [z]
  have hz_ge : R ≤ ‖z‖ := by
    calc R = |x| := hx.symm
      _ = |z.re| := by rw [hz_re]
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz_le : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + R := by linarith [hx]
      _ = 2 * R := by ring
  unfold newmanKernel
  calc ‖1 / z + z / (R : ℂ) ^ 2‖
    _ ≤ ‖1 / z‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 / ‖z‖ + ‖z‖ / R ^ 2 := by
      simp [Complex.norm_real, Real.norm_of_nonneg hR.le]
    _ ≤ 1 / R + (2 * R) / R ^ 2 := by
      gcongr
    _ = 3 / R := by
      field_simp [hR.ne']
      ring

/-- Along the left vertical edge `x = -δ` (`0 < δ`) for `|y| ≤ R`,
`‖newmanKernel R (-δ + y * I)‖ ≤ 1 / δ + (δ + R) / R ^ 2`. -/
private lemma norm_newmanKernel_left_delta_le {R δ y : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hy : |y| ≤ R) :
    ‖newmanKernel R ((-δ : ℝ) + (y : ℂ) * I)‖ ≤ 1 / δ + (δ + R) / R ^ 2 := by
  let z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * I
  have hz_re : z.re = -δ := by simp [z]
  have hz_ge : δ ≤ ‖z‖ := by
    calc δ = |-δ| := by rw [abs_neg, abs_of_pos hδ]
      _ = |z.re| := by rw [hz_re]
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
  have hz_le : ‖z‖ ≤ δ + R := by
    calc ‖z‖ ≤ ‖((-δ : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |-δ| + |y| := by simp [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ δ + R := by rw [abs_neg, abs_of_pos hδ]; linarith
  unfold newmanKernel
  calc ‖1 / z + z / (R : ℂ) ^ 2‖
    _ ≤ ‖1 / z‖ + ‖z / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 / ‖z‖ + ‖z‖ / R ^ 2 := by
      simp [Complex.norm_real, Real.norm_of_nonneg hR.le]
    _ ≤ 1 / δ + (δ + R) / R ^ 2 := by
      gcongr

/-! ### Section 3: Truncated Laplace transform, holomorphy, and tail bounds -/

/-- Truncated Laplace transform $G_T(z) = \int_0^T f(t) e^{-z t}\,dt$. -/
noncomputable def laplaceTrunc (f : ℝ → ℝ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (-z * t)

private lemma intervalIntegrable_laplaceTrunc_integrand {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bound : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M) {T : ℝ} (hT : 0 ≤ T) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-z * t)) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (-z * t))
      (volume.restrict (Ioc 0 T)) :=
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (by fun_prop : Measurable fun t : ℝ ↦ Complex.exp (-z * t))).aestronglyMeasurable
  refine Integrable.mono' (integrableOn_const (C := M * Real.exp (‖z‖ * T))
    (hs := measure_Ioc_lt_top.ne)) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have ht0 : 0 ≤ t := ht.1.le
  have hre : (-z * (t : ℂ)).re ≤ ‖z‖ * T := by
    have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
    have h2 : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
    rw [h1]
    calc -z.re * t ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right h2 ht0
      _ ≤ ‖z‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z)
  exact mul_le_mul (hf_bound t ht0) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le
    ((abs_nonneg _).trans (hf_bound t ht0))

/-- For bounded measurable `f` and `0 ≤ T`, the truncated Laplace transform `laplaceTrunc f T` is
an entire function of `z : ℂ`. -/
private lemma differentiable_laplaceTrunc {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM_pos : 0 < M) (hf_bound : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (laplaceTrunc f T) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t ↦ (f t : ℂ) * Complex.exp (-z * t)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (f t : ℂ) * (-(t : ℂ) * Complex.exp (-z * t))
  let B : ℝ := M * T * Real.exp ((‖z₀‖ + 1) * T)
  have hs : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ zero_lt_one
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Ι 0 T)) := by
    refine Eventually.of_forall fun z ↦ ?_
    exact ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (by fun_prop : Measurable fun t : ℝ ↦ Complex.exp (-z * t))).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 T :=
    intervalIntegrable_laplaceTrunc_integrand hf_meas hf_bound hT z₀
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Ι 0 T)) :=
    ((Complex.continuous_ofReal.measurable.comp hf_meas).mul
      (by fun_prop : Measurable fun t : ℝ ↦ -(t : ℂ) * Complex.exp (-z₀ * t))).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Ι 0 T → ∀ z ∈ Metric.ball z₀ 1, ‖F' z t‖ ≤ B := by
    refine Eventually.of_forall fun t ht z hz ↦ ?_
    rw [uIoc_of_le hT] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have hznorm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have : dist z z₀ < 1 := Metric.mem_ball.mp hz
      rw [dist_eq_norm] at this
      linarith [norm_sub_norm_le z z₀]
    have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
      have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
      have h2 : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
      rw [h1]
      calc -z.re * t ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right h2 ht0
        _ ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right hznorm ht0
        _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
    simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      abs_of_nonneg ht0]
    calc |f t| * (t * Real.exp ((-z * ↑t).re))
      _ = (|f t| * t) * Real.exp ((-z * ↑t).re) := by ring
      _ ≤ (M * T) * Real.exp ((‖z₀‖ + 1) * T) := by
        refine mul_le_mul (mul_le_mul (hf_bound t ht0) ht.2 ht0 hM_pos.le)
          (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (mul_nonneg hM_pos.le hT)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Ι 0 T → ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    refine Eventually.of_forall fun t _ z _ ↦ ?_
    have h1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
    exact (h1.cexp.const_mul (f t : ℂ)).congr_deriv (by dsimp [F']; ring)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound intervalIntegrable_const h_diff).2.differentiableAt

/-- For `0 < z.re` and `0 ≤ T`, `‖(G z - laplaceTrunc f T z) * exp (z * T)‖ ≤ M / z.re`. -/
private lemma norm_laplace_tail_mul_exp_le {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bound : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    {G : ℂ → ℂ}
    (hG_laplace : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t))
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(G z - laplaceTrunc f T z) * Complex.exp (z * T)‖ ≤ M / z.re := by
  let g : ℝ → ℂ := fun t ↦ (f t : ℂ) * Complex.exp (-z * t)
  have hg_meas : Measurable g :=
    (Complex.continuous_ofReal.measurable.comp hf_meas).mul (by fun_prop)
  have hdom_int : ∀ c : ℝ, IntegrableOn (fun t : ℝ ↦ M * Real.exp (-z.re * t)) (Ioi c) :=
    fun c ↦ (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) c).const_mul M
  have hg_int_0 : IntegrableOn g (Ioi 0) := by
    refine (hdom_int 0).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bound t ht0) (Real.exp_pos _).le
  have hsplit : ∫ t in Ioi (0 : ℝ), g t = (∫ t in Ioc 0 T, g t) + (∫ t in Ioi T, g t) := by
    rw [← Ioc_union_Ioi_eq_Ioi hT, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg_int_0.mono_set Ioc_subset_Ioi_self) (hg_int_0.mono_set (Ioi_subset_Ioi hT))]
  have htail_eq : G z - laplaceTrunc f T z = ∫ t in Ioi T, g t := by
    rw [hG_laplace z hz, hsplit, laplaceTrunc, intervalIntegral.integral_of_le hT]
    ring
  have htail_norm : ‖∫ t in Ioi T, g t‖ ≤ M * Real.exp (-z.re * T) / z.re := by
    calc ‖∫ t in Ioi T, g t‖
      _ ≤ ∫ t in Ioi T, M * Real.exp (-z.re * t) := by
        refine norm_integral_le_of_norm_le (hdom_int T) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := hT.trans (mem_Ioi.mp ht).le
        simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hf_bound t ht0) (Real.exp_pos _).le
      _ = M * (∫ t in Ioi T, Real.exp (-z.re * t)) := integral_const_mul _ _
      _ = M * (-Real.exp (-z.re * T) / -z.re) := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hz) T]
      _ = M * Real.exp (-z.re * T) / z.re := by
        field_simp [hz.ne']
  rw [htail_eq, norm_mul, Complex.norm_exp]
  have hreT : (z * (T : ℂ)).re = z.re * T := by simp
  rw [hreT]
  calc ‖∫ t in Ioi T, g t‖ * Real.exp (z.re * T)
    _ ≤ (M * Real.exp (-z.re * T) / z.re) * Real.exp (z.re * T) :=
      mul_le_mul_of_nonneg_right htail_norm (Real.exp_pos _).le
    _ = (M / z.re) * (Real.exp (-z.re * T) * Real.exp (z.re * T)) := by ring
    _ = M / z.re := by rw [← Real.exp_add]; simp

/-- For `z.re < 0` and `0 ≤ T`, `‖laplaceTrunc f T z * exp (z * T)‖ ≤ M / |z.re|`. -/
private lemma norm_laplaceTrunc_mul_exp_le {f : ℝ → ℝ}
    {M : ℝ} (hM_pos : 0 < M) (hf_bound : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖laplaceTrunc f T z * Complex.exp (z * T)‖ ≤ M / |z.re| := by
  have heq : laplaceTrunc f T z * Complex.exp (z * T) =
      ∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (z * ((T - t : ℝ) : ℂ)) := by
    unfold laplaceTrunc
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [heq]
  let Φ : ℝ → ℝ := fun t ↦ -(M / z.re) * Real.exp (z.re * (T - t))
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (M * Real.exp (z.re * (T - t))) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ z.re * (T - u)) (-z.re) t := by
      simpa using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul z.re
    refine (h1.exp.const_mul (-(M / z.re))).congr_deriv ?_
    field_simp [hz.ne]
  have hcont : Continuous (fun t : ℝ ↦ M * Real.exp (z.re * (T - t))) := by fun_prop
  have hint_eq : ∫ t in (0 : ℝ)..T, M * Real.exp (z.re * (T - t)) = Φ T - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ_deriv t)
      (hcont.intervalIntegrable 0 T)
  calc ‖∫ t in (0 : ℝ)..T, (f t : ℂ) * Complex.exp (z * ((T - t : ℝ) : ℂ))‖
    _ ≤ ∫ t in (0 : ℝ)..T, M * Real.exp (z.re * (T - t)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hT ?_ (hcont.intervalIntegrable 0 T)
      filter_upwards with t ht
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (z * ((T - t : ℝ) : ℂ)).re = z.re * (T - t) := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (hf_bound t ht.1.le) (Real.exp_pos _).le
    _ = Φ T - Φ 0 := hint_eq
    _ = (M / (-z.re)) * (1 - Real.exp (z.re * T)) := by
      simp only [Φ, sub_self, mul_zero, Real.exp_zero, sub_zero]
      field_simp [hz.ne]
      ring
    _ ≤ (M / (-z.re)) * 1 := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM_pos.le (neg_pos.mpr hz).le)
      linarith [Real.exp_pos (z.re * T)]
    _ = M / |z.re| := by rw [mul_one, abs_of_neg hz]

/-! ### Section 4: Existence of thin rectangle extension into `Re z < 0` and main theorem -/

private lemma exists_rect_subset_open {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_half : {z : ℂ | 0 ≤ z.re} ⊆ Ω) {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ Icc (-δ) R ×ℂ Icc (-R) R ⊆ Ω := by
  let K : Set ℂ := (fun y : ℝ ↦ (y : ℂ) * I) '' Icc (-R) R
  have hK_compact : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hK_sub : K ⊆ Ω := by
    rintro z ⟨y, _, rfl⟩
    exact hΩ_half (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_compact.exists_thickening_subset_open hΩ_open hK_sub
  refine ⟨min (r / 2) (R / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
  intro z hz
  by_cases hzre : 0 ≤ z.re
  · exact hΩ_half hzre
  · simp only [not_le] at hzre
    apply hr_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨(z.im : ℂ) * I, ⟨z.im, hz.2, rfl⟩, ?_⟩
    have hdiff : z - (z.im : ℂ) * I = (z.re : ℂ) := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hzre]
    have hle1 : -z.re ≤ min (r / 2) (R / 2) := by linarith [hz.1.1]
    have hle2 : min (r / 2) (R / 2) ≤ r / 2 := min_le_left _ _
    linarith

/-- **Newman–Korevaar Laplace Tauberian Theorem**:
If `f : ℝ → ℝ` is measurable and bounded on `[0, ∞)`, and its Laplace transform
`G(z) = ∫ t in Ioi 0, f t * exp (-z * t)` (`Re z > 0`) extends holomorphically to an open set `Ω`
containing `{z : ℂ | 0 ≤ z.re}`, then `∫ t in 0..T, f t → (G 0).re` as `T → ∞`. -/
theorem newman_tauberian
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM_pos : 0 < M) (hf_bound : ∀ t : ℝ, 0 ≤ t → |f t| ≤ M)
    {G : ℂ → ℂ} {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_half : {z : ℂ | 0 ≤ z.re} ⊆ Ω)
    (hG_diff : DifferentiableOn ℂ G Ω)
    (hG_laplace : ∀ z : ℂ, 0 < z.re →
      G z = ∫ t in Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-z * t)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (G 0).re) := by
  suffices hcplx : Tendsto (fun T : ℝ ↦ laplaceTrunc f T 0) atTop (𝓝 (G 0)) by
    have hre := (Complex.continuous_re.tendsto (G 0)).comp hcplx
    refine hre.congr fun T ↦ ?_
    simp only [Function.comp_apply, laplaceTrunc, neg_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_ofReal, Complex.ofReal_re]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let R : ℝ := max 1 (48 * M / (Real.pi * ε) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_small : (24 * M / R) / (2 * Real.pi) < ε / 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hR_gt : 48 * M / (Real.pi * ε) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi), div_lt_iff₀ hR_pos]
    rw [div_lt_iff₀ (mul_pos hpi hε)] at hR_gt
    linarith
  obtain ⟨δ, hδ_pos, hδ_lt_R, hrect_Ω⟩ := exists_rect_subset_open hΩ_open hΩ_half hR_pos
  let K_left : Set ℂ := Icc (-δ) 0 ×ℂ Icc (-R) R
  have hK_left_sub : K_left ⊆ Ω :=
    fun z hz ↦ hrect_Ω ⟨⟨hz.1.1, hz.1.2.trans hR_pos.le⟩, hz.2⟩
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hG_diff.continuousOn.mono hK_left_sub)
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_bound_left : ∀ z ∈ K_left, ‖G z‖ ≤ C := fun z hz ↦
    (hC₀ z hz).trans (le_max_left _ _)
  let D : ℝ := 1 / δ + (δ + R) / R ^ 2
  have hD_pos : 0 < D := by positivity
  have herr_lim : Tendsto
      (fun T : ℝ ↦ (6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T)) /
        (2 * Real.pi)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ 1 / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun T : ℝ ↦ Real.exp (-δ * T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hδ_pos) tendsto_id)
    simpa using ((h1.const_mul (6 * C * δ / R ^ 2)).add
      (h2.const_mul (2 * R * C * D))).div_const (2 * Real.pi)
  have herr_ev : ∀ᶠ T : ℝ in atTop,
      (6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T)) / (2 * Real.pi) <
        ε / 2 :=
    (tendsto_order.mp herr_lim).2 (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0 : ℝ), herr_ev] with T hT hTeps
  have hT0 : 0 ≤ T := hT.le
  let Φ₁ : ℂ → ℂ := fun z ↦ G z * Complex.exp (z * T) * newmanKernel R z
  let Φ₂ : ℂ → ℂ := fun z ↦ laplaceTrunc f T z * Complex.exp (z * T) * newmanKernel R z
  let z₁ : ℂ := ((-δ : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I
  let z₂ : ℂ := ((-R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I
  let w₁ : ℂ := (R : ℂ) + (R : ℂ) * I
  have hz₁_re : z₁.re = -δ := by simp [z₁]
  have hz₁_im : z₁.im = -R := by simp [z₁]
  have hz₂_re : z₂.re = -R := by simp [z₂]
  have hz₂_im : z₂.im = -R := by simp [z₂]
  have hw₁_re : w₁.re = R := by simp [w₁]
  have hw₁_im : w₁.im = R := by simp [w₁]
  have hcif₁ : rectBoundaryIntegral Φ₁ z₁ w₁ = 2 * (Real.pi : ℂ) * I * G 0 := by
    have hdiff : DifferentiableOn ℂ (fun z ↦ G z * Complex.exp (z * T)) Ω :=
      hG_diff.mul ((differentiable_id.mul_const (T : ℂ)).cexp.differentiableOn)
    simpa only [Φ₁, z₁, w₁, zero_mul, Complex.exp_zero, mul_one] using
      rectBoundaryIntegral_mul_newmanKernel hΩ_open (neg_lt_zero.mpr hδ_pos)
        hR_pos hR_pos hrect_Ω hdiff
  have hcif₂ : rectBoundaryIntegral Φ₂ z₂ w₁ =
      2 * (Real.pi : ℂ) * I * laplaceTrunc f T 0 := by
    have hdiff : DifferentiableOn ℂ (fun z ↦ laplaceTrunc f T z * Complex.exp (z * T)) univ :=
      ((differentiable_laplaceTrunc hf_meas hM_pos hf_bound hT0).mul
        (differentiable_id.mul_const (T : ℂ)).cexp).differentiableOn
    simpa only [Φ₂, z₂, w₁, zero_mul, Complex.exp_zero, mul_one] using
      rectBoundaryIntegral_mul_newmanKernel isOpen_univ (neg_lt_zero.mpr hR_pos)
        hR_pos hR_pos (subset_univ _) hdiff
  have hΦ₁_cont_horiz : ∀ y : ℝ, |y| = R →
      ContinuousOn (fun x : ℝ ↦ Φ₁ (x + y * I)) (Icc (-δ) R) := by
    intro y hy
    have hy_ne : y ≠ 0 := fun h ↦ hR_pos.ne' (by simpa [h] using hy.symm)
    have hsub : ∀ x ∈ Icc (-δ) R, (x : ℂ) + y * I ∈ Ω := fun x hx ↦
      hrect_Ω ⟨by simpa using hx, by simpa using abs_le.mp hy.le⟩
    refine ((hG_diff.continuousOn.comp (by fun_prop) hsub).mul (by fun_prop)).mul ?_
    refine ContinuousOn.add ?_ (by fun_prop)
    refine continuousOn_const.div (by fun_prop) fun x _ h0 ↦ ?_
    have := congrArg Complex.im h0; simp [hy_ne] at this
  have hΦ₂_cont_horiz : ∀ y : ℝ, |y| = R → Continuous (fun x : ℝ ↦ Φ₂ (x + y * I)) := by
    intro y hy
    have hy_ne : y ≠ 0 := fun h ↦ hR_pos.ne' (by simpa [h] using hy.symm)
    have hGT_cont : Continuous (laplaceTrunc f T) :=
      (differentiable_laplaceTrunc hf_meas hM_pos hf_bound hT0).continuous
    refine ((hGT_cont.comp (by fun_prop)).mul (by fun_prop)).mul ?_
    refine Continuous.add ?_ (by fun_prop)
    refine continuous_const.div (by fun_prop) fun x h0 ↦ ?_
    have := congrArg Complex.im h0; simp [hy_ne] at this
  have hΦ₁_cont_vert_R : ContinuousOn (fun y : ℝ ↦ Φ₁ (R + y * I)) (Icc (-R) R) := by
    have hsub : ∀ y ∈ Icc (-R) R, (R : ℂ) + y * I ∈ Ω := fun y _ ↦
      hΩ_half (by simp [hR_pos.le])
    refine ((hG_diff.continuousOn.comp (by fun_prop) hsub).mul (by fun_prop)).mul ?_
    refine ContinuousOn.add ?_ (by fun_prop)
    refine continuousOn_const.div (by fun_prop) fun y _ h0 ↦ ?_
    have := congrArg Complex.re h0; simp [hR_pos.ne'] at this
  have hΦ₂_cont_vert : ∀ x : ℝ, x ≠ 0 → Continuous (fun y : ℝ ↦ Φ₂ (x + y * I)) := by
    intro x hx
    have hGT_cont : Continuous (laplaceTrunc f T) :=
      (differentiable_laplaceTrunc hf_meas hM_pos hf_bound hT0).continuous
    refine ((hGT_cont.comp (by fun_prop)).mul (by fun_prop)).mul ?_
    refine Continuous.add ?_ (by fun_prop)
    refine continuous_const.div (by fun_prop) fun y h0 ↦ ?_
    have := congrArg Complex.re h0; simp [hx] at this
  have hsplit₁ : ∀ y : ℝ, |y| = R →
      (∫ x : ℝ in (-δ)..R, Φ₁ (x + y * I)) =
        (∫ x : ℝ in (-δ)..0, Φ₁ (x + y * I)) + (∫ x : ℝ in (0 : ℝ)..R, Φ₁ (x + y * I)) := by
    intro y hy
    have hc := hΦ₁_cont_horiz y hy
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hR_pos.le)).intervalIntegrable
      (hc.mono (by rw [uIcc_of_le hR_pos.le]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable).symm
  have hsplit₂ : ∀ y : ℝ, |y| = R →
      (∫ x : ℝ in (-R)..R, Φ₂ (x + y * I)) =
        (∫ x : ℝ in (-R)..0, Φ₂ (x + y * I)) + (∫ x : ℝ in (0 : ℝ)..R, Φ₂ (x + y * I)) := by
    intro y hy
    have hc := hΦ₂_cont_horiz y hy
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)).symm
  have hcomb_horiz : ∀ y : ℝ, |y| = R →
      (∫ x : ℝ in (0 : ℝ)..R, Φ₁ (x + y * I)) - (∫ x : ℝ in (0 : ℝ)..R, Φ₂ (x + y * I)) =
        ∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + y * I) - Φ₂ (x + y * I)) := by
    intro y hy
    refine (intervalIntegral.integral_sub ?_ ((hΦ₂_cont_horiz y hy).intervalIntegrable 0 R)).symm
    exact ((hΦ₁_cont_horiz y hy).mono (by
      rw [uIcc_of_le hR_pos.le]; exact Icc_subset_Icc_left (by linarith))).intervalIntegrable
  have hcomb_vert :
      (∫ y : ℝ in (-R)..R, Φ₁ (R + y * I)) - (∫ y : ℝ in (-R)..R, Φ₂ (R + y * I)) =
        ∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I)) := by
    refine (intervalIntegral.integral_sub ?_
      ((hΦ₂_cont_vert R hR_pos.ne').intervalIntegrable (-R) R)).symm
    exact (hΦ₁_cont_vert_R.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
  have hbound_right_horiz : ∀ y : ℝ, |y| = R →
      ‖∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + y * I) - Φ₂ (x + y * I))‖ ≤ 3 * M / R := by
    intro y hy
    have hpt : ∀ x ∈ Ioc (0 : ℝ) R,
        ‖Φ₁ (x + y * I) - Φ₂ (x + y * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have hsub_eq : Φ₁ (x + y * I) - Φ₂ (x + y * I) =
          ((G (x + y * I) - laplaceTrunc f T (x + y * I)) *
            Complex.exp (((x : ℂ) + y * I) * T)) * newmanKernel R (x + y * I) := by
        simp only [Φ₁, Φ₂]; ring
      rw [hsub_eq, norm_mul]
      have hre_pos : 0 < ((x : ℂ) + y * I).re := by simpa using hx.1
      have htail := norm_laplace_tail_mul_exp_le hf_meas hf_bound hG_laplace hT0 hre_pos
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at htail
      have hkern := norm_newmanKernel_horiz_le hR_pos
        (by rw [abs_of_pos hx.1]; exact hx.2) hy
      rw [abs_of_pos hx.1] at hkern
      calc ‖(G (↑x + ↑y * I) - laplaceTrunc f T (↑x + ↑y * I)) *
              Complex.exp ((↑x + ↑y * I) * ↑T)‖ * ‖newmanKernel R (↑x + ↑y * I)‖
        _ ≤ (M / x) * (3 * x / R ^ 2) :=
          mul_le_mul htail hkern (norm_nonneg _) (div_nonneg hM_pos.le hx.1.le)
        _ = 3 * M / R ^ 2 := by field_simp [hx.1.ne']
    calc ‖∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + y * I) - Φ₂ (x + y * I))‖
      _ ≤ (3 * M / R ^ 2) * |R - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
          hpt x (by rwa [uIoc_of_le hR_pos.le] at hx)
      _ = 3 * M / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  have hbound_right_vert :
      ‖∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I))‖ ≤ 6 * M / R := by
    have hpt : ∀ y ∈ Ioc (-R) R, ‖Φ₁ (R + y * I) - Φ₂ (R + y * I)‖ ≤ 3 * M / R ^ 2 := by
      intro y hy
      have hsub_eq : Φ₁ (R + y * I) - Φ₂ (R + y * I) =
          ((G (R + y * I) - laplaceTrunc f T (R + y * I)) *
            Complex.exp (((R : ℂ) + y * I) * T)) * newmanKernel R (R + y * I) := by
        simp only [Φ₁, Φ₂]; ring
      rw [hsub_eq, norm_mul]
      have hre_pos : 0 < ((R : ℂ) + y * I).re := by simpa using hR_pos
      have htail := norm_laplace_tail_mul_exp_le hf_meas hf_bound hG_laplace hT0 hre_pos
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at htail
      have hkern := norm_newmanKernel_vert_le hR_pos (abs_of_pos hR_pos)
        (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      calc ‖(G (↑R + ↑y * I) - laplaceTrunc f T (↑R + ↑y * I)) *
              Complex.exp ((↑R + ↑y * I) * ↑T)‖ * ‖newmanKernel R (↑R + ↑y * I)‖
        _ ≤ (M / R) * (3 / R) := mul_le_mul htail hkern (norm_nonneg _) (by positivity)
        _ = 3 * M / R ^ 2 := by field_simp [hR_pos.ne']
    calc ‖∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I))‖
      _ ≤ (3 * M / R ^ 2) * |R - (-R)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
          hpt y (by rwa [uIoc_of_le (by linarith)] at hy)
      _ = 6 * M / R := by
        have : R - (-R) = 2 * R := by ring
        rw [this, abs_of_pos (by positivity)]; field_simp [hR_pos.ne']; ring
  have hbound_left_horiz₂ : ∀ y : ℝ, |y| = R →
      ‖∫ x : ℝ in (-R)..0, Φ₂ (x + y * I)‖ ≤ 3 * M / R := by
    intro y hy
    have hpt : ∀ x ∈ Ioc (-R) 0, ‖Φ₂ (x + y * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hx_neg
      · have hk0 := norm_newmanKernel_horiz_le hR_pos (x := 0) (by simpa using hR_pos.le) hy
        simp only [abs_zero, mul_zero, zero_div, norm_le_zero_iff] at hk0
        dsimp only [Φ₂]
        rw [hk0, mul_zero, norm_zero]
        positivity
      · simp only [Φ₂]
        rw [norm_mul]
        have hre_neg : ((x : ℂ) + y * I).re < 0 := by simpa using hx_neg
        have htrunc := norm_laplaceTrunc_mul_exp_le hM_pos hf_bound hT0 hre_neg
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero] at htrunc
        have hkern := norm_newmanKernel_horiz_le hR_pos
          (abs_le.mpr ⟨hx.1.le, hx.2.trans hR_pos.le⟩) hy
        have habs_ne : |x| ≠ 0 := abs_ne_zero.mpr hx_neg.ne
        calc ‖laplaceTrunc f T (↑x + ↑y * I) * Complex.exp ((↑x + ↑y * I) * ↑T)‖ *
              ‖newmanKernel R (↑x + ↑y * I)‖
          _ ≤ (M / |x|) * (3 * |x| / R ^ 2) :=
            mul_le_mul htrunc hkern (norm_nonneg _) (by positivity)
          _ = 3 * M / R ^ 2 := by field_simp [habs_ne]
    calc ‖∫ x : ℝ in (-R)..0, Φ₂ (x + y * I)‖
      _ ≤ (3 * M / R ^ 2) * |0 - (-R)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦
          hpt x (by rwa [uIoc_of_le (by linarith)] at hx)
      _ = 3 * M / R := by
        rw [zero_sub, neg_neg, abs_of_pos hR_pos]; field_simp [hR_pos.ne']
  have hbound_left_vert₂ :
      ‖∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I)‖ ≤ 6 * M / R := by
    have hpt : ∀ y ∈ Ioc (-R) R, ‖Φ₂ ((-R : ℝ) + y * I)‖ ≤ 3 * M / R ^ 2 := by
      intro y hy
      simp only [Φ₂]
      rw [norm_mul]
      have hre_neg : (((-R : ℝ) : ℂ) + y * I).re < 0 := by simpa using neg_lt_zero.mpr hR_pos
      have htrunc := norm_laplaceTrunc_mul_exp_le hM_pos hf_bound hT0 hre_neg
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, abs_neg, abs_of_pos hR_pos] at htrunc
      have hkern := norm_newmanKernel_vert_le hR_pos
        (by rw [abs_neg, abs_of_pos hR_pos]) (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      calc ‖laplaceTrunc f T (↑(-R) + ↑y * I) * Complex.exp ((↑(-R) + ↑y * I) * ↑T)‖ *
            ‖newmanKernel R (↑(-R) + ↑y * I)‖
        _ ≤ (M / R) * (3 / R) := mul_le_mul htrunc hkern (norm_nonneg _) (by positivity)
        _ = 3 * M / R ^ 2 := by field_simp [hR_pos.ne']
    calc ‖∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I)‖
      _ ≤ (3 * M / R ^ 2) * |R - (-R)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
          hpt y (by rwa [uIoc_of_le (by linarith)] at hy)
      _ = 6 * M / R := by
        have : R - (-R) = 2 * R := by ring
        rw [this, abs_of_pos (by positivity)]; field_simp [hR_pos.ne']; ring
  have hbound_left_horiz₁ : ∀ y : ℝ, |y| = R →
      ‖∫ x : ℝ in (-δ)..0, Φ₁ (x + y * I)‖ ≤ 3 * C * δ / R ^ 2 * (1 / T) := by
    intro y hy
    let Ψ : ℝ → ℝ := fun x ↦ (3 * C * δ / R ^ 2 / T) * Real.exp (x * T)
    have hΨ_deriv : ∀ x : ℝ, HasDerivAt Ψ ((3 * C * δ / R ^ 2) * Real.exp (x * T)) x := by
      intro x
      have h1 : HasDerivAt (fun u : ℝ ↦ u * T) T x := by
        simpa using (hasDerivAt_id x).mul_const T
      refine (h1.exp.const_mul (3 * C * δ / R ^ 2 / T)).congr_deriv ?_
      field_simp [hT.ne']
    have hcont : Continuous (fun x : ℝ ↦ (3 * C * δ / R ^ 2) * Real.exp (x * T)) := by fun_prop
    have hint_eq : ∫ x in (-δ)..0, (3 * C * δ / R ^ 2) * Real.exp (x * T) = Ψ 0 - Ψ (-δ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hΨ_deriv x)
        (hcont.intervalIntegrable (-δ) 0)
    calc ‖∫ x : ℝ in (-δ)..0, Φ₁ (x + y * I)‖
      _ ≤ ∫ x in (-δ)..0, (3 * C * δ / R ^ 2) * Real.exp (x * T) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
          (hcont.intervalIntegrable (-δ) 0)
        filter_upwards with x hx
        have hzK : (x : ℂ) + y * I ∈ K_left :=
          ⟨by simp [hx.1.le, hx.2], by simpa using abs_le.mp hy.le⟩
        have hG_le := hG_bound_left _ hzK
        have h_abs_x : |x| ≤ δ := abs_le.mpr ⟨hx.1.le, by linarith [hx.2]⟩
        have hkern : ‖newmanKernel R ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * δ / R ^ 2 :=
          (norm_newmanKernel_horiz_le hR_pos (h_abs_x.trans hδ_lt_R.le) hy).trans (by gcongr)
        simp only [Φ₁, norm_mul, Complex.norm_exp]
        have hre : (((x : ℂ) + y * I) * (T : ℂ)).re = x * T := by simp
        rw [hre]
        calc ‖G (↑x + ↑y * I)‖ * Real.exp (x * T) * ‖newmanKernel R (↑x + ↑y * I)‖
          _ = (‖G (↑x + ↑y * I)‖ * ‖newmanKernel R (↑x + ↑y * I)‖) * Real.exp (x * T) := by ring
          _ ≤ (C * (3 * δ / R ^ 2)) * Real.exp (x * T) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hG_le hkern (norm_nonneg _) hC_pos.le) (Real.exp_pos _).le
          _ = (3 * C * δ / R ^ 2) * Real.exp (x * T) := by ring
      _ = Ψ 0 - Ψ (-δ) := hint_eq
      _ = (3 * C * δ / R ^ 2 / T) * (1 - Real.exp (-δ * T)) := by
        simp only [Ψ, zero_mul, Real.exp_zero]; ring
      _ ≤ (3 * C * δ / R ^ 2 / T) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [Real.exp_pos (-δ * T)]
      _ = 3 * C * δ / R ^ 2 * (1 / T) := by ring
  have hbound_left_vert₁ :
      ‖∫ y : ℝ in (-R)..R, Φ₁ ((-δ : ℝ) + y * I)‖ ≤ 2 * R * C * D * Real.exp (-δ * T) := by
    have hpt : ∀ y ∈ Ioc (-R) R,
        ‖Φ₁ ((-δ : ℝ) + y * I)‖ ≤ C * D * Real.exp (-δ * T) := by
      intro y hy
      have hzK : ((-δ : ℝ) : ℂ) + y * I ∈ K_left :=
        ⟨by simp [hδ_pos.le], by simpa using ⟨hy.1.le, hy.2⟩⟩
      have hG_le := hG_bound_left _ hzK
      have hkern : ‖newmanKernel R ((-δ : ℝ) + y * I)‖ ≤ D :=
        norm_newmanKernel_left_delta_le hR_pos hδ_pos (abs_le.mpr ⟨hy.1.le, hy.2⟩)
      simp only [Φ₁, norm_mul, Complex.norm_exp]
      have hre : ((((-δ : ℝ) : ℂ) + y * I) * (T : ℂ)).re = -δ * T := by simp
      rw [hre]
      calc ‖G (↑(-δ) + ↑y * I)‖ * Real.exp (-δ * T) * ‖newmanKernel R (↑(-δ) + ↑y * I)‖
        _ = (‖G (↑(-δ) + ↑y * I)‖ * ‖newmanKernel R (↑(-δ) + ↑y * I)‖) * Real.exp (-δ * T) := by
          ring
        _ ≤ (C * D) * Real.exp (-δ * T) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hG_le hkern (norm_nonneg _) hC_pos.le)
            (Real.exp_pos _).le
    calc ‖∫ y : ℝ in (-R)..R, Φ₁ ((-δ : ℝ) + y * I)‖
      _ ≤ (C * D * Real.exp (-δ * T)) * |R - (-R)| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦
          hpt y (by rwa [uIoc_of_le (by linarith)] at hy)
      _ = 2 * R * C * D * Real.exp (-δ * T) := by
        have : R - (-R) = 2 * R := by ring
        rw [this, abs_of_pos (by positivity)]; ring
  have hdiff_cif :
      2 * (Real.pi : ℂ) * I * (G 0 - laplaceTrunc f T 0) =
        rectBoundaryIntegral Φ₁ z₁ w₁ - rectBoundaryIntegral Φ₂ z₂ w₁ := by
    rw [hcif₁, hcif₂]; ring
  have hy_neg : |-R| = R := by rw [abs_neg, abs_of_pos hR_pos]
  have hy_pos : |R| = R := abs_of_pos hR_pos
  have hdecomp :
      rectBoundaryIntegral Φ₁ z₁ w₁ - rectBoundaryIntegral Φ₂ z₂ w₁ =
      ((∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + (-R : ℝ) * I) - Φ₂ (x + (-R : ℝ) * I))) -
        (∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + R * I) - Φ₂ (x + R * I))) +
        I * (∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I)))) +
      (-(∫ x : ℝ in (-R)..0, Φ₂ (x + (-R : ℝ) * I)) +
        (∫ x : ℝ in (-R)..0, Φ₂ (x + R * I)) +
        I * (∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I))) +
      ((∫ x : ℝ in (-δ)..0, Φ₁ (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..0, Φ₁ (x + R * I)) -
        I * (∫ y : ℝ in (-R)..R, Φ₁ ((-δ : ℝ) + y * I))) := by
    unfold rectBoundaryIntegral
    rw [hz₁_re, hz₁_im, hz₂_re, hz₂_im, hw₁_re, hw₁_im]
    simp only [smul_eq_mul]
    rw [hsplit₁ (-R) hy_neg, hsplit₁ R hy_pos, hsplit₂ (-R) hy_neg, hsplit₂ R hy_pos,
      ← hcomb_horiz (-R) hy_neg, ← hcomb_horiz R hy_pos, ← hcomb_vert]
    ring
  have hnorm_lhs :
      ‖2 * (Real.pi : ℂ) * I * (G 0 - laplaceTrunc f T 0)‖ =
        2 * Real.pi * dist (laplaceTrunc f T 0) (G 0) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, dist_comm, dist_eq_norm]
  have hnorm_rhs :
      ‖rectBoundaryIntegral Φ₁ z₁ w₁ - rectBoundaryIntegral Φ₂ z₂ w₁‖ ≤
        24 * M / R + (6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T)) := by
    rw [hdecomp]
    have b1 := hbound_right_horiz (-R) hy_neg
    have b2 := hbound_right_horiz R hy_pos
    have b3 := hbound_right_vert
    have b4 := hbound_left_horiz₂ (-R) hy_neg
    have b5 := hbound_left_horiz₂ R hy_pos
    have b6 := hbound_left_vert₂
    have b7 := hbound_left_horiz₁ (-R) hy_neg
    have b8 := hbound_left_horiz₁ R hy_pos
    have b9 := hbound_left_vert₁
    have hpart1 :
        ‖(∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + (-R : ℝ) * I) - Φ₂ (x + (-R : ℝ) * I))) -
          (∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + R * I) - Φ₂ (x + R * I))) +
          I * (∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I)))‖ ≤ 12 * M / R := by
      calc _ ≤ ‖(∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + (-R : ℝ) * I) - Φ₂ (x + (-R : ℝ) * I))) -
              (∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + R * I) - Φ₂ (x + R * I)))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I)))‖ := norm_add_le _ _
        _ ≤ ‖∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + (-R : ℝ) * I) - Φ₂ (x + (-R : ℝ) * I))‖ +
            ‖∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + R * I) - Φ₂ (x + R * I))‖ +
            ‖∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I))‖ := by
          rw [norm_mul, norm_I, one_mul]
          linarith [norm_sub_le
            (∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + (-R : ℝ) * I) - Φ₂ (x + (-R : ℝ) * I)))
            (∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + R * I) - Φ₂ (x + R * I)))]
        _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
        _ = 12 * M / R := by ring
    have hpart2 :
        ‖-(∫ x : ℝ in (-R)..0, Φ₂ (x + (-R : ℝ) * I)) +
          (∫ x : ℝ in (-R)..0, Φ₂ (x + R * I)) +
          I * (∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I))‖ ≤ 12 * M / R := by
      calc _ ≤ ‖-(∫ x : ℝ in (-R)..0, Φ₂ (x + (-R : ℝ) * I)) +
              (∫ x : ℝ in (-R)..0, Φ₂ (x + R * I))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I))‖ := norm_add_le _ _
        _ ≤ ‖∫ x : ℝ in (-R)..0, Φ₂ (x + (-R : ℝ) * I)‖ +
            ‖∫ x : ℝ in (-R)..0, Φ₂ (x + R * I)‖ +
            ‖∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I)‖ := by
          rw [norm_mul, norm_I, one_mul]
          have := norm_add_le (-(∫ x : ℝ in (-R)..0, Φ₂ (x + (-R : ℝ) * I)))
            (∫ x : ℝ in (-R)..0, Φ₂ (x + R * I))
          rw [norm_neg] at this
          linarith
        _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
        _ = 12 * M / R := by ring
    have hpart3 :
        ‖(∫ x : ℝ in (-δ)..0, Φ₁ (x + (-R : ℝ) * I)) -
          (∫ x : ℝ in (-δ)..0, Φ₁ (x + R * I)) -
          I * (∫ y : ℝ in (-R)..R, Φ₁ ((-δ : ℝ) + y * I))‖ ≤
            6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T) := by
      calc _ ≤ ‖(∫ x : ℝ in (-δ)..0, Φ₁ (x + (-R : ℝ) * I)) -
              (∫ x : ℝ in (-δ)..0, Φ₁ (x + R * I))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φ₁ ((-δ : ℝ) + y * I))‖ := norm_sub_le _ _
        _ ≤ ‖∫ x : ℝ in (-δ)..0, Φ₁ (x + (-R : ℝ) * I)‖ +
            ‖∫ x : ℝ in (-δ)..0, Φ₁ (x + R * I)‖ +
            ‖∫ y : ℝ in (-R)..R, Φ₁ ((-δ : ℝ) + y * I)‖ := by
          rw [norm_mul, norm_I, one_mul]
          linarith [norm_sub_le (∫ x : ℝ in (-δ)..0, Φ₁ (x + (-R : ℝ) * I))
            (∫ x : ℝ in (-δ)..0, Φ₁ (x + R * I))]
        _ ≤ 3 * C * δ / R ^ 2 * (1 / T) + 3 * C * δ / R ^ 2 * (1 / T) +
            2 * R * C * D * Real.exp (-δ * T) := by linarith
        _ = 6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T) := by ring
    calc _ ≤ ‖((∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + (-R : ℝ) * I) - Φ₂ (x + (-R : ℝ) * I))) -
              (∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + R * I) - Φ₂ (x + R * I))) +
              I * (∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I)))) +
            (-(∫ x : ℝ in (-R)..0, Φ₂ (x + (-R : ℝ) * I)) +
              (∫ x : ℝ in (-R)..0, Φ₂ (x + R * I)) +
              I * (∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I)))‖ +
            ‖(∫ x : ℝ in (-δ)..0, Φ₁ (x + (-R : ℝ) * I)) -
              (∫ x : ℝ in (-δ)..0, Φ₁ (x + R * I)) -
              I * (∫ y : ℝ in (-R)..R, Φ₁ ((-δ : ℝ) + y * I))‖ := norm_add_le _ _
      _ ≤ 12 * M / R + 12 * M / R +
            (6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T)) := by
        linarith [norm_add_le
          ((∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + (-R : ℝ) * I) - Φ₂ (x + (-R : ℝ) * I))) -
            (∫ x : ℝ in (0 : ℝ)..R, (Φ₁ (x + R * I) - Φ₂ (x + R * I))) +
            I * (∫ y : ℝ in (-R)..R, (Φ₁ (R + y * I) - Φ₂ (R + y * I))))
          (-(∫ x : ℝ in (-R)..0, Φ₂ (x + (-R : ℝ) * I)) +
            (∫ x : ℝ in (-R)..0, Φ₂ (x + R * I)) +
            I * (∫ y : ℝ in (-R)..R, Φ₂ ((-R : ℝ) + y * I)))]
      _ = 24 * M / R + (6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T)) := by
        ring
  have hdist_le : dist (laplaceTrunc f T 0) (G 0) ≤
      (24 * M / R) / (2 * Real.pi) +
        (6 * C * δ / R ^ 2 * (1 / T) + 2 * R * C * D * Real.exp (-δ * T)) / (2 * Real.pi) := by
    rw [← add_div, le_div_iff₀' (by positivity : 0 < 2 * Real.pi), ← hnorm_lhs, hdiff_cif]
    exact hnorm_rhs
  linarith

end Erdos241.Tauberian
