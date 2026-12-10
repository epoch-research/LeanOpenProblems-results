/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import Mathlib

/-!
# Uniform abstract Perron transfer on a Siegel–Walfisz rectangle

Main entry points in `Erdos970.Perron`:

* `eventually_sum_le`: for `L = log x` and `T ≥ 4*A+30`, a bounded holomorphic continuation
  on `[1-1/√L,1+1/L] × [-L^T,L^T]` implies `‖∑ n ≤ x, f n‖ ≤ x / L^A`.
* `eventually_sum_le_scale` and `eventually_interval_le`: one threshold depending only on `A`,
  one rectangle, and all real endpoints in `[exp (L/2),exp (2*L)]` simultaneously.
* `hasSum_perron`, `truncated_error`, `norm_vertical_le`: the series–integral interchange,
  quantitative arbitrary-endpoint truncation, and closed-rectangle Cauchy estimate.

The finite Perron kernel section below is adapted to mathlib v4.33.1 from Tau Ceti,
`NumberTheory/ArithmeticDirichletSeries/Perron.lean` (Apache-2.0); it retains the two one-sided
error estimates and their dependencies, not the full source file. The remaining sections derive
the transfer and require no Tau Ceti library or arithmetic input from the original problem.
-/
namespace Erdos970.Perron

open Complex Filter MeasureTheory Topology

open scoped Real

variable {x c : ℝ}

/-- The integrand of the truncated Perron integral: the value of `s ↦ x ^ s / s` at the point
`s = c + i t` of the vertical line `Re s = c`. -/
noncomputable def perronIntegrand (x c t : ℝ) : ℂ :=
  (x : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)

/-- A point of the vertical line `Re s = c` is nonzero as soon as `c` is.  Mathlib's
`Complex.ne_zero_of_re_pos` covers only the positive-real-part case. -/
private theorem ofReal_add_mul_I_ne_zero_of_re (hc : c ≠ 0) (t : ℝ) : (c : ℂ) + t * I ≠ 0 :=
  fun h => hc (by simpa using congrArg Complex.re h)

/-- At the endpoint `x = 1` the Perron integrand is the reciprocal of the point of the line. -/
@[simp]
theorem perronIntegrand_one (c t : ℝ) : perronIntegrand 1 c t = ((c : ℂ) + t * I)⁻¹ := by
  rw [perronIntegrand, Complex.ofReal_one, Complex.one_cpow, inv_eq_one_div]

/-- The modulus of the Perron integrand: the numerator contributes `x ^ c`, independently of the
height, and the denominator the distance from the origin to `c + i t`. -/
theorem norm_perronIntegrand (hx : 0 < x) (c t : ℝ) :
    ‖perronIntegrand x c t‖ = x ^ c / Real.sqrt (c ^ 2 + t ^ 2) := by
  rw [perronIntegrand, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.norm_add_mul_I]
  simp

/-- The Perron integrand is continuous in the height along any vertical line off the imaginary
axis. -/
theorem continuous_perronIntegrand (hx : x ≠ 0) (hc : c ≠ 0) :
    Continuous (perronIntegrand x c) := by
  have hline : Continuous fun t : ℝ => (c : ℂ) + t * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hcpow : Continuous fun s : ℂ => (x : ℂ) ^ s :=
    continuous_iff_continuousAt.2 fun _ => continuousAt_const_cpow (mod_cast hx)
  exact (hcpow.comp hline).div hline fun t => ofReal_add_mul_I_ne_zero_of_re hc t

/-- The Perron integrand is integrable over every bounded piece of a vertical line off the
imaginary axis. -/
theorem intervalIntegrable_perronIntegrand (hx : x ≠ 0) (hc : c ≠ 0) (a b : ℝ) :
    IntervalIntegrable (perronIntegrand x c) volume a b :=
  (continuous_perronIntegrand hx hc).intervalIntegrable a b

/-- The **truncated Perron kernel** of height `T` on the vertical line `Re s = c`: the value of
`(2πi)⁻¹ ∫ x ^ s / s ds` over the segment from `c - iT` to `c + iT`.

The segment is parameterized by `s = c + i t` for `t` in `[-T, T]`, so `ds = i dt` and the
visible prefactor is `(2π)⁻¹` rather than `(2πi)⁻¹`. -/
noncomputable def truncatedPerronKernel (x c T : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -T..T, perronIntegrand x c t

/-- On the line `Re s = c` off the imaginary axis, the map
`t ↦ arctan (t / c) - (i / 2) * log (c ^ 2 + t ^ 2)` is a primitive of the Perron integrand at
`x = 1`; its real part contributes the arctangent and its imaginary part cancels over a symmetric
interval. -/
private theorem hasDerivAt_perronPrimitive (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => (Real.arctan (u / c) : ℂ) - I / 2 * (Real.log (c ^ 2 + u ^ 2) : ℂ))
      (perronIntegrand 1 c t) t := by
  have hpos : (0 : ℝ) < c ^ 2 + t ^ 2 := by positivity
  have harctan : HasDerivAt (fun u : ℝ => Real.arctan (u / c)) (c / (c ^ 2 + t ^ 2)) t := by
    have h := ((hasDerivAt_id t).div_const c).arctan
    simp only [id_eq] at h
    convert h using 1
    field_simp
  have hlog : HasDerivAt (fun u : ℝ => Real.log (c ^ 2 + u ^ 2)) (2 * t / (c ^ 2 + t ^ 2)) t := by
    have hsq : HasDerivAt (fun u : ℝ => c ^ 2 + u ^ 2) (2 * t) t :=
      ((hasDerivAt_pow 2 t).const_add (c ^ 2)).congr_deriv (by norm_num)
    exact hsq.log hpos.ne'
  have h := harctan.ofReal_comp.sub (hlog.ofReal_comp.const_mul (I / 2))
  refine h.congr_deriv ?_
  have hne : ((c : ℂ) + t * I) ≠ 0 := ofReal_add_mul_I_ne_zero_of_re hc t
  have hposC : ((c : ℂ) ^ 2 + (t : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by exact_mod_cast hpos.ne' : ((c ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0)
  rw [perronIntegrand_one]
  refine eq_inv_of_mul_eq_one_left ?_
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The exact value of the truncated Perron kernel at the endpoint `x = 1`. -/
theorem truncatedPerronKernel_one (hc : c ≠ 0) (T : ℝ) :
    truncatedPerronKernel 1 c T = (π⁻¹ * Real.arctan (T / c) : ℝ) := by
  have hint : (∫ t in -T..T, perronIntegrand 1 c t)
      = ((Real.arctan (T / c) : ℂ) - I / 2 * (Real.log (c ^ 2 + T ^ 2) : ℂ))
        - ((Real.arctan (-T / c) : ℂ) - I / 2 * (Real.log (c ^ 2 + (-T) ^ 2) : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_perronPrimitive hc u)
      (intervalIntegrable_perronIntegrand one_ne_zero hc _ _)
  rw [truncatedPerronKernel, hint, neg_div, Real.arctan_neg, neg_sq]
  have hpi : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-!
### Moving the segment sideways

The estimates below all rest on the same device: the integral of `x ^ s / s` over the boundary of
a rectangle vanishes when the origin is outside it, so the segment of integration may be pushed
horizontally at the cost of the two horizontal sides.  The material of this section is the book
keeping that device needs: the integrand as a function of `s`, its size on horizontal and
vertical sides, and the integral of `x ^ σ` that bounds a horizontal side.
-/

variable {T a b : ℝ}

/-- The Perron integrand as a function of the complex variable: `s ↦ x ^ s / s`, of which
`Erdos970.Perron.perronIntegrand` is the restriction to a vertical line. -/
private noncomputable def perronFn (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s / s

private theorem perronIntegrand_eq_perronFn (x c t : ℝ) :
    perronIntegrand x c t = perronFn x ((c : ℂ) + t * I) := rfl

private theorem perronFn_one (s : ℂ) : perronFn 1 s = s⁻¹ := by
  rw [perronFn, Complex.ofReal_one, Complex.one_cpow, inv_eq_one_div]

/-- A point of the horizontal line `Im s = T` is nonzero as soon as `T` is. -/
private theorem ofReal_add_mul_I_ne_zero_of_im (hT : T ≠ 0) (σ : ℝ) : (σ : ℂ) + T * I ≠ 0 :=
  fun h => hT (by simpa using congrArg Complex.im h)

private theorem norm_perronFn (hx : 0 < x) (s : ℂ) : ‖perronFn x s‖ = x ^ s.re / ‖s‖ := by
  rw [perronFn, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]

private theorem norm_perronFn_le_re (hx : 0 < x) {s : ℂ} (hs : s.re ≠ 0) :
    ‖perronFn x s‖ ≤ x ^ s.re / |s.re| := by
  rw [norm_perronFn hx]
  gcongr
  exact Complex.abs_re_le_norm s

private theorem norm_perronFn_le_im (hx : 0 < x) {s : ℂ} (hs : s.im ≠ 0) :
    ‖perronFn x s‖ ≤ x ^ s.re / |s.im| := by
  rw [norm_perronFn hx]
  gcongr
  exact Complex.abs_im_le_norm s

private theorem differentiable_ofReal_cpow (hx : x ≠ 0) :
    Differentiable ℂ fun s : ℂ => (x : ℂ) ^ s :=
  differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.2 hx))

private theorem differentiableAt_perronFn (hx : x ≠ 0) {s : ℂ} (hs : s ≠ 0) :
    DifferentiableAt ℂ (perronFn x) s :=
  ((differentiable_ofReal_cpow hx) s).div differentiableAt_id hs

private theorem continuous_perronFn_comp (hx : x ≠ 0) {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t, g t ≠ 0) : Continuous fun t => perronFn x (g t) :=
  (((differentiable_ofReal_cpow hx).continuous).comp hg).div hg hg0

private theorem intervalIntegrable_perronFn_comp (hx : x ≠ 0) {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t, g t ≠ 0) (u v : ℝ) :
    IntervalIntegrable (fun t => perronFn x (g t)) volume u v :=
  (continuous_perronFn_comp hx hg hg0).intervalIntegrable u v

private theorem continuous_horizontalLine (T : ℝ) : Continuous fun σ : ℝ => (σ : ℂ) + T * I :=
  Complex.continuous_ofReal.add continuous_const

private theorem continuous_verticalLine (c : ℝ) : Continuous fun t : ℝ => (c : ℂ) + t * I :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

/-- The integral of `σ ↦ x ^ σ` along a horizontal side, in closed form. -/
private theorem integral_rpow_const_base (hx : 0 < x) (hx1 : x ≠ 1) (a b : ℝ) :
    (∫ σ in a..b, x ^ σ) = (x ^ b - x ^ a) / Real.log x := by
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun u : ℝ => x ^ u / Real.log x) (x ^ σ) σ := fun σ => by
    refine (((hasDerivAt_id σ).const_rpow hx).div_const (Real.log x)).congr_deriv ?_
    simp only [id_eq]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
    ((Real.continuous_const_rpow hx.ne').intervalIntegrable a b), sub_div]

/-- A horizontal side of the rectangle contributes at most `|T|⁻¹` times the integral of
`x ^ σ`. -/
private theorem norm_integral_perronFn_horizontal_le (hx : 0 < x) (hT : T ≠ 0) (hab : a ≤ b) :
    ‖∫ σ in a..b, perronFn x ((σ : ℂ) + T * I)‖ ≤ (∫ σ in a..b, x ^ σ) / |T| := by
  rw [← intervalIntegral.integral_div]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall fun σ _ => ?_)
    (((Real.continuous_const_rpow hx.ne').div_const _).intervalIntegrable a b)
  simpa using norm_perronFn_le_im hx (s := (σ : ℂ) + T * I) (by simpa using hT)

/-- A vertical side of the rectangle contributes at most its length times `x ^ c / |c|`. -/
private theorem norm_integral_perronFn_vertical_le (hx : 0 < x) (hc : c ≠ 0) (hT : 0 ≤ T) :
    ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖ ≤ x ^ c / |c| * (2 * T) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => perronFn x ((c : ℂ) + t * I)) (C := x ^ c / |c|) (a := -T) (b := T)
    fun t _ => by simpa using norm_perronFn_le_re hx (s := (c : ℂ) + t * I) (by simpa using hc)
  -- `norm_integral_le_of_norm_le_const` measures the segment by `|b - a|`; here that is `2 * T`.
  have hlen : |T - -T| = 2 * T := by
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith : (0 : ℝ) ≤ T + T)]
    ring
  rwa [hlen] at h

/-- The Cauchy–Goursat theorem for the rectangle with horizontal sides at heights `±T` and
vertical sides at abscissae `a` and `b`, in the parameterization used throughout this file. -/
private theorem integral_perronRectangle_eq_zero (f : ℂ → ℂ) (a b T : ℝ)
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc (-T) T)) :
    ((∫ σ in a..b, f ((σ : ℂ) + (-T : ℝ) * I)) - ∫ σ in a..b, f ((σ : ℂ) + (T : ℝ) * I))
        + I * (∫ t in (-T)..T, f ((b : ℂ) + t * I)) - I * ∫ t in (-T)..T, f ((a : ℂ) + t * I)
      = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩
    (by simpa using hf)
  simpa [smul_eq_mul] using h

private theorem norm_I_mul (z : ℂ) : ‖I * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_I, one_mul]

/-- The triangle inequality in the shape in which the three surviving sides of the rectangle are
combined: two horizontal sides and one vertical one. -/
private theorem norm_sub_add_I_mul_le (u v w : ℂ) : ‖u - v + I * w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_I_mul]
  gcongr
  exact norm_sub_le u v

/-!
### Below the endpoint

For `x < 1` the function `x ^ s` decays as `Re s` grows, so the segment may be pushed to the line
`Re s = B` with `B → ∞`.  The far side then vanishes in the limit and only the two horizontal
sides survive; each of them is at most `x ^ c / (T * |log x|)`.
-/

private theorem norm_integral_perronFn_le_of_lt_one (hx : 0 < x) (hx1 : x < 1) (hc : 0 < c)
    (hT : 0 < T) :
    ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖ ≤ 2 * (x ^ c / (T * |Real.log x|)) := by
  have hlogneg : Real.log x < 0 := Real.log_neg hx hx1
  have hL : 0 < |Real.log x| := abs_pos.2 hlogneg.ne
  have key : ∀ B, c ≤ B → ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖
      ≤ 2 * (x ^ c / (T * |Real.log x|)) + x ^ B / c * (2 * T) := by
    intro B hcB
    have hB0 : 0 < B := lt_of_lt_of_le hc hcB
    have hdiff : DifferentiableOn ℂ (perronFn x) (Set.uIcc c B ×ℂ Set.uIcc (-T) T) := by
      intro s hs
      refine (differentiableAt_perronFn hx.ne' ?_).differentiableWithinAt
      have hre : s.re ∈ Set.uIcc c B := hs.1
      rw [Set.uIcc_of_le hcB] at hre
      have hpos : 0 < s.re := lt_of_lt_of_le hc hre.1
      exact fun h0 => by simp [h0] at hpos
    have hcauchy := integral_perronRectangle_eq_zero (perronFn x) c B T hdiff
    -- Cauchy's theorem rewrites the segment as the far side plus the two horizontal sides.
    have hsplit : I * ∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)
        = ((∫ σ in c..B, perronFn x ((σ : ℂ) + (-T : ℝ) * I))
            - ∫ σ in c..B, perronFn x ((σ : ℂ) + (T : ℝ) * I))
          + I * ∫ t in (-T)..T, perronFn x ((B : ℂ) + t * I) := by
      linear_combination -hcauchy
    have hhoriz : ∀ u : ℝ, u ≠ 0 → |u| = T →
        ‖∫ σ in c..B, perronFn x ((σ : ℂ) + u * I)‖ ≤ x ^ c / (T * |Real.log x|) := by
      intro u hu habs
      refine (norm_integral_perronFn_horizontal_le hx hu hcB).trans ?_
      -- `log x` is negative here, so moving to `|log x|` also swaps the two powers.
      have hflip : (x ^ B - x ^ c) / Real.log x = (x ^ c - x ^ B) / |Real.log x| := by
        rw [abs_of_neg hlogneg]
        ring
      rw [habs, integral_rpow_const_base hx hx1.ne, hflip]
      have hxB : 0 ≤ x ^ B := Real.rpow_nonneg hx.le B
      calc (x ^ c - x ^ B) / |Real.log x| / T ≤ x ^ c / |Real.log x| / T := by
            gcongr
            linarith
        _ = x ^ c / (T * |Real.log x|) := by ring
    have hfar : ‖∫ t in (-T)..T, perronFn x ((B : ℂ) + t * I)‖ ≤ x ^ B / c * (2 * T) := by
      refine (norm_integral_perronFn_vertical_le hx hB0.ne' hT.le).trans ?_
      rw [abs_of_pos hB0]
      gcongr
    rw [← norm_I_mul (∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)), hsplit]
    refine (norm_sub_add_I_mul_le _ _ _).trans ?_
    have h₁ := hhoriz (-T) (neg_ne_zero.2 hT.ne') (by rw [abs_neg, abs_of_pos hT])
    have h₂ := hhoriz T hT.ne' (abs_of_pos hT)
    linarith
  have hlim : Tendsto (fun B : ℝ => 2 * (x ^ c / (T * |Real.log x|)) + x ^ B / c * (2 * T)) atTop
      (𝓝 (2 * (x ^ c / (T * |Real.log x|)))) := by
    have h0 : Tendsto (fun B : ℝ => x ^ B) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one x (by linarith) hx1
    simpa using tendsto_const_nhds.add ((h0.div_const c).mul tendsto_const_nhds)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨c, key⟩)

/-- **Below the endpoint the truncated Perron kernel is small.**  For `0 < x < 1` it differs from
`0` by at most `x ^ c / (π * T * |log x|)`. -/
theorem norm_truncatedPerronKernel_le_of_lt_one (hx : 0 < x) (hx1 : x < 1) (hc : 0 < c)
    (hT : 0 < T) : ‖truncatedPerronKernel x c T‖ ≤ x ^ c / (π * T * |Real.log x|) := by
  have hL : 0 < |Real.log x| := abs_pos.2 (Real.log_neg hx hx1).ne
  have hnorm : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [truncatedPerronKernel, norm_mul, hnorm]
  simp only [perronIntegrand_eq_perronFn]
  calc (2 * π)⁻¹ * ‖∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)‖
      ≤ (2 * π)⁻¹ * (2 * (x ^ c / (T * |Real.log x|))) := by
        gcongr
        exact norm_integral_perronFn_le_of_lt_one hx hx1 hc hT
    _ = x ^ c / (π * T * |Real.log x|) := by
        have hπ : π ≠ 0 := Real.pi_ne_zero
        have hT' : T ≠ 0 := hT.ne'
        have hL' : |Real.log x| ≠ 0 := hL.ne'
        field_simp

/-!
### Above the endpoint

For `x > 1` the function `x ^ s` decays as `Re s` decreases, so the segment is pushed to the left
instead.  That move crosses the pole of `x ^ s / s` at the origin.  Rather than invoke a residue
theorem, the integrand is split as `(x ^ s - 1) / s + 1 / s`: the first summand extends across the
origin as `dslope`, so Cauchy's theorem applies to it verbatim, and the second is integrated in
closed form, its four sides contributing the four arctangents that add up to `2 π i`.
-/

private theorem arctan_div_add_arctan_div (ha : 0 < a) (hb : 0 < b) :
    Real.arctan (a / b) + Real.arctan (b / a) = π / 2 := by
  rw [← inv_div a b, Real.arctan_inv_of_pos (by positivity)]
  ring

/-- The Perron integrand with its pole removed: `s ↦ (x ^ s - 1) / s`, given the value `log x` at
the origin.  Off the origin it is the difference of the integrands at `x` and at `1`. -/
private noncomputable def perronDslope (x : ℝ) : ℂ → ℂ := dslope (fun s : ℂ => (x : ℂ) ^ s) 0

private theorem perronDslope_eq_sub {s : ℂ} (hs : s ≠ 0) :
    perronDslope x s = perronFn x s - perronFn 1 s := by
  rw [perronDslope, dslope_of_ne _ hs, slope_def_field, perronFn_one, perronFn, Complex.cpow_zero,
    sub_zero, sub_div, one_div]

private theorem differentiable_perronDslope (hx : x ≠ 0) : Differentiable ℂ (perronDslope x) := by
  rw [perronDslope, ← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2
    (differentiable_ofReal_cpow hx).differentiableOn

private theorem integral_perronDslope_comp (hx : 0 < x) {g : ℝ → ℂ} (hg : Continuous g)
    (hg0 : ∀ t, g t ≠ 0) (u v : ℝ) :
    (∫ t in u..v, perronDslope x (g t))
      = (∫ t in u..v, perronFn x (g t)) - ∫ t in u..v, perronFn 1 (g t) := by
  rw [← intervalIntegral.integral_sub (intervalIntegrable_perronFn_comp hx.ne' hg hg0 u v)
    (intervalIntegrable_perronFn_comp one_ne_zero hg hg0 u v)]
  exact intervalIntegral.integral_congr fun t _ => perronDslope_eq_sub (hg0 t)

/-- A vertical side contributes `2 arctan (T / c)` to the integral of `1 / s`. -/
private theorem integral_perronFn_one_vertical (hc : c ≠ 0) (T : ℝ) :
    (∫ t in (-T)..T, perronFn 1 ((c : ℂ) + t * I)) = 2 * Real.arctan (T / c) := by
  have h := truncatedPerronKernel_one hc T
  rw [truncatedPerronKernel] at h
  simp only [perronIntegrand_eq_perronFn] at h
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by simp
  have h' := congrArg (fun z : ℂ => ((2 * π : ℝ) : ℂ) * z) h
  simp only [← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at h'
  rw [h']
  have hπ : (π : ℂ) ≠ 0 := mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- The two horizontal sides contribute the two remaining arctangents to the integral of
`1 / s`. -/
private theorem integral_perronFn_one_horizontal_diff (hT : T ≠ 0) (a b : ℝ) :
    ((∫ σ in a..b, perronFn 1 ((σ : ℂ) + (-T : ℝ) * I))
        - ∫ σ in a..b, perronFn 1 ((σ : ℂ) + (T : ℝ) * I))
      = 2 * I * ((Real.arctan (b / T) : ℂ) - (Real.arctan (a / T) : ℂ)) := by
  have hcont : ∀ u : ℝ, u ≠ 0 →
      IntervalIntegrable (fun σ : ℝ => perronFn 1 ((σ : ℂ) + u * I)) volume a b := fun u hu =>
    intervalIntegrable_perronFn_comp one_ne_zero (continuous_horizontalLine u)
      (ofReal_add_mul_I_ne_zero_of_im hu) a b
  rw [← intervalIntegral.integral_sub (hcont _ (neg_ne_zero.2 hT)) (hcont _ hT)]
  have hderiv : ∀ σ : ℝ, HasDerivAt (fun u : ℝ => 2 * I * (Real.arctan (u / T) : ℂ))
      (perronFn 1 ((σ : ℂ) + (-T : ℝ) * I) - perronFn 1 ((σ : ℂ) + (T : ℝ) * I)) σ := by
    intro σ
    have harctan : HasDerivAt (fun u : ℝ => Real.arctan (u / T)) (T / (T ^ 2 + σ ^ 2)) σ := by
      have h := ((hasDerivAt_id σ).div_const T).arctan
      simp only [id_eq] at h
      refine h.congr_deriv ?_
      field_simp
    refine (harctan.ofReal_comp.const_mul (2 * I)).congr_deriv ?_
    have hne₁ : ((σ : ℂ) + -(T : ℂ) * I) ≠ 0 := by
      simpa using ofReal_add_mul_I_ne_zero_of_im (neg_ne_zero.2 hT) σ
    have hne₂ : ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := ofReal_add_mul_I_ne_zero_of_im hT σ
    have hsq : ((T : ℂ) ^ 2 + (σ : ℂ) ^ 2) ≠ 0 := by
      have h : (0 : ℝ) < T ^ 2 + σ ^ 2 := by positivity
      simpa using Complex.ofReal_ne_zero.2 h.ne'
    have key : ((σ : ℂ) + -(T : ℂ) * I) * ((σ : ℂ) + (T : ℂ) * I) = (T : ℂ) ^ 2 + (σ : ℂ) ^ 2 := by
      linear_combination (-(T : ℂ) ^ 2) * Complex.I_sq
    rw [perronFn_one, perronFn_one]
    push_cast
    rw [inv_sub_inv hne₁ hne₂, key]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hderiv σ)
    (((hcont _ (neg_ne_zero.2 hT)).sub (hcont _ hT)))]
  ring

private theorem norm_integral_perronFn_sub_two_pi_le_of_one_lt (hx1 : 1 < x) (hc : 0 < c)
    (hT : 0 < T) :
    ‖(∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π‖
      ≤ 2 * (x ^ c / (T * |Real.log x|)) := by
  have hx : 0 < x := lt_trans zero_lt_one hx1
  have hL : |Real.log x| = Real.log x := abs_of_pos (Real.log_pos hx1)
  have key : ∀ B, c ≤ B → ‖(∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π‖
      ≤ 2 * (x ^ c / (T * |Real.log x|)) + x ^ (-B) / c * (2 * T) := by
    intro B hcB
    have hB0 : 0 < B := lt_of_lt_of_le hc hcB
    have hab : (-B : ℝ) ≤ c := by linarith
    have hcauchy := integral_perronRectangle_eq_zero (perronDslope x) (-B) c T
      (differentiable_perronDslope hx.ne').differentiableOn
    -- Split the entire integrand into the integrand at `x` and the integrand at `1`.
    rw [integral_perronDslope_comp hx (continuous_horizontalLine (-T))
        (ofReal_add_mul_I_ne_zero_of_im (neg_ne_zero.2 hT.ne')),
      integral_perronDslope_comp hx (continuous_horizontalLine T)
        (ofReal_add_mul_I_ne_zero_of_im hT.ne'),
      integral_perronDslope_comp hx (continuous_verticalLine c)
        (ofReal_add_mul_I_ne_zero_of_re hc.ne'),
      integral_perronDslope_comp hx (continuous_verticalLine (-B))
        (ofReal_add_mul_I_ne_zero_of_re (neg_ne_zero.2 hB0.ne'))] at hcauchy
    -- The four sides of the integrand at `1` contribute the residue `2 π i`.
    have e₁ := integral_perronFn_one_horizontal_diff hT.ne' (-B) c
    have e₂ := integral_perronFn_one_vertical hc.ne' T
    have e₃ := integral_perronFn_one_vertical (neg_ne_zero.2 hB0.ne') T
    have hres : 2 * I * ((Real.arctan (c / T) : ℂ) - (Real.arctan (-B / T) : ℂ))
        + I * (2 * (Real.arctan (T / c) : ℂ)) - I * (2 * (Real.arctan (T / -B) : ℂ))
        = 2 * π * I := by
      have hA : ((Real.arctan (c / T) : ℝ) : ℂ) + ((Real.arctan (T / c) : ℝ) : ℂ)
          = (π : ℂ) / 2 := by
        rw [← Complex.ofReal_add, arctan_div_add_arctan_div hc hT]
        push_cast
        ring
      have hB : ((Real.arctan (B / T) : ℝ) : ℂ) + ((Real.arctan (T / B) : ℝ) : ℂ)
          = (π : ℂ) / 2 := by
        rw [← Complex.ofReal_add, arctan_div_add_arctan_div hB0 hT]
        push_cast
        ring
      rw [neg_div, Real.arctan_neg, div_neg, Real.arctan_neg]
      simp only [Complex.ofReal_neg]
      linear_combination (2 * I) * hA + (2 * I) * hB
    have hmain : I * ((∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π)
        = (∫ σ in (-B)..c, perronFn x ((σ : ℂ) + (T : ℝ) * I))
          - (∫ σ in (-B)..c, perronFn x ((σ : ℂ) + (-T : ℝ) * I))
          + I * ∫ t in (-T)..T, perronFn x (((-B : ℝ) : ℂ) + t * I) := by
      linear_combination hcauchy + e₁ + I * e₂ - I * e₃ + hres
    have hhoriz : ∀ u : ℝ, u ≠ 0 → |u| = T →
        ‖∫ σ in (-B)..c, perronFn x ((σ : ℂ) + u * I)‖ ≤ x ^ c / (T * |Real.log x|) := by
      intro u hu habs
      refine (norm_integral_perronFn_horizontal_le hx hu hab).trans ?_
      rw [habs, hL, integral_rpow_const_base hx hx1.ne']
      have hxB : 0 < x ^ (-B) := Real.rpow_pos_of_pos hx _
      have hlog : 0 < Real.log x := Real.log_pos hx1
      calc (x ^ c - x ^ (-B)) / Real.log x / T ≤ x ^ c / Real.log x / T := by
            gcongr
            linarith
        _ = x ^ c / (T * Real.log x) := by ring
    have hfar : ‖∫ t in (-T)..T, perronFn x (((-B : ℝ) : ℂ) + t * I)‖
        ≤ x ^ (-B) / c * (2 * T) := by
      refine (norm_integral_perronFn_vertical_le hx (neg_ne_zero.2 hB0.ne') hT.le).trans ?_
      rw [abs_neg, abs_of_pos hB0]
      gcongr
    rw [← norm_I_mul ((∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π), hmain]
    refine (norm_sub_add_I_mul_le _ _ _).trans ?_
    have h₁ := hhoriz (-T) (neg_ne_zero.2 hT.ne') (by rw [abs_neg, abs_of_pos hT])
    have h₂ := hhoriz T hT.ne' (abs_of_pos hT)
    linarith
  have hlim : Tendsto (fun B : ℝ => 2 * (x ^ c / (T * |Real.log x|)) + x ^ (-B) / c * (2 * T))
      atTop (𝓝 (2 * (x ^ c / (T * |Real.log x|)))) := by
    have h0 : Tendsto (fun B : ℝ => x ^ (-B)) atTop (𝓝 0) := by
      refine (tendsto_rpow_atTop_of_base_gt_one x hx1).inv_tendsto_atTop.congr fun B => ?_
      rw [Pi.inv_apply, ← Real.rpow_neg hx.le]
    simpa using tendsto_const_nhds.add ((h0.div_const c).mul tendsto_const_nhds)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨c, key⟩)

/-- **Above the endpoint the truncated Perron kernel is close to one.**  For `1 < x` it differs
from `1` by at most `x ^ c / (π * T * |log x|)`. -/
theorem norm_truncatedPerronKernel_sub_one_le_of_one_lt (hx1 : 1 < x) (hc : 0 < c) (hT : 0 < T) :
    ‖truncatedPerronKernel x c T - 1‖ ≤ x ^ c / (π * T * |Real.log x|) := by
  have hL : 0 < |Real.log x| := abs_pos.2 (Real.log_pos hx1).ne'
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by simp
  have hnorm : ‖((2 * π : ℝ) : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hrw : truncatedPerronKernel x c T - 1
      = ((2 * π : ℝ) : ℂ)⁻¹ * ((∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π) := by
    have hcancel : ((2 * π : ℝ) : ℂ)⁻¹ * (2 * (π : ℂ)) = 1 := by
      -- The factor `2 * π` reaches the goal built up in `ℂ`, not pushed through the coercion.
      have hcast : (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, inv_mul_cancel₀ hpi]
    rw [truncatedPerronKernel]
    simp only [perronIntegrand_eq_perronFn]
    rw [mul_sub, hcancel]
  rw [hrw, norm_mul, hnorm]
  calc (2 * π)⁻¹ * ‖(∫ t in (-T)..T, perronFn x ((c : ℂ) + t * I)) - 2 * π‖
      ≤ (2 * π)⁻¹ * (2 * (x ^ c / (T * |Real.log x|))) := by
        gcongr
        exact norm_integral_perronFn_sub_two_pi_le_of_one_lt hx1 hc hT
    _ = x ^ c / (π * T * |Real.log x|) := by
        have hπ : π ≠ 0 := Real.pi_ne_zero
        have hT' : T ≠ 0 := hT.ne'
        have hL' : |Real.log x| ≠ 0 := hL.ne'
        field_simp

end Erdos970.Perron

/-! An explicit absolute Dirichlet mass estimate near abscissa one. -/
namespace Erdos970.Perron
open Real Filter

noncomputable def mass (f : ℕ → ℂ) (c : ℝ) (n : ℕ) : ℝ := ‖f n‖ / (n : ℝ) ^ c

/-- Only positivity of the integral-test remainder in mathlib's zeta asymptotics is needed. -/
private theorem pseries_le {s : ℝ} (hs : 1 < s) :
    (∑' n : ℕ, 1 / (n : ℝ) ^ s) ≤ 1 + 1 / (s - 1) := by
  have hp := ZetaAsymptotics.zeta_limit_aux1 hs
  have hn : 0 ≤ ZetaAsymptotics.termTSum s :=
    tsum_nonneg fun n => ZetaAsymptotics.term_nonneg (n+1) s
  rw [(Real.summable_one_div_nat_rpow.mpr hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0), div_zero, zero_add,
    Nat.cast_add_one]
  nlinarith

/-- Uniform `O(L²)` absolute mass on the line `1+1/L`. No convergence of `f` is assumed. -/
theorem mass_bound {L : ℝ} (hL : 1 ≤ L) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ 2 * log (2 + (n : ℝ))) :
    Summable (mass f (1 + 1/L)) ∧ (∑' n, mass f (1 + 1/L) n) ≤ 48 * L^2 := by
  let d := 1 / (2 * L)
  have hLp : 0 < L := by linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by dsimp [d]; apply (div_le_iff₀ (by positivity)).2; linarith
  have heq : 1 + 1/L = (1+d) + d := by dsimp [d]; ring
  let g (n : ℕ) := (6/d) * (1/(n:ℝ)^(1+d))
  have hg : Summable g := (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1+d)).mul_left _
  have hle (n : ℕ) : mass f (1+1/L) n ≤ g n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [mass,g,Real.zero_rpow (show 1+d ≠ 0 by linarith),
        Real.zero_rpow (show 1+L⁻¹ ≠ 0 by positivity)]
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn0 : 0 < (n:ℝ) := by positivity
    have hpow := Real.one_le_rpow hn1 hd.le
    have hlog : log (2+(n:ℝ)) ≤ 2 + (n:ℝ)^d / d := by
      calc log (2+(n:ℝ)) ≤ log (3*(n:ℝ)) := Real.log_le_log (by positivity) (by linarith)
        _ = log 3 + log n := Real.log_mul (by norm_num) hn0.ne'
        _ ≤ _ := add_le_add (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)])
          (Real.log_le_rpow_div hn0.le hd)
    have hf' : ‖f n‖ ≤ (6/d) * (n:ℝ)^d := by
      have h1 : 1 ≤ (n:ℝ)^d / d := (le_div_iff₀ hd).2 (by linarith)
      calc ‖f n‖ ≤ 2 * (2 + (n:ℝ)^d / d) := (hf n).trans (by gcongr)
        _ ≤ 6 * ((n:ℝ)^d / d) := by linarith
        _ = _ := by ring
    rw [mass, heq, Real.rpow_add hn0]
    calc ‖f n‖ / ((n:ℝ)^(1+d)*(n:ℝ)^d) ≤ ((6/d)*(n:ℝ)^d) / ((n:ℝ)^(1+d)*(n:ℝ)^d) := by gcongr
      _ = g n := by dsimp [g]; field_simp [ne_of_gt (Real.rpow_pos_of_pos hn0 d)]
  have hmass := hg.of_nonneg_of_le (fun n => by dsimp [mass]; positivity) hle
  refine ⟨hmass, (hmass.tsum_le_tsum hle hg).trans ?_⟩
  dsimp only [g]
  rw [tsum_mul_left]
  have hz := pseries_le (by linarith : 1 < 1+d)
  rw [add_sub_cancel_left] at hz
  calc (6/d) * (∑' n : ℕ, 1/(n:ℝ)^(1+d)) ≤ (6/d) * (1+1/d) := by gcongr
    _ ≤ 48 * L^2 := by dsimp [d]; field_simp; nlinarith

end Erdos970.Perron

namespace Erdos970.Perron
open Complex MeasureTheory Filter
open scoped Real

/-- The normalized integral on the right vertical side, with real height parameter. -/
noncomputable def vertical (F : ℂ → ℂ) (x c H : ℝ) : ℂ :=
  ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in -H..H, F ((c:ℂ) + t*I) * perronIntegrand x c t

/-- Term-by-term truncated Perron integration, with the summability hypothesis made explicit. -/
theorem hasSum_perron {f : ℕ → ℂ} (hf0 : f 0 = 0) {x c : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hm : Summable (mass f c)) (H : ℝ) :
    HasSum (fun n : ℕ => f n * truncatedPerronKernel (x/n) c H) (vertical (LSeries f) x c H) := by
  let s (t : ℝ) := (c:ℂ) + t*I
  let U (n : ℕ) (t : ℝ) := f n * perronIntegrand (x/n) c t
  have hterm (n : ℕ) (t : ℝ) : U n t = LSeries.term f (s t) n * perronIntegrand x c t := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [U,hf0]
    · rw [LSeries.term_of_ne_zero hn]
      simp only [U, perronIntegrand, Complex.ofReal_div]
      rw [Complex.div_cpow_ofReal_nonneg hx.le (Nat.cast_nonneg n)]
      simp only [s,Complex.ofReal_natCast]
      ring
  have hmass (n : ℕ) (t : ℝ) : ‖LSeries.term f (s t) n‖ ≤ mass f c n := by
    rw [LSeries.norm_term_eq]; split
    · dsimp [mass]; positivity
    · simp [mass,s]
  have hint (t : ℝ) : ‖perronIntegrand x c t‖ ≤ x^c / c := by
    rw [norm_perronIntegrand hx]
    gcongr
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  have hcont (n : ℕ) : Continuous (U n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [U,hf0] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · exact continuous_const.mul (continuous_perronIntegrand (div_ne_zero hx.ne' (by exact_mod_cast hn)) hc.ne')
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (F := U)
    (a := -H) (b := H) (μ := volume)
    (f := fun t => LSeries f (s t) * perronIntegrand x c t)
    (fun n _ => mass f c n * (x^c/c)) (fun n => (hcont n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun t _ => by rw [hterm,norm_mul]; exact mul_le_mul (hmass n t) (hint t) (norm_nonneg _) (by dsimp [mass]; positivity))
    (ae_of_all _ fun _ _ => hm.mul_right _)
    (intervalIntegrable_const)
    (ae_of_all _ fun t _ =>
      ((hm.of_norm_bounded (fun n => hmass n t)).hasSum.mul_right (perronIntegrand x c t)).congr_fun
        (fun n => hterm n t))
  refine (h.mul_left (((2*π:ℝ):ℂ)⁻¹)).congr_fun fun n => ?_
  simp only [U,truncatedPerronKernel,intervalIntegral.integral_const_mul]
  ring

end Erdos970.Perron

namespace Erdos970.Perron
open Complex MeasureTheory
open scoped Real

theorem norm_prefactor_le : ‖((2*π:ℝ):ℂ)⁻¹‖ ≤ 1 := by
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])

/-- Endpoint-uniform kernel bound, by integrating `1/|t|` outside `[-1,1]`. -/
theorem norm_kernel_le_log {y c H : ℝ} (hy : 0 < y) (hc : 1 ≤ c) (hH : 1 ≤ H) :
    ‖truncatedPerronKernel y c H‖ ≤ ((1+Real.log H)/π)*y^c := by
  let g := perronIntegrand y c
  have hc0 : 0 < c := by linarith
  have hH0 : 0 < H := by linarith
  have hi := intervalIntegrable_perronIntegrand hy.ne' hc0.ne'
  have hsmall : ‖∫ t in (-1:ℝ)..1, g t‖ ≤ 2*y^c := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (f := g) (a := -1) (b := 1)
      (C := y^c) fun t _ => by
        rw [show g t = perronIntegrand y c t from rfl,norm_perronIntegrand hy]
        exact div_le_self (by positivity) (hc.trans (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])))
    norm_num at hh; linarith
  have hInt : IntervalIntegrable (fun t : ℝ => 1/t) volume 1 H := by
    apply intervalIntegral.intervalIntegrable_one_div (f := fun t : ℝ => t) _ (by fun_prop)
    intro t ht; rw [Set.uIcc_of_le hH] at ht; linarith [ht.1]
  have hside (v : ℝ → ℝ) (hv : ∀ t, (v t)^2 = t^2) :
      ‖∫ t in 1..H, g (v t)‖ ≤ y^c * Real.log H := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => g (v t))
      (g := fun t : ℝ => y^c*(1/t)) hH (.of_forall fun t ht => by
        rw [show g (v t) = perronIntegrand y c (v t) from rfl,norm_perronIntegrand hy,hv,mul_one_div]
        exact div_le_div_of_nonneg_left (by positivity) (by linarith [ht.1])
          (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg c]))) (hInt.const_mul _)
    simpa only [intervalIntegral.integral_const_mul,integral_one_div_of_pos zero_lt_one hH0,div_one] using hh
  have hr := hside id (fun _ => rfl)
  have hl := hside (fun t => -t) (fun t => neg_sq t)
  rw [intervalIntegral.integral_comp_neg] at hl
  rw [truncatedPerronKernel,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hi _ _) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := -H) (b := -1) (c := 1) (hi _ _) (hi _ _)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hl hsmall)) hr)) (by positivity)).trans_eq ?_
  field_simp; ring

/-- The logarithmic error bound for the sharp step, including the exact endpoint. -/
theorem norm_kernel_sub_cut_le_log {y c H : ℝ} (hy : 0 < y) (hc : 1 ≤ c) (hH : 2 ≤ H) :
    ‖truncatedPerronKernel y c H - (if 1 ≤ y then 1 else 0)‖ ≤ (1+Real.log H)*y^c := by
  have hH1 : 1 ≤ H := by linarith
  have hk := norm_kernel_le_log hy hc hH1
  have hlog : 1/2 ≤ Real.log H := by
    have h2 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hH]
  have hpi : (1+Real.log H)/π + 1 ≤ 1+Real.log H := by
    have h : 1+Real.log H ≤ (Real.log H)*π := by
      nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) (by linarith : 0 ≤ Real.log H)]
    linarith [(div_le_iff₀ Real.pi_pos).mpr h]
  by_cases h : 1 ≤ y
  · rw [if_pos h]
    have h1 := Real.one_le_rpow h (by linarith : 0 ≤ c)
    have hn := norm_sub_le (truncatedPerronKernel y c H) (1:ℂ)
    rw [norm_one] at hn
    have hmul := mul_le_mul_of_nonneg_right hpi (Real.rpow_nonneg hy.le c)
    linarith
  · rw [if_neg h,sub_zero]
    exact hk.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hy.le c))

/-- Both truncated Perron errors, with the sharp cutoff and the `1/π` separation constant.
At `y=1` use `norm_kernel_sub_cut_le_log`, not the logarithmic denominator. -/
theorem norm_kernel_sub_cut_le_min {y c H : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hc : 1 ≤ c) (hH : 2 ≤ H) :
    ‖truncatedPerronKernel y c H - (if 1 ≤ y then 1 else 0)‖ ≤
      min ((1+Real.log H)*y^c) (y^c/(π*H*|Real.log y|)) := by
  refine le_min (norm_kernel_sub_cut_le_log hy hc hH) ?_
  rcases lt_or_gt_of_ne hy1 with h | h
  · simpa [not_le.mpr h] using norm_truncatedPerronKernel_le_of_lt_one hy h (by linarith : 0<c) (by linarith : 0<H)
  · simpa [h.le] using norm_truncatedPerronKernel_sub_one_le_of_one_lt h (by linarith : 0<c) (by linarith : 0<H)

end Erdos970.Perron

namespace Erdos970.Perron
open Real

/-- The integer near window; endpoints need not avoid the integers. -/
noncomputable def window (x w : ℝ) : Finset ℕ := Finset.Icc ⌈x-w⌉₊ ⌊x+w⌋₊

theorem mem_window {n : ℕ} {x w : ℝ} (hxw : 0 ≤ x+w) :
    n ∈ window x w ↔ x-w ≤ n ∧ (n : ℝ) ≤ x+w := by
  simp only [window,Finset.mem_Icc,Nat.ceil_le]
  exact and_congr_right fun _ => ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hxw), Nat.le_floor⟩

theorem card_window {x w : ℝ} (hw : 1 ≤ w) (hxw : 0 ≤ x+w) :
    ((window x w).card : ℝ) ≤ 3*w := by
  rw [window,Nat.card_Icc]
  by_cases h : ⌈x-w⌉₊ ≤ ⌊x+w⌋₊+1
  · rw [Nat.cast_sub h,Nat.cast_add_one]
    linarith [Nat.floor_le hxw,Nat.le_ceil (x-w)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    push_cast; linarith

/-- If the coefficient index is outside the near window, there is a uniform logarithmic gap.
This follows from `1-u⁻¹ ≤ log u` in both directions. -/
theorem log_gap {x J : ℝ} (hx : 0 < x) (hJ : 2 ≤ J) {n : ℕ} (hn : n ≠ 0)
    (hout : n ∉ window x (x/J)) : 1/(2*J) ≤ |log (x/n)| := by
  have hJp : 0 < J := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hp : 0 < x/(n:ℝ) := by positivity
  have hm : 0 < (n:ℝ)/x := by positivity
  by_contra! h
  have hu := Real.one_sub_inv_le_log_of_pos hp
  have hv := Real.one_sub_inv_le_log_of_pos hm
  rw [inv_div] at hu hv
  rw [show (n:ℝ)/x = (x/(n:ℝ))⁻¹ by rw [inv_div], Real.log_inv] at hv
  have hh := abs_lt.mp h
  have hnx : 1-(n:ℝ)/x < 1/(2*J) := by linarith
  have hxn : 1-x/(n:ℝ) < 1/(2*J) := by linarith
  have hhalf : 1/(2*J) ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h2 : (n:ℝ) ≤ 2*x := by
    have hh' : (1/2 : ℝ) < x/n := by linarith
    rw [lt_div_iff₀ hn0] at hh'; linarith
  apply hout
  rw [mem_window (by positivity)]
  constructor
  · have h' : 1-1/(2*J) ≤ (n:ℝ)/x := by linarith
    rw [le_div_iff₀ hx] at h'
    have hlt : 0 ≤ x/(2*J) := by positivity
    linarith only [h',hlt, show (1-1/(2*J))*x = x-x/(2*J) by ring,
      show x/J = 2*(x/(2*J)) by ring]
  · have h' : 1-1/(2*J) ≤ x/(n:ℝ) := by linarith
    rw [le_div_iff₀ hn0] at h'
    have hle : (n:ℝ)/(2*J) ≤ (2*x)/(2*J) := by gcongr
    linarith only [h',hle, show (1-1/(2*J))*(n:ℝ) = n-(n:ℝ)/(2*J) by ring,
      show (2*x)/(2*J) = x/J by ring]

end Erdos970.Perron

namespace Erdos970.Perron
open Complex Filter
open scoped Real

private noncomputable def sharp (x : ℝ) (n : ℕ) : ℂ := if (n:ℝ) ≤ x then 1 else 0

private lemma hasSum_fin_cut {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (s : Finset ℕ) (f : ℕ → E) : HasSum (fun n => if n ∈ s then f n else 0) (∑ n ∈ s, f n) := by
  have hh := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := s) (f := fun n => if n ∈ s then f n else 0)
    (fun n hn => if_neg hn)
  simpa using hh

private lemma hasSum_sharp (f : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n => f n * sharp x n) (∑ n ∈ Finset.range (⌊x⌋₊+1), f n) := by
  refine (hasSum_fin_cut _ f).congr_fun fun n => ?_
  have hr : n ∈ Finset.range (⌊x⌋₊+1) ↔ (n:ℝ) ≤ x := by
    rw [Finset.mem_range,Nat.lt_succ_iff]; exact ⟨fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le hx), Nat.le_floor⟩
  by_cases h : (n:ℝ) ≤ x <;> simp [sharp,hr,h]

/-- Uniform right-side numerator in an entire common endpoint band. -/
theorem right_rpow {x L : ℝ} (hx : 0 < x) (hlog : Real.log x ≤ 2*L) (hL : 0 < L) :
    x^(1+1/L) ≤ 9*x := by
  have he : Real.log x * (1/L) ≤ 2 := by rw [mul_one_div,div_le_iff₀ hL]; linarith
  have he2 : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]; nlinarith [Real.exp_one_lt_three,Real.exp_pos 1]
  rw [Real.rpow_add hx,Real.rpow_one,Real.rpow_def_of_pos hx];
  exact (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr he).trans he2) hx.le).trans_eq (by ring)

private theorem perron_near {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 2*Real.log (2+(n:ℝ)))
    {x L c B : ℝ} (hx : 1 ≤ x) (hlog : Real.log x ≤ 2*L) (hL : 1 ≤ L)
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hB : 2 ≤ B) {n : ℕ} (hn : n ∈ window x (x/B^2)) :
    ‖f n * (truncatedPerronKernel (x/n) c (B^4) - sharp x n)‖ ≤ 170*L*B := by
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < B := by linarith
  have hB2 : 2 ≤ B^2 := by nlinarith
  have hB4 : 2 ≤ B^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hB 4]
  have hw : x/B^2 ≤ x/2 := by gcongr
  obtain ⟨hlo,hhi⟩ := (mem_window (by positivity)).mp hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hy : 0 < x/(n:ℝ) := by positivity
  have hy2 : x/(n:ℝ) ≤ 2 := (div_le_iff₀ hn0).2 (by linarith)
  have hpc : (x/(n:ℝ))^c ≤ 4 := calc
    _ ≤ (2:ℝ)^c := Real.rpow_le_rpow hy.le hy2 (by linarith)
    _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc'
    _ = 4 := by norm_num
  have hk := norm_kernel_sub_cut_le_log hy hc hB4
  rw [Real.log_pow] at hk
  have hdiff : ‖truncatedPerronKernel (x/n) c (B^4) - sharp x n‖ ≤ 17*B := by
    rw [show sharp x n = (if 1 ≤ x/(n:ℝ) then 1 else 0) by simp [sharp,le_div_iff₀ hn0]]
    have hlogB : 1+4*Real.log B ≤ 4*B := by linarith [Real.log_le_sub_one_of_pos hB0]
    exact hk.trans ((mul_le_mul hlogB hpc (Real.rpow_nonneg hy.le c) (by positivity)).trans (by linarith))
  have hcoeff : ‖f n‖ ≤ 10*L := by
    have hh := Real.log_le_log (by positivity : 0 < 2+(n:ℝ)) (by linarith : 2+(n:ℝ) ≤ 4*x)
    rw [Real.log_mul (by norm_num) hx0.ne'] at hh
    linarith [hf n, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  rw [norm_mul]; exact (mul_le_mul hcoeff hdiff (norm_nonneg _) (by linarith)).trans_eq (by ring)

private theorem perron_far {f : ℕ → ℂ} (hf0 : f 0 = 0) {x c B : ℝ}
    (hx : 0 < x) (hc : 1 ≤ c) (hB : 2 ≤ B) {n : ℕ} (hn : n ∉ window x (x/B^2)) :
    ‖f n * (truncatedPerronKernel (x/n) c (B^4) - sharp x n)‖ ≤ mass f c n * (2*x^c/B) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [hf0,mass]
  have hBp : 0 < B := by linarith
  have hB2 : 2 ≤ B^2 := by nlinarith
  have hB4 : 2 ≤ B^4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hB 4]
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hgap := log_gap hx hB2 hn0 hn
  have hy : 0 < x/(n:ℝ) := by positivity
  have hy1 : x/(n:ℝ) ≠ 1 := by
    intro he; rw [he,Real.log_one,abs_zero] at hgap
    exact (not_le_of_gt (by positivity)) hgap
  have hk : ‖truncatedPerronKernel (x/n) c (B^4) - sharp x n‖ ≤
      (x/(n:ℝ))^c/(π*B^4*|Real.log (x/n)|) := by
    rw [show sharp x n = (if 1 ≤ x/(n:ℝ) then 1 else 0) by simp [sharp,le_div_iff₀ hnpos]]
    exact (norm_kernel_sub_cut_le_min hy hy1 hc hB4).trans (min_le_right _ _)
  have hden : B/2 ≤ π*B^4*|Real.log (x/n)| := calc
    B/2 ≤ B^2/2 := by nlinarith
    _ = 1*B^4*(1/(2*B^2)) := by field_simp
    _ ≤ _ := by gcongr; linarith [Real.pi_gt_three]
  have hk' : ‖truncatedPerronKernel (x/n) c (B^4) - sharp x n‖ ≤ (x/n)^c / (B/2) :=
    hk.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  rw [norm_mul]
  calc _ ≤ ‖f n‖ * ((x/n)^c/(B/2)) := by gcongr
    _ = _ := by rw [Real.div_rpow hx.le hnpos.le,mass]; ring

/-- Quantitative sharp-cutoff truncated Perron estimate at arbitrary real `x`, including
integers. The height is `B⁴`; the near window has width `x/B² = x/√height` on each side. -/
theorem truncated_error {x L B : ℝ} (hx : 1 ≤ x) (hlog : Real.log x ≤ 2*L) (hL : 1 ≤ L)
    (hB : 2 ≤ B) (hBx : B^2 ≤ x) {f : ℕ → ℂ} (hf0 : f 0 = 0)
    (hf : ∀ n, ‖f n‖ ≤ 2*Real.log (2+(n:ℝ))) :
    ‖vertical (LSeries f) x (1+1/L) (B^4) - ∑ n ∈ Finset.range (⌊x⌋₊+1), f n‖ ≤
      2000*x*L^2/B := by
  let c := 1+1/L
  have hx0 : 0 < x := by linarith
  have hBp : 0 < B := by linarith
  have hLp : 0 < L := by linarith
  have hc : 1 ≤ c := by dsimp [c]; linarith [one_div_pos.mpr hLp]
  have hc' : c ≤ 2 := by dsimp [c]; linarith [one_div_le_one_div_of_le zero_lt_one hL]
  have hm := mass_bound hL hf
  have hs := (hasSum_perron hf0 hx0 (lt_of_lt_of_le zero_lt_one hc) hm.1 (B^4)).sub (hasSum_sharp f hx0.le)
  let w := x/B^2
  let W := window x w
  have hw : 1 ≤ w := (le_div_iff₀ (by positivity)).2 (by simpa using hBx)
  have hcard : (W.card:ℝ) ≤ 3*w := card_window hw (by dsimp [w]; positivity)
  have hfin := hasSum_fin_cut W (fun _ => 170*L*B)
  simp only [Finset.sum_const,nsmul_eq_mul] at hfin
  have hcomp := (hm.1.hasSum.mul_right (2*x^c/B)).add hfin
  refine (hs.norm_le_of_bounded hcomp (fun n => ?_)).trans ?_
  · rw [← mul_sub]
    by_cases hn : n ∈ W
    · rw [if_pos hn]
      exact (perron_near hf hx hlog hL hc hc' hB hn).trans (le_add_of_nonneg_left (by dsimp [mass,c]; positivity))
    · rw [if_neg hn,add_zero]; exact perron_far hf0 hx0 hc hB hn
  · have hpow := right_rpow hx0 hlog hLp
    calc (∑' n, mass f (1+1/L) n) * (2*x^c/B) + (W.card:ℝ)*(170*L*B)
        ≤ (48*L^2)*(2*(9*x)/B) + (3*w)*(170*L*B) := by gcongr; exact hm.2
      _ = (864*x*L^2 + 510*x*L)/B := by dsimp [w]; field_simp; ring
      _ ≤ _ := by gcongr; nlinarith [mul_nonneg (by nlinarith : 0 ≤ L^2 - L) hx0.le]

end Erdos970.Perron

namespace Erdos970.Perron
open Complex MeasureTheory
open scoped Real

/-- Closed continuation rectangle, including its right edge. -/
abbrev rect (a c H : ℝ) : Set ℂ := Set.Icc a c ×ℂ Set.Icc (-H) H

/-- Changing the integrand off the edge does not change the right-side Perron integral. -/
theorem vertical_congr {x c H : ℝ} (hH : 0 ≤ H) {F G : ℂ → ℂ}
    (he : ∀ t ∈ Set.Icc (-H) H, F ((c:ℂ) + t*I) = G ((c:ℂ) + t*I)) :
    vertical F x c H = vertical G x c H := by
  unfold vertical
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by linarith : -H ≤ H)] at ht
  simp only [he t ht]

/-- Rectangular Perron shift. The two horizontal sides cost `4 M x^c/H` in total,
and the shifted vertical costs `4 H M x^a` (we only use `a ≥ 1/2`). -/
theorem norm_vertical_le {F : ℂ → ℂ} {a c H M x : ℝ}
    (hx : 1 ≤ x) (ha : 1/2 ≤ a) (hac : a ≤ c) (hc : c ≤ 2) (hH : 0 < H) (hM : 0 ≤ M)
    (hF : DifferentiableOn ℂ F (rect a c H)) (hFM : ∀ s ∈ rect a c H, ‖F s‖ ≤ M) :
    ‖vertical F x c H‖ ≤ 4*M*x^c/H + 4*H*M*x^a := by
  let g (z : ℂ) := F z * ((x:ℂ)^z / z)
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := by linarith
  have hHH : -H ≤ H := by linarith
  have hmem {r u : ℝ} (hr : r ∈ Set.Icc a c) (hu : u ∈ Set.Icc (-H) H) :
      (r:ℂ) + u*I ∈ rect a c H := ⟨by simpa using hr,by simpa using hu⟩
  have hd : DifferentiableOn ℂ g (rect a c H) := by
    have hnum : Differentiable ℂ fun s : ℂ => (x:ℂ)^s :=
      differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    exact hF.mul (hnum.differentiableOn.div differentiableOn_id fun z hz =>
      Complex.ne_zero_of_re_pos (ha0.trans_le hz.1.1))
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨a,-H⟩ ⟨c,H⟩
    (by simpa only [Set.uIcc_of_le hac,Set.uIcc_of_le hHH] using hd)
  let bot := ∫ σ in a..c, g ((σ:ℂ) + (-H:ℝ)*I)
  let top := ∫ σ in a..c, g ((σ:ℂ) + H*I)
  let left := ∫ t in -H..H, g ((a:ℂ) + t*I)
  let right := ∫ t in -H..H, g ((c:ℂ) + t*I)
  have heq : I*right = top-bot+I*left := by
    change bot-top + I*right - I*left = 0 at hzero
    linear_combination hzero
  have hnorm (z : ℂ) : ‖g z‖ = ‖F z‖ * (x^z.re/‖z‖) := by
    dsimp only [g]; rw [norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hh {u : ℝ} (hu : u ∈ Set.Icc (-H) H) (hu' : |u|=H) :
      ‖∫ r in a..c, g ((r:ℂ)+u*I)‖ ≤ 2*(M*x^c/H) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := c)
      (f := fun r => g ((r:ℂ)+u*I)) (C := M * (x^c/H)) fun r hr => by
        have hr' := Set.uIoc_subset_uIcc hr
        rw [Set.uIcc_of_le hac] at hr'
        rw [hnorm]; simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
        have hz : H ≤ ‖(r:ℂ)+u*I‖ := by simpa [hu'] using Complex.abs_im_le_norm ((r:ℂ)+u*I)
        exact mul_le_mul (hFM _ (hmem hr' hu))
          ((div_le_div_of_nonneg_left (by positivity) hH hz).trans
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hr'.2) hH.le))
          (by positivity) hM
    rw [abs_of_nonneg (sub_nonneg.mpr hac)] at hb
    calc _ ≤ _ := hb
      _ ≤ M*(x^c/H)*2 := by gcongr; linarith
      _ = _ := by ring
  have hv : ‖left‖ ≤ 4*H*M*x^a := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -H) (b := H)
      (f := fun t => g ((a:ℂ)+t*I)) (C := M * (x^a/(1/2))) fun t ht => by
        have ht' := Set.uIoc_subset_uIcc ht
        rw [Set.uIcc_of_le hHH] at ht'
        have hz : 1/2 ≤ ‖(a:ℂ)+t*I‖ := ha.trans (by simpa [abs_of_pos ha0] using Complex.abs_re_le_norm ((a:ℂ)+t*I))
        rw [hnorm]; simp only [add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
        exact mul_le_mul (hFM _ (hmem ⟨le_rfl,hac⟩ ht'))
          (div_le_div_of_nonneg_left (by positivity) (by norm_num) hz) (by positivity) hM
    rw [abs_of_nonneg (by linarith : 0 ≤ H - -H)] at hb
    exact hb.trans_eq (by ring)
  have htop : ‖top‖ ≤ 2*(M*x^c/H) := hh ⟨hHH,le_rfl⟩ (abs_of_pos hH)
  have hbot : ‖bot‖ ≤ 2*(M*x^c/H) := hh ⟨le_rfl,hHH⟩ (by rw [abs_neg,abs_of_pos hH])
  have hr : ‖right‖ ≤ ‖top‖ + ‖bot‖ + ‖left‖ := calc
    ‖right‖ = ‖I*right‖ := by simp
    _ = _ := congrArg norm heq
    _ ≤ ‖top-bot‖ + ‖I*left‖ := norm_add_le _ _
    _ ≤ _ := by simpa using add_le_add_right (norm_sub_le top bot) ‖left‖
  change ‖((2*π:ℝ):ℂ)⁻¹ * right‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right norm_prefactor_le (norm_nonneg _)).trans ?_
  rw [one_mul]; exact hr.trans ((add_le_add (add_le_add htop hbot) hv).trans_eq (by ring))

end Erdos970.Perron

/-! # Uniform abstract Perron theorem for the direct Siegel–Walfisz route

No analytic input about characters is assumed in the proof. The client supplies just a function
which is holomorphic and bounded on the indicated rectangle and agrees with the Dirichlet series
on its right edge. All endpoint, height, coefficient and continuation quantifiers are *after* the
threshold in the fixed-scale theorem. -/
namespace Erdos970.Perron
open Complex Filter
open scoped Topology

noncomputable abbrev leftEdge (L : ℝ) := 1 - 1/Real.sqrt L
noncomputable abbrev rightEdge (L : ℝ) := 1 + 1/L

/-- Data to be supplied by a holomorphic-continuation client. -/
structure Continuation (f : ℕ → ℂ) (F : ℂ → ℂ) (L T : ℝ) : Prop where
  holo : DifferentiableOn ℂ F (rect (leftEdge L) (rightEdge L) (L^T))
  bound : ∀ s ∈ rect (leftEdge L) (rightEdge L) (L^T), ‖F s‖ ≤ L
  edge : ∀ t ∈ Set.Icc (-(L^T)) (L^T),
    F ((rightEdge L:ℂ) + t*I) = LSeries f ((rightEdge L:ℂ) + t*I)

private lemma eventually_poly_exp (p : ℝ) {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    ∀ᶠ u : ℝ in atTop, u^p ≤ m*Real.exp (c*u) := by
  filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop p hc).def hm,eventually_ge_atTop (0:ℝ)] with u hu hu0
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu0 p),
    abs_of_pos (Real.exp_pos _)] using hu

private lemma left_rpow {x L : ℝ} (hx : 0 < x) (hL : 0 < L) (hlog : L/2 ≤ Real.log x) :
    x^(leftEdge L) ≤ x/Real.exp (Real.sqrt L/2) := by
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have he : Real.sqrt L/2 ≤ Real.log x * (1/Real.sqrt L) := by
    rw [mul_one_div,le_div_iff₀ hroot]
    nlinarith [Real.sq_sqrt hL.le]
  rw [leftEdge,Real.rpow_sub hx,Real.rpow_one,Real.rpow_def_of_pos hx]
  exact div_le_div_of_nonneg_left hx.le (Real.exp_pos _) (Real.exp_le_exp.mpr he)

private lemma absorb {x m p d : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hd : 0 < d) (h : 8*m*p ≤ d) :
    x*m/d ≤ x/(8*p) := by
  have h' : m/d ≤ 1/(8*p) := (div_le_div_iff₀ hd (by positivity)).2 (by linarith)
  calc _ = x*(m/d) := by ring
    _ ≤ x*(1/(8*p)) := by gcongr
    _ = _ := by ring

/-- **Common-scale uniform truncated Perron theorem.** The threshold depends only on `A`.
Within the same rectangle one may vary the endpoint over `[exp(L/2),exp(2L)]`. In particular,
there is no exceptional set of endpoints and no dependence on the function being summed. -/
theorem eventually_sum_le_scale (A : ℝ) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ (T : ℝ), 4*A+30 ≤ T → ∀ (f : ℕ → ℂ) (F : ℂ → ℂ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 2*Real.log (2+(n:ℝ))) → Continuation f F L T →
      ∀ x ∈ Set.Icc (Real.exp (L/2)) (Real.exp (2*L)),
        ‖∑ n ∈ Finset.range (⌊x⌋₊+1), f n‖ ≤ x/(2*L^A) := by
  let K := A+5
  have hpre := eventually_poly_exp (K*2) (c := 1/2) (m := 1) (by norm_num) (by norm_num)
  have hpost := Real.tendsto_sqrt_atTop.eventually
    (eventually_poly_exp (2*(K*4+1+A)) (c := 1/2) (m := 1/32) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop (16000:ℝ),hpre,hpost] with L hL16 hpre hpost
  intro T hT f F hf0 hf hF x hx
  have hL : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hx1 : 1 ≤ x := (Real.one_le_exp (by linarith : 0 ≤ L/2)).trans hx.1
  have hx0 : 0 < x := by linarith
  have hlo : L/2 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx.1
  have hhi : Real.log x ≤ 2*L := (Real.log_le_iff_le_exp hx0).2 hx.2
  let B := L^K
  let H := B^4
  let P := L^A
  have hP : 0 < P := Real.rpow_pos_of_pos hLp _
  have hBL : L ≤ B := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by dsimp [K]; linarith : 1 ≤ K)
  have hB : 2 ≤ B := by linarith
  have hBp : 0 < B := by linarith
  have hHp : 0 < H := by dsimp [H]; positivity
  have hB2 : B^2 ≤ x := by
    rw [show L^(K*2) = B^2 from Real.rpow_mul_natCast hLp.le K 2] at hpre
    exact (by simpa only [one_mul,one_div_mul_eq_div] using hpre : B^2 ≤ Real.exp (L/2)) |>.trans hx.1
  have hHr : L^(K*4) = H := Real.rpow_mul_natCast hLp.le K 4
  have hHle : H ≤ L^T :=
    hHr.symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [K]; linarith))
  have hsub : rect (leftEdge L) (rightEdge L) H ⊆ rect (leftEdge L) (rightEdge L) (L^T) := by
    intro z hz; exact ⟨hz.1,⟨(neg_le_neg hHle).trans hz.2.1,hz.2.2.trans hHle⟩⟩
  have hedge : vertical F x (rightEdge L) H = vertical (LSeries f) x (rightEdge L) H := by
    exact vertical_congr hHp.le fun t ht => hF.edge t ⟨(neg_le_neg hHle).trans ht.1,ht.2.trans hHle⟩
  have hroot : 2 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith)
  have ha : 1/2 ≤ leftEdge L := by dsimp [leftEdge]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hroot]
  have hrc : rightEdge L ≤ 2 := by dsimp [rightEdge]; linarith [one_div_le_one_div_of_le zero_lt_one hL]
  have hac : leftEdge L ≤ rightEdge L := by
    dsimp [leftEdge,rightEdge]; linarith [one_div_nonneg.mpr (Real.sqrt_nonneg L),one_div_nonneg.mpr hLp.le]
  have hshift := norm_vertical_le hx1 ha hac hrc hHp hLp.le (hF.holo.mono hsub) (fun s hs => hF.bound s (hsub hs))
  have herr := truncated_error hx1 hhi hL hB hB2 hf0 hf
  have hbig : 8*(2000*L^2)*P ≤ B := calc
    _ ≤ (L*L^2)*P := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hL16) (sq_nonneg L)]) hP.le
    _ = L^(3+A) := by rw [Real.rpow_add hLp,show L^(3:ℝ) = L^3 from Real.rpow_natCast L 3]; dsimp only [P]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL (by dsimp [K]; linarith)
  have hhor : 8*(36*L)*P ≤ H := calc
    _ ≤ 8*(2000*L^2)*P := by gcongr <;> nlinarith
    _ ≤ B := hbig
    _ ≤ H := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ B) (by decide : 1 ≤ 4)
  have hvert : 8*(4*H*L)*P ≤ Real.exp (Real.sqrt L/2) := by
    change (Real.sqrt L)^(2*(K*4+1+A)) ≤ 1/32 * Real.exp (1/2*Real.sqrt L) at hpost
    rw [show (Real.sqrt L)^(2*(K*4+1+A)) = ((Real.sqrt L)^2)^(K*4+1+A) from
      Real.rpow_natCast_mul (Real.sqrt_nonneg _) 2 _,Real.sq_sqrt hLp.le,
      Real.rpow_add hLp,Real.rpow_add hLp,Real.rpow_one,hHr,one_div_mul_eq_div,one_div_mul_eq_div] at hpost
    dsimp only [P]; linarith
  have hright := right_rpow hx0 hhi hLp
  have hleft := left_rpow hx0 hLp hlo
  have hshift' : ‖vertical F x (rightEdge L) H‖ ≤ x/(8*P)+x/(8*P) := hshift.trans <| add_le_add
    (calc 4*L*x^(rightEdge L)/H ≤ 4*L*(9*x)/H := by gcongr
          _ = x*(36*L)/H := by ring
          _ ≤ _ := absorb hx0.le hP hHp hhor)
    (calc 4*H*L*x^(leftEdge L) ≤ 4*H*L*(x/Real.exp (Real.sqrt L/2)) := by gcongr
          _ = x*(4*H*L)/Real.exp (Real.sqrt L/2) := by ring
          _ ≤ _ := absorb hx0.le hP (Real.exp_pos _) hvert)
  have herr' : ‖vertical (LSeries f) x (rightEdge L) H - ∑ n ∈ Finset.range (⌊x⌋₊+1), f n‖ ≤ x/(8*P) :=
    herr.trans (by rw [show 2000*x*L^2 = x*(2000*L^2) by ring]; exact absorb hx0.le hP hBp hbig)
  rw [hedge] at hshift'
  let v := vertical (LSeries f) x (rightEdge L) H
  let s := ∑ n ∈ Finset.range (⌊x⌋₊+1), f n
  calc ‖s‖ = ‖v-(v-s)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖v‖ + ‖v-s‖ := norm_sub_le _ _
    _ ≤ _ := (add_le_add hshift' herr').trans (by change x/(8*P)+x/(8*P)+x/(8*P) ≤ x/(2*P); field_simp; linarith)

/-- Standard real-endpoint API, with `L=log x`. -/
theorem eventually_sum_le (A T : ℝ) (hA : 0 < A) (hT : 4*A+30 ≤ T) :
    ∀ᶠ x : ℝ in atTop, let L := Real.log x; let c := 1+1/L; let a := 1-1/Real.sqrt L; let H := L^T
    ∀ (f : ℕ → ℂ) (F : ℂ → ℂ), f 0 = 0 → (∀ n, ‖f n‖ ≤ 2*Real.log (2+(n:ℝ))) →
      DifferentiableOn ℂ F (rect a c H) → (∀ s ∈ rect a c H, ‖F s‖ ≤ L) →
      (∀ t ∈ Set.Icc (-H) H, F ((c:ℂ)+t*I) = LSeries f ((c:ℂ)+t*I)) →
      ‖∑ n ∈ Finset.range (⌊x⌋₊+1), f n‖ ≤ x/L^A := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_sum_le_scale A hA), eventually_gt_atTop (1:ℝ)] with x hh hx
  dsimp only
  intro f F hf0 hf hd hb he
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos hx
  apply (hh T hT f F hf0 hf ⟨hd,hb,he⟩ x ⟨(Real.le_log_iff_exp_le hx0).1 (by linarith),
    (Real.log_le_iff_le_exp hx0).1 (by linarith)⟩).trans
  apply div_le_div_of_nonneg_left hx0.le (by positivity); linarith [Real.rpow_pos_of_pos hlog A]

/-- True interval sums `(u,v]`, uniform in both real endpoints and using only one rectangle. -/
theorem eventually_interval_le (A : ℝ) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop, ∀ (T : ℝ), 4*A+30 ≤ T → ∀ (f : ℕ → ℂ) (F : ℂ → ℂ),
      f 0 = 0 → (∀ n, ‖f n‖ ≤ 2*Real.log (2+(n:ℝ))) → Continuation f F L T →
      ∀ u v : ℝ, Real.exp (L/2) ≤ u → u ≤ v → v ≤ Real.exp (2*L) →
        ‖∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f n‖ ≤ v/L^A := by
  filter_upwards [eventually_sum_le_scale A hA,eventually_gt_atTop (0:ℝ)] with L hh hL
  intro T hT f F hf0 hf hF u v hu huv hv
  have hpu := hh T hT f F hf0 hf hF u ⟨hu,huv.trans hv⟩
  have hpv := hh T hT f F hf0 hf hF v ⟨hu.trans huv,hv⟩
  have hi : Finset.Ioc ⌊u⌋₊ ⌊v⌋₊ = Finset.Ico (⌊u⌋₊+1) (⌊v⌋₊+1) := by ext n; simp
  rw [hi,Finset.sum_Ico_eq_sub f (Nat.add_le_add_right (Nat.floor_mono huv) 1)]
  refine (norm_sub_le _ _).trans ((add_le_add hpv hpu).trans ?_)
  have hp : 0 < L^A := Real.rpow_pos_of_pos hL A
  field_simp; linarith

end Erdos970.Perron
