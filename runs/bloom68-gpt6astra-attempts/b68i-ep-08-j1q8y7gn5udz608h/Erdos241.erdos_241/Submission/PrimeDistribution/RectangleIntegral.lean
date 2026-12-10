/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Adapted from [PNT+](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
by Alex Kontorovich and Terence Tao:
`ResidueCalcOnRectangles.lean`, commit
`be5e07e04cde20c5ceabf63759bd097a9c88173f` (Apache-2.0).

Only the rectangle primitives and the integral of `c / z` needed below are retained.
-/

@[expose] public section

noncomputable section

open Complex intervalIntegral MeasureTheory Real Set
open scoped Interval

namespace Erdos241.PrimeDistribution

/-- Integral along a horizontal segment. -/
noncomputable def horizontalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
  ∫ x in x₁..x₂, f (x + y * I)

/-- Integral along a vertical segment. -/
noncomputable def verticalSegmentIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
  I • ∫ y in y₁..y₂, f (x + y * I)

/-- Counterclockwise integral along the boundary of a rectangle. -/
noncomputable def rectangleIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (z w : ℂ) : E :=
  horizontalIntegral f z.re w.re z.im -
    horizontalIntegral f z.re w.re w.im +
    verticalSegmentIntegral f w.re z.im w.im -
    verticalSegmentIntegral f z.re z.im w.im

theorem rectangleIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z w : ℂ}
    (hbottom : ∀ x ∈ uIcc z.re w.re,
      f (x + z.im * I) = g (x + z.im * I))
    (htop : ∀ x ∈ uIcc z.re w.re,
      f (x + w.im * I) = g (x + w.im * I))
    (hright : ∀ y ∈ uIcc z.im w.im,
      f (w.re + y * I) = g (w.re + y * I))
    (hleft : ∀ y ∈ uIcc z.im w.im,
      f (z.re + y * I) = g (z.re + y * I)) :
    rectangleIntegral f z w = rectangleIntegral g z w := by
  unfold rectangleIntegral horizontalIntegral verticalSegmentIntegral
  rw [intervalIntegral.integral_congr hbottom,
    intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright,
    intervalIntegral.integral_congr hleft]

/-- Integrability on the four sides of a rectangle. -/
def RectangleBorderIntegrable {E : Type*} [NormedAddCommGroup E]
    (f : ℂ → E) (z w : ℂ) : Prop :=
  IntervalIntegrable (fun x ↦ f (x + z.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun x ↦ f (x + w.im * I)) volume z.re w.re ∧
  IntervalIntegrable (fun y ↦ f (w.re + y * I)) volume z.im w.im ∧
  IntervalIntegrable (fun y ↦ f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} {z w : ℂ}
    (hf : RectangleBorderIntegrable f z w)
    (hg : RectangleBorderIntegrable g z w) :
    rectangleIntegral (fun s ↦ f s - g s) z w =
      rectangleIntegral f z w - rectangleIntegral g z w := by
  simp only [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral]
  rw [intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  simp only [smul_sub]
  grind

private lemma sq_add_sq_ne_zero {x y : ℝ} (hy : y ≠ 0) :
    x ^ 2 + y ^ 2 ≠ 0 := by
  nlinarith [sq_nonneg x, sq_pos_of_ne_zero hy]

private lemma continuous_self_div_sq_add_sq {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ ↦ x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const)
    fun _ ↦ sq_add_sq_ne_zero hy

private lemma integral_self_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
      Real.log (x₂ ^ 2 + y ^ 2) / 2 -
        Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let F (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have hderiv {x : ℝ} :
      HasDerivAt F (x / (x ^ 2 + y ^ 2)) x := by
    have hpow :=
      HasDerivAt.add_const (y ^ 2)
        (by simpa using hasDerivAt_pow 2 x)
    convert! (hpow.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    grind
  have hderiv_eq :
      deriv F = fun x ↦ x / (x ^ 2 + y ^ 2) :=
    funext fun _ ↦ hderiv.deriv
  simp_rw [← hderiv.deriv]
  exact integral_deriv_eq_sub
    (fun _ _ ↦ hderiv.differentiableAt)
    (by simpa only [hderiv_eq] using
      (continuous_self_div_sq_add_sq hy).intervalIntegrable x₁ x₂)

private lemma integral_const_div_sq_add_sq {x₁ x₂ y : ℝ} (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) =
      Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  grind

private lemma integral_const_div_re_add_im
    {x₁ x₂ y : ℝ} {A : ℂ} (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
      A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 -
        Real.log (x₁ ^ 2 + y ^ 2) / 2) -
      A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have hpoint {x : ℝ} :
      A / (x + y * I) =
        A * x / (x ^ 2 + y ^ 2) -
          A * I * y / (x ^ 2 + y ^ 2) := by
    have hinv :
        ((x : ℂ) + y * I)⁻¹ =
          (x - I * y) / (x ^ 2 + y ^ 2) := by
      rw [Complex.inv_def, div_eq_mul_inv]
      congr <;> simp [Complex.conj_ofReal, Complex.normSq] <;> ring
    ring_nf
    rw [hinv]
    ring
  have h₁ :
      IntervalIntegrable (fun x : ℝ ↦ A * x / (x ^ 2 + y ^ 2))
        volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul
      (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have h₂ :
      IntervalIntegrable (fun x : ℝ ↦ A * I * y / (x ^ 2 + y ^ 2))
        volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine continuous_const.div (by fun_prop) fun x ↦ ?_
    norm_cast
    exact sq_add_sq_ne_zero hy
  simp_rw [intervalIntegral.integral_congr (fun _ _ ↦ hpoint),
    intervalIntegral.integral_sub h₁ h₂, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy,
    integral_const_div_sq_add_sq hy]

private lemma integral_const_div_re_add_self
    {y₁ y₂ x : ℝ} {A : ℂ} (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
      A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 -
        Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
      A / I * I *
        (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have hpoint {y : ℝ} :
      A / (x + y * I) = A / I / (y + (-x : ℂ) * I) := by
    have h₁ : (x : ℂ) + y * I ≠ 0 := by
      contrapose! hx
      simpa using congrArg re hx
    have h₂ : (y : ℂ) + (-x : ℂ) * I ≠ 0 := by
      contrapose! hx
      simpa using congrArg im hx
    have hden : -(I * (x : ℂ)) + (y : ℂ) ≠ 0 := by grind
    ring_nf
    field_simp [h₁, h₂, hden]
    rw [show (x : ℂ) + y * I =
        I * (-(x * I) + y) by
      have hIx : I * ((x : ℂ) * I) = -x := by
        calc
          I * ((x : ℂ) * I) = x * (I * I) := by ring
          _ = -x := by simp
      grind]
    grind
  have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [show (fun y : ℝ ↦ A / (x + y * I)) =
      (fun y : ℝ ↦ A / I / (y + (-x : ℂ) * I)) by
        simp_all]
  simpa only [ofReal_neg] using
    (integral_const_div_re_add_im
      (x₁ := y₁) (x₂ := y₂) (A := A / I) hneg)

theorem rectangleIntegral_const_div_id
    {z w c : ℂ}
    (hzre : z.re < 0) (hzim : z.im < 0)
    (hwre : 0 < w.re) (hwim : 0 < w.im) :
    rectangleIntegral (fun s ↦ c / s) z w =
      2 * I * Real.pi * c := by
  simp only [rectangleIntegral, horizontalIntegral, verticalSegmentIntegral,
    smul_eq_mul]
  rw [integral_const_div_re_add_self hzre.ne,
    integral_const_div_re_add_self hwre.ne.symm,
    integral_const_div_re_add_im hzim.ne,
    integral_const_div_re_add_im hwim.ne.symm]
  have h₁ : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have h₂ := Real.arctan_inv_of_neg
    (mul_neg_of_pos_of_neg hwre (inv_lt_zero.mpr hzim))
  have h₃ : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have h₄ := Real.arctan_inv_of_neg
    (mul_neg_of_neg_of_pos hzre (inv_pos.mpr hwim))
  have h₅ : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have h₆ := Real.arctan_inv_of_pos
    (mul_pos_of_neg_of_neg hzre (inv_lt_zero.mpr hzim))
  have h₇ : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have h₈ := Real.arctan_inv_of_pos
    (mul_pos hwre (inv_pos.mpr hwim))
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg,
    Real.arctan_neg, ofReal_neg, sub_neg_eq_add]
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div,
    ofReal_neg, ofReal_one]
  grind

end Erdos241.PrimeDistribution
