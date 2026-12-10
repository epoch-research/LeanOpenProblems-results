import Mathlib.Analysis.Fourier.ZMod

/-! # Separable Fourier completion on `(ZMod q)²`

The set mode uses the **positive** character and counting measure, with no
normalizing factor. Each one-dimensional test coefficient uses the **negative**
character and a factor `1/q`. Thus `fourierL1` is a sum, not an average, of the
norms of these normalized coefficients. No primality is needed in this file.
-/

namespace Erdos970.Research.Sheet57.Curtain

open Finset

noncomputable section

variable {q : ℕ} [NeZero q]

/-- Positive, unnormalized additive Fourier sum over an arbitrary finite set. -/
def setMode (S : Finset (ZMod q × ZMod q)) (p : ZMod q × ZMod q) : ℂ :=
  ∑ z ∈ S, ZMod.stdAddChar (p.1 * z.1 + p.2 * z.2)

/-- Includes the two punctured coordinate axes; only `(0,0)` is exempt. -/
def OffZeroBound (S : Finset (ZMod q × ZMod q)) (B : ℝ) : Prop :=
  ∀ p : ZMod q × ZMod q, p ≠ 0 → ‖setMode S p‖ ≤ B

/-- Negative-sign coefficient, with the `1/q` factor built in. -/
def coeff (f : ZMod q → ℂ) (r : ZMod q) : ℂ := (q : ℂ)⁻¹ * ZMod.dft f r

/-- The sum of the absolute values of the normalized coefficients. -/
def fourierL1 (f : ZMod q → ℂ) : ℝ := ∑ r, ‖coeff f r‖

theorem coeff_apply (f : ZMod q → ℂ) (r : ZMod q) :
    coeff f r = (q : ℂ)⁻¹ * ∑ x, ZMod.stdAddChar (-(x * r)) * f x := by
  simp only [coeff, ZMod.dft_apply, smul_eq_mul]

theorem coeff_zero (f : ZMod q → ℂ) : coeff f 0 = (q : ℂ)⁻¹ * ∑ x, f x := by
  rw [coeff, ZMod.dft_apply_zero]

theorem coeff_inversion (f : ZMod q → ℂ) (x : ZMod q) :
    f x = ∑ r, ZMod.stdAddChar (r * x) * coeff f r := by
  calc
    f x = (ZMod.dft.symm (ZMod.dft f)) x := by rw [LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      simp only [coeff, smul_eq_mul]
      ring

@[simp] theorem setMode_zero (S : Finset (ZMod q × ZMod q)) :
    setMode S 0 = (S.card : ℂ) := by simp [setMode]

/-- Exact completion, including the origin. -/
theorem completion_eq (S : Finset (ZMod q × ZMod q)) (f g : ZMod q → ℂ) :
    ∑ z ∈ S, f z.1 * g z.2 =
      ∑ p : ZMod q × ZMod q, setMode S p * (coeff f p.1 * coeff g p.2) := by
  classical
  calc
    _ = ∑ z ∈ S, ∑ p : ZMod q × ZMod q,
          ZMod.stdAddChar (p.1 * z.1 + p.2 * z.2) * (coeff f p.1 * coeff g p.2) := by
      apply sum_congr rfl
      intro z _
      rw [coeff_inversion f z.1, coeff_inversion g z.2, sum_mul_sum, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      rw [AddChar.map_add_eq_mul]
      ring
    _ = _ := by rw [sum_comm]; simp only [setMode, sum_mul]

/-- Two-dimensional completion with separate one-dimensional ℓ¹ prices. -/
theorem completion_le (S : Finset (ZMod q × ZMod q)) (f g : ZMod q → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hS : OffZeroBound S B) :
    ‖(∑ z ∈ S, f z.1 * g z.2) - (S.card : ℂ) * (coeff f 0 * coeff g 0)‖ ≤
      B * (fourierL1 f * fourierL1 g) := by
  classical
  let F (p : ZMod q × ZMod q) := setMode S p * (coeff f p.1 * coeff g p.2)
  let W (p : ZMod q × ZMod q) := ‖coeff f p.1‖ * ‖coeff g p.2‖
  have h0 : F 0 = (S.card : ℂ) * (coeff f 0 * coeff g 0) := by simp [F]
  rw [completion_eq, ← h0]
  change ‖(∑ p, F p) - F 0‖ ≤ _
  rw [← sum_erase_add univ F (mem_univ 0), add_sub_cancel_right]
  calc
    _ ≤ ∑ p ∈ univ.erase 0, ‖F p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ univ.erase 0, B * W p := by
      apply sum_le_sum
      intro p hp
      simp only [F, W, norm_mul]
      exact mul_le_mul_of_nonneg_right (hS p (ne_of_mem_erase hp)) (by positivity)
    _ ≤ ∑ p, B * W p := sum_le_sum_of_subset_of_nonneg (erase_subset ..)
      (fun p _ _ ↦ mul_nonneg hB (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by rw [← mul_sum, Fintype.sum_prod_type]; simp only [W, fourierL1, sum_mul_sum]

end

end Erdos970.Research.Sheet57.Curtain
