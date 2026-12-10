import Submission.Proof.Work7.RowSeries
import Submission.Proof.Work7.SmoothWindow
import Submission.Proof.Work25.PoissonRow

/-!
# Poisson truncation for a finite physical row

`rowMass A X d` counts the smooth weight at the sites `n ∈ [1,X]` with
`d ∣ A+n`. A representative `b` of this row gives phase `b/d` and scale `X/d`.
It need not be a least residue; in particular `b = -A` always works.
-/

set_option autoImplicit false

open scoped FourierTransform
open Erdos970.Work25 (rowMode rowMode_zero rowBound row_truncated poisson_row)

namespace Smooth7

variable {A b : ℤ} {X d : ℕ} {U τ₀ : ℝ}

/-- The physical finite count is the lattice sum in the coordinates of `poisson_row`. -/
theorem rowMass_eq_poisson_input (hX : 0 < X) (hd : 0 < d) (hb : (d : ℤ) ∣ A + b) :
    (rowMass A X d : ℂ) = ∑' n : ℤ, cw (((b : ℝ) / d + n) / ((X : ℝ) / d)) := by
  rw [rowMass_eq_tsum_of_label hX hd hb]
  refine tsum_congr fun n ↦ congrArg cw ?_
  rw [div_div_eq_mul_div, add_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'),
    mul_comm (n : ℝ) (d : ℝ)]

/-- Exact Poisson expansion of the finite physical row, with its actual representative. -/
theorem rowMass_poisson (hX : 0 < X) (hd : 0 < d) (hb : (d : ℤ) ∣ A + b) :
    (rowMass A X d : ℂ) = ∑' h : ℤ, rowMode (𝓕 cw) ((X : ℝ) / d) ((b : ℝ) / d) h := by
  rw [rowMass_eq_poisson_input hX hd hb]
  exact poisson_row cw (div_pos (Nat.cast_pos.mpr hX) (Nat.cast_pos.mpr hd)) _

/-- Truncate at any finite set containing zero and all modes strictly below `U` in the
physical scale. The tail bound is uniform in the modulus and in the representative. -/
theorem rowMass_truncated (hX : 0 < X) (hd : 0 < d) (hb : (d : ℤ) ∣ A + b)
    (hU : 0 ≤ U) (j : ℕ) (S : Finset ℤ) (h0 : 0 ∈ S)
    (hS : ∀ h ∉ S, U ≤ |(h : ℝ)| * ((X : ℝ) / d)) :
    ‖(rowMass A X d : ℂ) - ∑ h ∈ S, rowMode (𝓕 cw) ((X : ℝ) / d) ((b : ℝ) / d) h‖ ≤
      2 * rowBound (𝓕 cw) (j + 2) / (1 + U) ^ j := by
  rw [rowMass_eq_poisson_input hX hd hb]
  exact row_truncated cw (div_pos (Nat.cast_pos.mpr hX) (Nat.cast_pos.mpr hd)) hU _ j S h0 hS

/-- Remove just the zero mode: the main term is the real `mass * (X/d)`, coerced as a
whole, and all other retained modes stay in one signed complex sum. -/
theorem rowMass_truncated_erase_zero (hX : 0 < X) (hd : 0 < d) (hb : (d : ℤ) ∣ A + b)
    (hU : 0 ≤ U) (j : ℕ) (S : Finset ℤ) (h0 : 0 ∈ S)
    (hS : ∀ h ∉ S, U ≤ |(h : ℝ)| * ((X : ℝ) / d)) :
    ‖(rowMass A X d : ℂ) - (mass * ((X : ℝ) / d) : ℝ) -
      ∑ h ∈ S.erase 0, rowMode (𝓕 cw) ((X : ℝ) / d) ((b : ℝ) / d) h‖ ≤
      2 * rowBound (𝓕 cw) (j + 2) / (1 + U) ^ j := by
  have H := rowMass_truncated hX hd hb hU j S h0 hS
  rw [← S.add_sum_erase _ h0, rowMode_zero, fourier_cw_zero, ← Complex.ofReal_mul,
    mul_comm ((X : ℝ) / d) mass, sub_add_eq_sub_sub] at H
  exact H

/-- A single dyadic cutoff can serve many physical rows. `S` need only contain
`|h| * τ₀ ≤ U`; `τ₀ ≤ 4 * (X/d)` then permits truncation at `U/4` in each row. -/
theorem rowMass_truncated_dyadic (hX : 0 < X) (hd : 0 < d) (hb : (d : ℤ) ∣ A + b)
    (hU : 0 ≤ U) (hτ : τ₀ ≤ 4 * ((X : ℝ) / d)) (j : ℕ) (S : Finset ℤ)
    (hS : ∀ h : ℤ, |(h : ℝ)| * τ₀ ≤ U → h ∈ S) :
    ‖(rowMass A X d : ℂ) - (mass * ((X : ℝ) / d) : ℝ) -
      ∑ h ∈ S.erase 0, rowMode (𝓕 cw) ((X : ℝ) / d) ((b : ℝ) / d) h‖ ≤
      2 * rowBound (𝓕 cw) (j + 2) / (1 + U / 4) ^ j := by
  have h0 : (0 : ℤ) ∈ S := hS 0 (by simpa only [Int.cast_zero, abs_zero, zero_mul] using hU)
  apply rowMass_truncated_erase_zero hX hd hb (by positivity) j S h0
  intro h hh
  have h₁ := lt_of_not_ge (mt (hS h) hh)
  have h₂ := mul_le_mul_of_nonneg_left hτ (abs_nonneg (h : ℝ))
  linarith

/-- Dyadic truncation at the canonical representative `-A`, with no CRT premise. -/
theorem rowMass_truncated_dyadic_neg (A : ℤ) (hX : 0 < X) (hd : 0 < d)
    (hU : 0 ≤ U) (hτ : τ₀ ≤ 4 * ((X : ℝ) / d)) (j : ℕ) (S : Finset ℤ)
    (hS : ∀ h : ℤ, |(h : ℝ)| * τ₀ ≤ U → h ∈ S) :
    ‖(rowMass A X d : ℂ) - (mass * ((X : ℝ) / d) : ℝ) -
      ∑ h ∈ S.erase 0, rowMode (𝓕 cw) ((X : ℝ) / d) (-(A : ℝ) / d) h‖ ≤
      2 * rowBound (𝓕 cw) (j + 2) / (1 + U / 4) ^ j := by
  simpa only [Int.cast_neg] using
    rowMass_truncated_dyadic (A := A) (b := -A) hX hd (by simp) hU hτ j S hS

end Smooth7
