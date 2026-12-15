import Submission.GPY.PerronZetaBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Euler-summation terms for the Riemann zeta function

The entire summands below are the pole-cleared error terms in first-order
Euler summation.  We prove an exact integral identity and a uniform bound in
the right half-plane without using the prime number theorem or any zero-free
region.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 8000000
namespace GPY.ZetaEulerTerm

/-- The `n`-th pole-cleared Euler-summation remainder.  We use `n+1` so
all bases are positive. -/
noncomputable def eulerTerm (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) +
    ((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)

/-- The term is `(s-1)` times the error in approximating a unit-interval
integral by its left endpoint. -/
theorem eulerTerm_eq_integral (n : ℕ) (s : ℂ) :
    eulerTerm n s = (s - 1) *
      (∫ x : ℝ in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ),
        ((n + 1 : ℕ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)) := by
  let a : ℝ := (n + 1 : ℕ)
  let b : ℝ := (n + 2 : ℕ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.succ_pos n
  have hab : b = a + 1 := by dsimp [a, b]; push_cast; ring
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    intro hz
    have := hz.1
    linarith
  have hint : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume a b :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
  by_cases hs : s = 1
  · subst s
    simp [eulerTerm, Complex.cpow_zero, show ((n + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n,
      show ((n + 2 : ℕ) : ℂ) ≠ 0 by exact_mod_cast (by omega : n + 2 ≠ 0)]
  · have he : -s ≠ (-1 : ℂ) := by intro h; apply hs; linear_combination -h
    have hi := integral_cpow (a := a) (b := b) (r := -s) (Or.inr ⟨he, h0⟩)
    have hd : -s + 1 = -(s - 1) := by ring
    have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have hcasta : (a : ℂ) = ((n + 1 : ℕ) : ℂ) := by dsimp [a]
    have hcastb : (b : ℂ) = ((n + 2 : ℕ) : ℂ) := by dsimp [b]
    change eulerTerm n s = (s - 1) *
      (∫ x : ℝ in a..b, ((n + 1 : ℕ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s))
    have hlen : b - a = 1 := by linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, hlen]
    simp only [one_smul]
    rw [hi, hcasta, hcastb]
    unfold eulerTerm
    have hp : -s + 1 = 1 - s := by ring
    rw [hp]
    field_simp
    <;> ring

/-- The complex power varies by at most `‖s‖ n^(-Re(s)-1)` on a unit
interval beginning at the positive integer `n+1`. -/
theorem norm_cpow_sub_left_le (n : ℕ) (s : ℂ) (hs : 0 < s.re)
    (x : ℝ) (hx : x ∈ Set.Icc ((n + 1 : ℕ) : ℝ) ((n + 2 : ℕ) : ℝ)) :
    ‖(x : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
  let a : ℝ := (n + 1 : ℕ)
  let b : ℝ := (n + 2 : ℕ)
  let C : ℝ := ‖s‖ * a ^ (-s.re - 1)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast Nat.succ_pos n
  have hab : b = a + 1 := by dsimp [a, b]; push_cast; ring
  have hs0 : s ≠ 0 := by intro h; subst s; simp at hs
  have hdiff : ∀ y ∈ Set.Icc a b,
      HasDerivWithinAt (fun y : ℝ => (y : ℂ) ^ (-s))
        ((-s) * (y : ℂ) ^ (-s - 1)) (Set.Icc a b) y := by
    intro y hy
    have hy0 : y ≠ 0 := (lt_of_lt_of_le ha hy.1).ne'
    exact (hasDerivAt_ofReal_cpow_const hy0 (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hbound : ∀ y ∈ Set.Ico a b, ‖(-s) * (y : ℂ) ^ (-s - 1)‖ ≤ C := by
    intro y hy
    have hya : a ≤ y := hy.1
    have hyp : 0 < y := lt_of_lt_of_le ha hya
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hyp]
    simp only [neg_re, sub_re, one_re]
    dsimp [C]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hya (by linarith))
      (norm_nonneg s)
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hbound x hx
  have hxle : x - a ≤ 1 := by
    have hx2 : x ≤ b := hx.2
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hle : C * (x - a) ≤ C := by nlinarith
  exact hm.trans hle

/-- First-order Euler-summation remainder, uniformly for every complex
parameter with positive real part. -/
theorem norm_eulerTerm_le (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖eulerTerm n s‖ ≤ ‖s - 1‖ * ‖s‖ *
      (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
  rw [eulerTerm_eq_integral, norm_mul]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := ((n + 1 : ℕ) : ℝ)) (b := ((n + 2 : ℕ) : ℝ))
    (C := ‖s‖ * (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)))
    (f := fun x : ℝ => ((n + 1 : ℕ) : ℂ) ^ (-s) - (x : ℂ) ^ (-s)) (by
      intro x hx
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
      rw [Set.uIoc_of_le hle] at hx
      rw [norm_sub_rev]
      exact norm_cpow_sub_left_le n s hs x ⟨hx.1.le, hx.2⟩)
  have hlen : |(((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ))| = 1 := by push_cast; ring_nf; norm_num
  rw [hlen, mul_one] at hI
  calc
    _ ≤ ‖s - 1‖ * (‖s‖ * (((n + 1 : ℕ) : ℝ) ^ (-s.re - 1))) :=
      mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = _ := by ring

#print axioms eulerTerm_eq_integral
#print axioms norm_cpow_sub_left_le
#print axioms norm_eulerTerm_le
end GPY.ZetaEulerTerm
