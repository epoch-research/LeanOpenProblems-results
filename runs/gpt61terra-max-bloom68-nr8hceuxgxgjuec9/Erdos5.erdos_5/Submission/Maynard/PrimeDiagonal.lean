import Submission.Maynard.PrimeKernel

/-!
# Exact multidimensional prime-coordinate diagonal

The independent-coordinate prime form admits an exact finite Selberg
`g`-diagonal, including the zero local factor at `2`.  The actual separated
prime form is this ideal diagonal minus an explicit signed cross-coordinate
collision contribution.  No estimate of the collision or evaluation of
prime dual variables is claimed here.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeDiagonal

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.SeparatedLocal Maynard.SeparatedForms
open Maynard.PrimeKernel GPY.DivisorHarmonic

/-- Discard divisor vectors that meet the selected prime coordinate. -/
noncomputable def primeTruncate {k : ℕ} (i : Fin k)
    (coeff : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  if d i = 1 then coeff d else 0

/-- Independent-coordinate prime lcm form, without the cross-coordinate
coprimality restriction. -/
noncomputable def idealPrimeForm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D,
    primeTruncate i coeff d * primeTruncate i coeff e /
      ∏ j, ((coordLcm d e j).totient : ℝ)

/-- Forward Selberg variables for a prime coordinate. -/
noncomputable def primeDualY {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) : ℝ :=
  vectorMu u * vectorG u *
    ∑ d ∈ D, if VectorDvd u d ∧ d i = 1 then coeff d / vectorPhi d else 0

/-- The ideal prime form has an exact division-free `g`-diagonal. -/
theorem idealPrimeForm_eq_diagonal {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hbound : ∀ d ∈ D, ∀ j, d j ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j)) :
    idealPrimeForm D coeff i =
      ∑ u ∈ boxTuples k R, vectorG u *
        (∑ d ∈ D, if VectorDvd u d ∧ d i = 1 then coeff d / vectorPhi d else 0) ^ 2 := by
  classical
  have hk : ∀ d ∈ D, ∀ e ∈ D,
      (1 : ℝ) / ∏ j, ((coordLcm d e j).totient : ℝ) =
        ∑ u ∈ boxTuples k R, vectorG u * primeIncidence u d * primeIncidence u e := by
    intro d hd e he
    exact reciprocal_totient_lcm_product_eq_kernel (hpos d hd) (hpos e he) (hbound d hd) (hsq d hd)
  calc
    idealPrimeForm D coeff i =
        ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ boxTuples k R,
          primeTruncate i coeff d * primeTruncate i coeff e *
            (vectorG u * primeIncidence u d * primeIncidence u e) := by
      unfold idealPrimeForm
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.mul_sum, ← hk d hd e he]
      ring
    _ = ∑ u ∈ boxTuples k R, vectorG u *
        (∑ d ∈ D, primeTruncate i coeff d * primeIncidence u d) ^ 2 :=
      gram_rearrange D (boxTuples k R) (primeTruncate i coeff) vectorG primeIncidence
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 2
      apply Finset.sum_congr rfl
      intro d hd
      by_cases h : VectorDvd u d <;> by_cases hi : d i = 1 <;>
        simp [primeTruncate, primeIncidence, h, hi, div_eq_mul_inv]

/-- The ideal prime form is nonnegative for any real coefficients. -/
theorem idealPrimeForm_nonneg {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hbound : ∀ d ∈ D, ∀ j, d j ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j)) :
    0 ≤ idealPrimeForm D coeff i := by
  rw [idealPrimeForm_eq_diagonal D coeff i hpos hbound hsq]
  exact Finset.sum_nonneg (fun u hu => mul_nonneg (vectorG_nonneg u) (sq_nonneg _))

/-- Standard `y^(m)` prime diagonal.  The real quotient is well-defined
also when `vectorG u=0`; in that case the entire term is zero. -/
theorem idealPrimeForm_eq_y_diagonal {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hbound : ∀ d ∈ D, ∀ j, d j ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j)) :
    idealPrimeForm D coeff i =
      ∑ u ∈ boxTuples k R, (primeDualY D coeff i u) ^ 2 / vectorG u := by
  rw [idealPrimeForm_eq_diagonal D coeff i hpos hbound hsq]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hg : vectorG u = 0
  · simp [hg, primeDualY]
  · by_cases hm : ∃ d ∈ D, VectorDvd u d ∧ d i = 1
    · obtain ⟨d, hd, hud, hdi⟩ := hm
      have hmu := vectorMu_sq_eq_one_of_divisor (hsq d hd) hud
      unfold primeDualY
      field_simp
      rw [hmu]
      ring
    · have hsum : (∑ d ∈ D,
          if VectorDvd u d ∧ d i = 1 then coeff d / vectorPhi d else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        have hno : ¬ (VectorDvd u d ∧ d i = 1) := fun h => hm ⟨d, hd, h⟩
        simp [hno]
      simp [primeDualY, hsum]

/-- Prime dual variables vanish when the selected coordinate is not one. -/
theorem primeDualY_eq_zero_of_coord_ne_one {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (i : Fin k) (u : Fin k → ℕ) (hu : u i ≠ 1) :
    primeDualY D coeff i u = 0 := by
  unfold primeDualY
  have hz : (∑ d ∈ D,
      if VectorDvd u d ∧ d i = 1 then coeff d / vectorPhi d else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hno : ¬ (VectorDvd u d ∧ d i = 1) := by
      rintro ⟨hud, hdi⟩
      have : u i ∣ 1 := by simpa [hdi] using hud i
      exact hu (Nat.dvd_one.mp this)
    simp [hno]
  rw [hz, mul_zero]

/-- The signed cross-coordinate contribution to the ideal prime form. -/
noncomputable def primeCollisionForm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) : ℝ := by
  classical
  exact ∑ d ∈ D, ∑ e ∈ D,
    if PairwiseCoordinates d e then 0 else
      primeTruncate i coeff d * primeTruncate i coeff e /
        ∏ j, ((coordLcm d e j).totient : ℝ)

/-- Exact split of the ideal prime form into the true separated form and
its signed collision contribution. -/
theorem idealPrimeForm_eq_primeForm_add_collision {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) :
    idealPrimeForm D coeff i = primeForm D coeff i + primeCollisionForm D coeff i := by
  classical
  unfold idealPrimeForm primeForm primeCollisionForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hp : PairwiseCoordinates d e <;> by_cases hd' : d i = 1 <;>
    by_cases he' : e i = 1 <;> simp [hp, hd', he', primeTruncate]

/-- Exact separated prime form in terms of the prime dual variables and a
signed collision correction. -/
theorem primeForm_eq_y_diagonal_sub_collision {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hbound : ∀ d ∈ D, ∀ j, d j ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ j, d j)) :
    primeForm D coeff i =
      (∑ u ∈ boxTuples k R, (primeDualY D coeff i u) ^ 2 / vectorG u) -
        primeCollisionForm D coeff i := by
  have h₁ := idealPrimeForm_eq_y_diagonal D coeff i hpos hbound hsq
  have h₂ := idealPrimeForm_eq_primeForm_add_collision D coeff i
  linarith

#print axioms idealPrimeForm_eq_diagonal
#print axioms idealPrimeForm_nonneg
#print axioms idealPrimeForm_eq_y_diagonal
#print axioms primeDualY_eq_zero_of_coord_ne_one
#print axioms idealPrimeForm_eq_primeForm_add_collision
#print axioms primeForm_eq_y_diagonal_sub_collision

end Maynard.PrimeDiagonal
