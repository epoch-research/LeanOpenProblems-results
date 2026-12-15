import Submission.Maynard.OutsiderLocal
import Submission.Maynard.PrimeCollisionExpansion

/-!
# A positive diagonal for the outside-prime local form

The outside-root conditions split into independent restrictions on each
coefficient vector.  After applying those restrictions to the coefficients,
the outsider local form is an independent-coordinate reciprocal-totient
quadratic form minus an explicit signed cross-coordinate collision term.
The independent form has an exact sum-of-squares Selberg diagonal.  All
identities in this file are finite; no estimate of the collision term or of
the shifted coefficient transform is assumed.
-/

open Finset
open scoped BigOperators

namespace Maynard.OutsiderDiagonal

open Maynard.MultiSieve Maynard.MultiCRT Maynard.CoefficientSupport
open Maynard.IdealDiagonal Maynard.PrimeKernel Maynard.SeparatedLocal
open Maynard.OutsiderLocal

/-- A divisor vector is allowed by the distances from an outside shift. -/
def DistanceAllowed {k : ℕ} (h : Fin k → ℕ) (s : ℕ) (d : Fin k → ℕ) : Prop :=
  ∀ i, Nat.Coprime (Nat.dist s (h i)) (d i)

instance distanceAllowedDecidable {k : ℕ} (h : Fin k → ℕ) (s : ℕ) (d : Fin k → ℕ) :
    Decidable (DistanceAllowed h s d) := by
  unfold DistanceAllowed
  infer_instance

/-- Truncation of coefficients at the outside-prime distance conditions. -/
noncomputable def distanceTruncate {k : ℕ} (h : Fin k → ℕ) (s : ℕ)
    (coeff : (Fin k → ℕ) → ℝ) (d : Fin k → ℕ) : ℝ :=
  if DistanceAllowed h s d then coeff d else 0

/-- Coprimality to an lcm splits into the two coefficient restrictions. -/
theorem distance_allowed_lcm_iff {k : ℕ} (h d e : Fin k → ℕ) (s : ℕ) :
    (∀ i, Nat.Coprime (Nat.dist s (h i)) (coordLcm d e i)) ↔
      DistanceAllowed h s d ∧ DistanceAllowed h s e := by
  constructor
  · intro hc
    constructor <;> intro i
    · exact Nat.Coprime.of_dvd_right (Nat.dvd_lcm_left _ _) (hc i)
    · exact Nat.Coprime.of_dvd_right (Nat.dvd_lcm_right _ _) (hc i)
  · rintro ⟨hd, he⟩ i
    exact Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _) ((hd i).mul_right (he i))

/-- The independent-coordinate prime lcm form after distance truncation. -/
noncomputable def outsiderIdeal {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D,
    distanceTruncate h s coeff d * distanceTruncate h s coeff e /
      ∏ i, ((coordLcm d e i).totient : ℝ)

/-- The signed contribution from collisions between different coordinates. -/
noncomputable def outsiderCollision {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D,
    if PairwiseCoordinates d e then 0 else
      distanceTruncate h s coeff d * distanceTruncate h s coeff e /
        ∏ i, ((coordLcm d e i).totient : ℝ)

/-- The independent form splits exactly into the true outside local form
and the signed cross-coordinate collision contribution. -/
theorem outsiderIdeal_eq_local_add_collision {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ) :
    outsiderIdeal D coeff h s = outsiderLocalForm D coeff h s +
      outsiderCollision D coeff h s := by
  classical
  unfold outsiderIdeal outsiderLocalForm outsiderCollision
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hp : PairwiseCoordinates d e
  · have hφ : (commonModulus d e).totient =
        ∏ i, (coordLcm d e i).totient := by
      rw [commonModulus_eq_prod d e hp]
      exact totient_prod_pairwise _ _ (fun a ha b hb hab => hp a b hab)
    rw [hφ, Nat.cast_prod]
    simp only [distance_allowed_lcm_iff]
    by_cases hd' : DistanceAllowed h s d <;> by_cases he' : DistanceAllowed h s e <;>
      simp [hp, hd', he', distanceTruncate]
  · simp [hp]

/-- A finite Selberg square diagonal for the independent outside form. -/
theorem outsiderIdeal_eq_diagonal {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    outsiderIdeal D coeff h s =
      ∑ u ∈ GPY.DivisorHarmonic.boxTuples k R, vectorG u *
        (∑ d ∈ D, if VectorDvd u d ∧ DistanceAllowed h s d then
          coeff d / vectorPhi d else 0) ^ 2 := by
  classical
  let c := distanceTruncate h s coeff
  let U := GPY.DivisorHarmonic.boxTuples k R
  have hk : ∀ d ∈ D, ∀ e ∈ D,
      (1 : ℝ) / ∏ i, ((coordLcm d e i).totient : ℝ) =
        ∑ u ∈ U, vectorG u * primeIncidence u d * primeIncidence u e := by
    intro d hd e he
    exact reciprocal_totient_lcm_product_eq_kernel (hpos d hd) (hpos e he)
      (hbound d hd) (hsq d hd)
  calc
    outsiderIdeal D coeff h s =
        ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ U,
          c d * c e * (vectorG u * primeIncidence u d * primeIncidence u e) := by
      unfold outsiderIdeal
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.mul_sum, ← hk d hd e he]
      ring
    _ = ∑ u ∈ U, vectorG u * (∑ d ∈ D, c d * primeIncidence u d) ^ 2 :=
      gram_rearrange D U c vectorG primeIncidence
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u hu
      congr 2
      apply Finset.sum_congr rfl
      intro d hd
      by_cases hdu : VectorDvd u d <;> by_cases hallow : DistanceAllowed h s d <;>
        simp [c, distanceTruncate, primeIncidence, hdu, hallow, div_eq_mul_inv]

/-- Consequently the ideal form is nonnegative, for arbitrary real
coefficients. -/
theorem outsiderIdeal_nonneg {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (s : ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    0 ≤ outsiderIdeal D coeff h s := by
  rw [outsiderIdeal_eq_diagonal D coeff h s hpos hbound hsq]
  exact Finset.sum_nonneg (fun u hu => mul_nonneg (vectorG_nonneg u) (sq_nonneg _))

/-- The exact outsider local form is the positive diagonal minus the
explicit signed collision. -/
theorem outsiderLocalForm_eq_diagonal_sub_collision {k R : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (s : ℕ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    outsiderLocalForm D coeff h s =
      (∑ u ∈ GPY.DivisorHarmonic.boxTuples k R, vectorG u *
        (∑ d ∈ D, if VectorDvd u d ∧ DistanceAllowed h s d then
          coeff d / vectorPhi d else 0) ^ 2) - outsiderCollision D coeff h s := by
  have h₁ := outsiderIdeal_eq_local_add_collision D coeff h s
  have h₂ := outsiderIdeal_eq_diagonal D coeff h s hpos hbound hsq
  linarith

#print axioms distance_allowed_lcm_iff
#print axioms outsiderIdeal_eq_local_add_collision
#print axioms outsiderIdeal_eq_diagonal
#print axioms outsiderLocalForm_eq_diagonal_sub_collision

end Maynard.OutsiderDiagonal
