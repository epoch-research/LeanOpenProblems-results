import Submission.Maynard.IdealDiagonal

/-!
# The multidimensional Selberg `y` variables and exact collision correction

For product-squarefree divisor support, define the usual forward Selberg
variables `yᵤ = (∏ μ(uᵢ)φ(uᵢ)) ∑_{uᵢ|dᵢ} λ_d/∏dᵢ`.  The independent-
coordinate mass form is exactly `∑ yᵤ²/∏φ(uᵢ)`.  The actual separated
fixed-tuple form equals this diagonal *minus an explicit signed collision
form*, which retains all pairs whose coordinate lcms are not pairwise
coprime.  No estimate of that collision form or asymptotic of the diagonal
is claimed.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.DualDiagonal

open Maynard.MultiSieve Maynard.MultiMass Maynard.CoefficientSupport
open Maynard.SeparatedLocal Maynard.SeparatedForms Maynard.IdealDiagonal
open GPY.DivisorHarmonic

/-- Product of the coordinate Möbius values, cast to the reals. -/
noncomputable def vectorMu {k : ℕ} (u : Fin k → ℕ) : ℝ :=
  ∏ i, ((μ (u i) : ℤ) : ℝ)

/-- The forward multidimensional Selberg variable attached to arbitrary
finite divisor coefficients. -/
noncomputable def dualY {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ) : ℝ :=
  vectorMu u * vectorPhi u *
    ∑ d ∈ D, if VectorDvd u d then coeff d / vectorDen d else 0

/-- Every coordinate divisor of a product-squarefree vector is squarefree. -/
theorem squarefree_coord_of_vectorDvd {k : ℕ} {u d : Fin k → ℕ}
    (hsq : Squarefree (∏ i, d i)) (hud : VectorDvd u d) (i : Fin k) :
    Squarefree (u i) := by
  apply Squarefree.squarefree_of_dvd ((hud i).trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) hsq

/-- The squared product Möbius factor is exactly one for coordinate divisors
of a product-squarefree vector. -/
theorem vectorMu_sq_eq_one_of_divisor {k : ℕ} {u d : Fin k → ℕ}
    (hsq : Squarefree (∏ i, d i)) (hud : VectorDvd u d) : vectorMu u ^ 2 = 1 := by
  unfold vectorMu
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro i hi
  have hsq' := squarefree_coord_of_vectorDvd hsq hud i
  exact_mod_cast (ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq')

/-- A vector in the positive box has a positive product of totients. -/
theorem vectorPhi_pos_of_mem_box {k R : ℕ} {u : Fin k → ℕ} (hu : u ∈ boxTuples k R) :
    0 < vectorPhi u := by
  have hu' := Fintype.mem_piFinset.mp hu
  unfold vectorPhi
  apply Finset.prod_pos
  intro i hi
  have hpos : 0 < u i := (Finset.mem_Icc.mp (hu' i)).1
  exact_mod_cast (Nat.totient_pos.mpr hpos)

/-- If no support vector is divisible by `u`, its dual variable vanishes. -/
theorem dualY_eq_zero_of_no_multiple {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (u : Fin k → ℕ)
    (hno : ∀ d ∈ D, ¬ VectorDvd u d) : dualY D coeff u = 0 := by
  unfold dualY
  have hz : (∑ d ∈ D, if VectorDvd u d then coeff d / vectorDen d else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    simp [hno d hd]
  rw [hz, mul_zero]

/-- The exact squarefree `y`-diagonal for the unrestricted independent-
coordinate mass form. -/
theorem idealMassForm_eq_y_diagonal {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    idealMassForm D coeff = ∑ u ∈ boxTuples k R, (dualY D coeff u) ^ 2 / vectorPhi u := by
  rw [idealMassForm_eq_diagonal D coeff hpos hbound]
  apply Finset.sum_congr rfl
  intro u hu
  have hphi := vectorPhi_pos_of_mem_box hu
  by_cases hm : ∃ d ∈ D, VectorDvd u d
  · obtain ⟨d, hd, hud⟩ := hm
    have hmu := vectorMu_sq_eq_one_of_divisor (hsq d hd) hud
    unfold dualY
    field_simp
    nlinarith [hmu]
  · have hno : ∀ d ∈ D, ¬ VectorDvd u d := by
      intro d hd hud
      exact hm ⟨d, hd, hud⟩
    have hzsum : (∑ d ∈ D, if VectorDvd u d then coeff d / vectorDen d else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      simp [hno d hd]
    rw [hzsum, dualY_eq_zero_of_no_multiple D coeff u hno]
    simp

/-- The signed contribution of pairs with cross-coordinate collisions. -/
noncomputable def collisionForm {k : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) : ℝ := by
  classical
  exact ∑ d ∈ D, ∑ e ∈ D,
    if PairwiseCoordinates d e then 0 else
      coeff d * coeff e / ∏ i, (coordLcm d e i : ℝ)

/-- The unrestricted form splits exactly into the true separated form and
the signed collision contribution. -/
theorem idealMassForm_eq_massForm_add_collision {k : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) :
    idealMassForm D coeff = massForm D coeff + collisionForm D coeff := by
  classical
  unfold idealMassForm massForm collisionForm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hp : PairwiseCoordinates d e <;> simp [hp]

/-- Exact true separated mass form: the standard Selberg diagonal minus the
explicit signed cross-coordinate collision form. -/
theorem massForm_eq_y_diagonal_sub_collision {k R : ℕ} (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ)
    (hpos : ∀ d ∈ D, ∀ i, 0 < d i)
    (hbound : ∀ d ∈ D, ∀ i, d i ≤ R)
    (hsq : ∀ d ∈ D, Squarefree (∏ i, d i)) :
    massForm D coeff =
      (∑ u ∈ boxTuples k R, (dualY D coeff u) ^ 2 / vectorPhi u) - collisionForm D coeff := by
  have h₁ := idealMassForm_eq_y_diagonal D coeff hpos hbound hsq
  have h₂ := idealMassForm_eq_massForm_add_collision D coeff
  linarith

#print axioms vectorMu_sq_eq_one_of_divisor
#print axioms vectorPhi_pos_of_mem_box
#print axioms idealMassForm_eq_y_diagonal
#print axioms idealMassForm_eq_massForm_add_collision
#print axioms massForm_eq_y_diagonal_sub_collision

end Maynard.DualDiagonal
