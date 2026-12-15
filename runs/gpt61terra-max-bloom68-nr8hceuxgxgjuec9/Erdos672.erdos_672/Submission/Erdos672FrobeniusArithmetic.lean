import Mathlib

/-!
# Finite-field arithmetic for the `(5,5)` reduction obstruction

The source curve is `y^5 = ∏_{i=0}^4 (t+i)`.  For field cardinalities
`7^j` with `j = 1,2,3`, the fifth-power map is bijective, so the affine
points together with the infinity slopes have cardinality `7^j+1`.

This file proves the finite-field counting statement and numerical Frobenius
polynomial identities only.  Identifying the finite union with the smooth
projective curve, the Weil/Frobenius argument, and the Jacobian and torsion
consequences are not formalized here; see `/workspace/Erdos672_reduction_report.md`.
No theorem from the specification is imported.
-/

set_option maxHeartbeats 0

open Polynomial

namespace Erdos672FrobeniusArithmetic

/-- Raising to a positive exponent coprime to the order of the unit group
is bijective on the whole finite field, including zero. -/
theorem finite_field_pow_bijective {F : Type*} [Field F] [Fintype F]
    (m : ℕ) (hm : 0 < m) (hcop : (Fintype.card F - 1).Coprime m) :
    Function.Bijective (fun x : F => x^m) := by
  classical
  have hunit : (Nat.card Fˣ).Coprime m := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
    exact hcop
  have hbij : Function.Bijective (fun x : Fˣ => x^m) :=
    Nat.Coprime.pow_left_bijective hunit
  have hsurj : Function.Surjective (fun x : F => x^m) := by
    intro x
    by_cases hx : x = 0
    · subst x
      exact ⟨0, by simp [hm.ne']⟩
    · obtain ⟨u,hu⟩ := hbij.2 (Units.mk0 x hx)
      refine ⟨(u : F), ?_⟩
      have hv := congrArg (fun v : Fˣ => (v : F)) hu
      simpa using hv
  exact ⟨(Finite.injective_iff_surjective).2 hsurj, hsurj⟩

/-- For any right-hand side `f`, a bijective power map gives exactly one
point above every affine coordinate. -/
theorem affine_graph_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (f : F → F) (hbij : Function.Bijective (fun x : F => x^m)) :
    Fintype.card {P : F × F // P.2^m = f P.1} = Fintype.card F := by
  classical
  let e : F ≃ F := Equiv.ofBijective (fun x : F => x^m) hbij
  let G : {P : F × F // P.2^m = f P.1} ≃ F := {
    toFun := fun P => P.val.1
    invFun := fun t => ⟨(t,e.symm (f t)), by
      change e (e.symm (f t)) = f t
      exact e.apply_symm_apply _⟩
    left_inv := by
      intro P
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change e.symm (f P.val.1) = P.val.2
        apply e.injective
        rw [e.apply_symm_apply]
        change f P.val.1 = P.val.2^m
        exact P.property.symm
    right_inv := by intro t; rfl }
  exact Fintype.card_congr G

/-- A bijective power map has a unique root of one. -/
theorem one_root_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hbij : Function.Bijective (fun x : F => x^m)) :
    Fintype.card {y : F // y^m=1} = 1 := by
  classical
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨1, by simp⟩, ?_⟩
  intro y
  apply Subtype.ext
  apply hbij.1
  simpa using y.property

/-- Applicable to every finite field, not just a particular representation. -/
theorem affine_and_slopes_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) (hm : 0 < m) (hcop : (Fintype.card F - 1).Coprime m)
    (f : F → F) :
    Fintype.card ({P : F × F // P.2^m = f P.1} ⊕ {y : F // y^m=1}) =
      Fintype.card F + 1 := by
  have hbij := finite_field_pow_bijective m hm hcop
  rw [Fintype.card_sum, affine_graph_card m f hbij, one_root_card m hbij]

theorem fifth_coprime_7_extensions :
    (7^1-1).Coprime 5 ∧ (7^2-1).Coprime 5 ∧ (7^3-1).Coprime 5 := by
  norm_num

theorem fifth_counts_7_extensions {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (j : ℕ) (hj : 1 ≤ j ∧ j ≤ 3) (hcard : Fintype.card F = 7^j)
    (f : F → F) :
    Fintype.card ({P : F × F // P.2^5 = f P.1} ⊕ {y : F // y^5=1}) =
      7^j+1 := by
  have hc : (Fintype.card F-1).Coprime 5 := by
    rw [hcard]
    rcases hj with ⟨hlo, hhi⟩
    interval_cases j <;> norm_num
  simpa [hcard] using affine_and_slopes_card 5 (by norm_num) hc f

/-- The integral polynomial and its value predicted for the Jacobian by the
geometric Frobenius calculation.  These statements do not themselves assert
that a Jacobian has this polynomial or cardinality. -/
theorem frobenius_polynomial_expansion :
    (X^4 + (49 : ℤ[X]))^3 =
      X^12 + (147 : ℤ[X])*X^8 + (7203 : ℤ[X])*X^4 + (117649 : ℤ[X]) := by
  ring

theorem predicted_jacobian_order : (1+49 : ℕ)^3 = 125000 := by norm_num

theorem torsion_divisibility_obstructions :
    ¬ 3 ∣ (125000 : ℕ) ∧ ¬ 16 ∣ (125000 : ℕ) := by norm_num

#print axioms finite_field_pow_bijective
#print axioms affine_graph_card
#print axioms one_root_card
#print axioms affine_and_slopes_card
#print axioms fifth_coprime_7_extensions
#print axioms fifth_counts_7_extensions
#print axioms frobenius_polynomial_expansion
#print axioms predicted_jacobian_order
#print axioms torsion_divisibility_obstructions

end Erdos672FrobeniusArithmetic
