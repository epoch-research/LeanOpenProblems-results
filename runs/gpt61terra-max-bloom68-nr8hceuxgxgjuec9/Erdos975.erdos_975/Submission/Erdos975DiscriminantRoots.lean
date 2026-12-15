import Submission.Erdos975QuadraticAffineBound

/-!
# Quadratic congruences in the same discriminant square class

For `f = A X² + B X + C` with discriminant `d t²`, completion of the square
identifies the roots of `f` with the roots of `X²-d` modulo every modulus at
which `2 A t` is invertible.  This works modulo arbitrary composite moduli,
not just primes; no square-root choice or field structure is involved.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975DiscriminantRoots

open Erdos975SourceAudit

/-- A quadratic written in the usual coefficient order. -/
noncomputable def quadraticOfCoeffs (A B C₀ : ℤ) : ℤ[X] :=
  C A * X ^ 2 + C B * X + C C₀

/-- The ordinary discriminant of a polynomial of degree at most two. -/
def quadraticDiscriminant (f : ℤ[X]) : ℤ :=
  f.coeff 1 ^ 2 - 4 * f.coeff 2 * f.coeff 0

/-- Write every degree-two polynomial in coefficient form. -/
theorem quadratic_eq_coeffs (f : ℤ[X]) (hdeg : f.natDegree = 2) :
    f = quadraticOfCoeffs (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, hdeg]
  simp [quadraticOfCoeffs, Finset.sum_range_succ, add_comm, add_assoc]

/-- The leading coefficient of a nonzero degree-two polynomial is nonzero. -/
lemma quadratic_leadingCoeff_ne_zero (f : ℤ[X]) (hdeg : f.natDegree = 2) :
    f.coeff 2 ≠ 0 := by
  have hf : f ≠ 0 := by
    intro hf
    simp [hf] at hdeg
  simpa [← hdeg, Polynomial.coeff_natDegree] using
    (Polynomial.leadingCoeff_ne_zero.mpr hf)

/-- An integer whose absolute value is coprime to the modulus is a unit in
`ZMod`. -/
lemma isUnit_intCast_of_coprime (a : ℤ) (q : ℕ) (hcop : a.natAbs.Coprime q) :
    IsUnit (a : ZMod q) := by
  have h : IsUnit (a.natAbs : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  rcases Int.natAbs_eq a with ha | ha
  · rw [ha]
    simpa using h
  · rw [ha]
    simpa using h.neg

lemma quadraticOfCoeffs_eval (A B C₀ : ℤ) (q : ℕ) (x : ZMod q) :
    ((quadraticOfCoeffs A B C₀).map (Int.castRingHom (ZMod q))).eval x =
      (A : ZMod q) * x ^ 2 + (B : ZMod q) * x + (C₀ : ZMod q) := by
  simp [quadraticOfCoeffs]

/-- Completion of the square supplies an explicit equivalence of root sets
at any modulus for which `2*A` and `t` are units. -/
noncomputable def quadraticRootsEquiv (A B C₀ d t : ℤ) (q : ℕ)
    (hdisc : B ^ 2 - 4 * A * C₀ = d * t ^ 2)
    (h2A : IsUnit ((2 : ZMod q) * (A : ZMod q))) (ht : IsUnit (t : ZMod q)) :
    {x : ZMod q // ((quadraticOfCoeffs A B C₀).map
      (Int.castRingHom (ZMod q))).IsRoot x} ≃
      {x : ZMod q // (((X ^ 2 - C d : ℤ[X]).map
        (Int.castRingHom (ZMod q)))).IsRoot x} := by
  let u : (ZMod q)ˣ := h2A.unit
  let v : (ZMod q)ˣ := ht.unit
  let E : ZMod q ≃ ZMod q :=
    ((MulAction.toPerm u).trans (Equiv.addRight (B : ZMod q))).trans (MulAction.toPerm v⁻¹)
  have hE (x : ZMod q) : E x = (↑v⁻¹ : ZMod q) *
      ((2 : ZMod q) * (A : ZMod q) * x + (B : ZMod q)) := by
    simp [E, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, u, mul_add]
  have htE (x : ZMod q) : (t : ZMod q) * E x =
      (2 : ZMod q) * (A : ZMod q) * x + (B : ZMod q) := by
    rw [hE]
    change (↑v : ZMod q) * ((↑v⁻¹ : ZMod q) * _) = _
    simp [← mul_assoc]
  have hdisc' : (B : ZMod q) ^ 2 - 4 * (A : ZMod q) * (C₀ : ZMod q) =
      (d : ZMod q) * (t : ZMod q) ^ 2 := by
    have h := congrArg (fun z : ℤ ↦ (z : ZMod q)) hdisc
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using h
  have hsquare (x : ZMod q) : (t : ZMod q) ^ 2 * (E x ^ 2 - (d : ZMod q)) =
      (4 * (A : ZMod q)) *
        (((quadraticOfCoeffs A B C₀).map (Int.castRingHom (ZMod q))).eval x) := by
    rw [quadraticOfCoeffs_eval]
    have htE2 := congrArg (fun z : ZMod q ↦ z ^ 2) (htE x)
    linear_combination htE2 + hdisc'
  have h4A : IsUnit (4 * (A : ZMod q)) := by
    have h2 : IsUnit (2 : ZMod q) := isUnit_of_mul_isUnit_left h2A
    convert h2.mul h2A using 1; ring
  have ht2 : IsUnit ((t : ZMod q) ^ 2) := ht.pow 2
  apply E.subtypeEquiv
  intro x
  change (((quadraticOfCoeffs A B C₀).map (Int.castRingHom (ZMod q))).eval x = 0) ↔
    ((((X ^ 2 - C d : ℤ[X]).map (Int.castRingHom (ZMod q))).eval (E x)) = 0)
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  change (((quadraticOfCoeffs A B C₀).map (Int.castRingHom (ZMod q))).eval x = 0) ↔
    E x ^ 2 - (d : ZMod q) = 0
  constructor
  · intro hx
    apply ht2.mul_left_cancel
    rw [mul_zero, hsquare, hx, mul_zero]
  · intro hx
    apply h4A.mul_left_cancel
    rw [mul_zero, ← hsquare, hx, mul_zero]

/-- Equality of root coefficients at every modulus coprime to `2*A*t`. -/
theorem quadratic_rootCoeff_eq_of_coprime (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (d t : ℤ) (hdisc : quadraticDiscriminant f = d * t ^ 2)
    (q : ℕ) (hcop : (2 * f.coeff 2 * t).natAbs.Coprime q) :
    polynomialRootCoeff f q = polynomialRootCoeff (X ^ 2 - C d : ℤ[X]) q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hu := isUnit_intCast_of_coprime (2 * f.coeff 2 * t) q hcop
    have hu' : IsUnit (((2 : ZMod q) * (f.coeff 2 : ZMod q)) * (t : ZMod q)) := by
      simpa only [Int.cast_mul, Int.cast_ofNat] using hu
    have h2A := isUnit_of_mul_isUnit_left hu'
    have ht := isUnit_of_mul_isUnit_right hu'
    have heq := quadraticRootsEquiv (f.coeff 2) (f.coeff 1) (f.coeff 0) d t q
      hdisc h2A ht
    have hc := Nat.card_congr heq
    have hf : f = quadraticOfCoeffs (f.coeff 2) (f.coeff 1) (f.coeff 0) :=
      quadratic_eq_coeffs f hdeg
    have hc' := congrArg (fun n : ℕ ↦ (n : ℝ)) hc
    simp only [polynomialRootCoeff, ArithmeticFunction.coe_mk, if_neg hq]
    rw [hf]
    exact hc'

#print axioms quadraticRootsEquiv
#print axioms quadratic_rootCoeff_eq_of_coprime
end Erdos975DiscriminantRoots
