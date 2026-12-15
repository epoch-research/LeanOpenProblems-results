import Submission.Erdos975GoodPrimes

/-!
# Monic normalization of nonmonic irreducible integer polynomials

Mathlib's `integralNormalization` is the polynomial `a^(d-1) f(Y/a)`,
with `a = f.leadingCoeff`.  This file proves it is monic of the same degree,
irreducible for each nonconstant irreducible integer polynomial, and has the
same root counts as `f` at every modulus coprime to `a`.  The root bijection
is valid at composite moduli and prime powers, not just prime fields.

These are algebraic ingredients only; they do not assert a positive root mean.
-/

open Polynomial
open scoped NumberField nonZeroDivisors
namespace Erdos975NonmonicNormalization

open Erdos975SourceAudit Erdos975GoodPrimes

section ScaleRoots
variable {F : Type*} [Field F]

/-- Scaling roots does not create or destroy units in a polynomial ring over
a field. -/
theorem scaleRoots_isUnit_iff (Q : F[X]) (a : F) :
    IsUnit (Q.scaleRoots a) ↔ IsUnit Q := by
  constructor
  · intro h
    have hd : Q.natDegree = 0 := by
      simpa only [Polynomial.natDegree_scaleRoots] using
        (Polynomial.natDegree_eq_zero_of_isUnit h)
    have hQ := Polynomial.eq_C_of_natDegree_eq_zero hd
    rw [hQ] at h ⊢
    simpa only [Polynomial.scaleRoots_C] using h
  · intro h
    obtain ⟨c, hc, hQ⟩ := Polynomial.isUnit_iff.mp h
    rw [← hQ, Polynomial.scaleRoots_C]
    exact Polynomial.isUnit_C.mpr hc

/-- Invertible scaling of the variable preserves irreducibility. -/
theorem irreducible_scaleRoots (Q : F[X]) (a : F) (ha : a ≠ 0)
    (hQ : Irreducible Q) : Irreducible (Q.scaleRoots a) := by
  apply irreducible_iff.mpr
  refine ⟨fun hu ↦ hQ.not_isUnit ((scaleRoots_isUnit_iff Q a).mp hu), ?_⟩
  intro U V hUV
  have hback := congrArg (fun W : F[X] ↦ W.scaleRoots a⁻¹) hUV
  rw [← Polynomial.scaleRoots_mul, mul_inv_cancel₀ ha, Polynomial.scaleRoots_one,
    Polynomial.mul_scaleRoots_of_noZeroDivisors] at hback
  rcases hQ.isUnit_or_isUnit hback with h | h
  · exact Or.inl ((scaleRoots_isUnit_iff U a⁻¹).mp h)
  · exact Or.inr ((scaleRoots_isUnit_iff V a⁻¹).mp h)
end ScaleRoots

/-- Monic normalization of any nonzero integral polynomial is monic. -/
theorem normalization_monic (f : ℤ[X]) (hf : f ≠ 0) :
    f.integralNormalization.Monic := Polynomial.monic_integralNormalization hf

/-- The degree of the normalization is unchanged. -/
theorem normalization_degree (f : ℤ[X]) :
    f.integralNormalization.natDegree = f.natDegree := Polynomial.natDegree_integralNormalization

/-- A nonconstant irreducible integer polynomial has irreducible monic
normalization; primitive content is automatic. -/
theorem normalization_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) : Irreducible f.integralNormalization := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  have hQ : Irreducible (f.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have hcoeff : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
  have hcoeffQ : ((f.leadingCoeff : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hcoeff
  have hscale := irreducible_scaleRoots (f.map (Int.castRingHom ℚ))
    (f.leadingCoeff : ℚ) hcoeffQ hQ
  have hmap := congrArg (fun Q : ℤ[X] ↦ Q.map (Int.castRingHom ℚ))
    (Polynomial.integralNormalization_mul_C_leadingCoeff f)
  rw [Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_scaleRoots f f.leadingCoeff (Int.castRingHom ℚ) hcoeffQ] at hmap
  simp only [Int.coe_castRingHom] at hmap
  rw [← hmap, irreducible_mul_isUnit (Polynomial.isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr hcoeffQ))] at hscale
  exact Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom ℚ) _
    (normalization_monic f hirr.ne_zero) hscale

/-- The leading coefficient is invertible modulo any modulus coprime to its
absolute value, including composite moduli. -/
theorem intCast_isUnit_of_coprime_natAbs (a : ℤ) (q : ℕ)
    (h : a.natAbs.Coprime q) : IsUnit (a : ZMod q) := by
  have hu : IsUnit ((a.natAbs : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr h
  obtain ha | ha := (Int.natAbs_eq_iff (a := a) (n := a.natAbs)).mp rfl
  · rw [ha, Int.cast_natCast]
    exact hu
  · rw [ha, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

/-- The polynomial identity underlying the normalization over any commutative
ring, with no nonvanishing or unit hypothesis. -/
theorem normalization_eval_mul (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (R : Type*) [CommRing R] (φ : ℤ →+* R) (x : R) :
    (f.integralNormalization.map φ).eval (φ f.leadingCoeff * x) =
      (φ f.leadingCoeff) ^ (f.natDegree - 1) * (f.map φ).eval x := by
  simpa only [Polynomial.eval₂_eq_eval_map] using
    (Polynomial.integralNormalization_eval₂_leadingCoeff_mul
      (p := f) (Nat.one_le_iff_ne_zero.mpr hfdeg) φ x)

/-- If the leading coefficient is a unit in the target, the change of
variables `x ↦ a*x` preserves the root predicate in both directions. -/
theorem normalization_root_relation (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (R : Type*) [CommRing R] (φ : ℤ →+* R) (ha : IsUnit (φ f.leadingCoeff)) (x : R) :
    (f.map φ).IsRoot x ↔
      (f.integralNormalization.map φ).IsRoot (φ f.leadingCoeff * x) := by
  rw [Polynomial.IsRoot, Polynomial.IsRoot, normalization_eval_mul f hfdeg R φ x]
  exact (ha.pow _).mul_right_eq_zero.symm

/-- Explicit root-set equivalence modulo any modulus for which the leading
coefficient is invertible. -/
noncomputable def normalizationRootEquiv (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (q : ℕ) (ha : IsUnit (f.leadingCoeff : ZMod q)) :
    {x : ZMod q // (f.map (Int.castRingHom (ZMod q))).IsRoot x} ≃
    {x : ZMod q // (f.integralNormalization.map (Int.castRingHom (ZMod q))).IsRoot x} := by
  let E : ZMod q ≃ ZMod q := MulAction.toPerm ha.unit
  apply E.subtypeEquiv
  intro x
  simpa only [E, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul, IsUnit.unit_spec,
    Int.coe_castRingHom] using
    normalization_root_relation f hfdeg (ZMod q) (Int.castRingHom (ZMod q)) ha x

/-- Equality of root coefficients after the monic normalization for all
moduli coprime to the leading coefficient. -/
theorem rootCoeff_eq_normalization (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (q : ℕ) (hcop : f.leadingCoeff.natAbs.Coprime q) :
    polynomialRootCoeff f q = polynomialRootCoeff f.integralNormalization q := by
  by_cases hq : q = 0
  · simp [hq]
  · have hc := Nat.card_congr (normalizationRootEquiv f hfdeg q
        (intCast_isUnit_of_coprime_natAbs f.leadingCoeff q hcop))
    simpa [polynomialRootCoeff, hq] using congrArg (fun n : ℕ ↦ (n : ℝ)) hc

#print axioms irreducible_scaleRoots
#print axioms normalization_irreducible
#print axioms normalizationRootEquiv
#print axioms rootCoeff_eq_normalization

end Erdos975NonmonicNormalization
