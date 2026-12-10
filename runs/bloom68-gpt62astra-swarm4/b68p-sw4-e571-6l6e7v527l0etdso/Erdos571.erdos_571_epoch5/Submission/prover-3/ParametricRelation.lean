import FormalConjecturesUtil

/-!
# Polynomial dependence for rational parametrizations

A tuple with more outputs than parameters satisfies one nonzero polynomial relation
on every specialization where its common denominator is nonzero.
-/

namespace Erdos571.Lower

open MvPolynomial

/-- A rational map over `B₀` with more outputs than parameters satisfies a
nonzero polynomial relation, uniformly over all field-valued points of its domain. -/
theorem exists_parametric_relation {B₀ : Type} [Field B₀] {I J : Type} [Fintype I] [Fintype J]
    (hcard : Fintype.card J < Fintype.card I)
    (p : I → MvPolynomial J B₀) (d : MvPolynomial J B₀) (hd : d ≠ 0) :
    ∃ R : MvPolynomial I B₀, R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra B₀ K] (z : J → K), aeval z d ≠ 0 →
        aeval (fun i => aeval z (p i) / aeval z d) R = 0 := by
  classical
  let A := MvPolynomial J B₀
  let F := FractionRing A
  have : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  have htr : Algebra.trdeg B₀ F = Cardinal.mk J := by
    rw [← trdeg_add_eq B₀ A, trdeg_eq_zero (R := A) (A := F), add_zero]
    simp [A]
  -- Work in A[1/d] as a subalgebra of F, so relations descend by injectivity.
  let B : Subalgebra A F := Localization.subalgebra F (Submonoid.powers d)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  let D : Submonoid.powers d := ⟨d, Submonoid.mem_powers d⟩
  let q : I → B := fun i => IsLocalization.mk' B (p i) D
  have hdep : ¬ AlgebraicIndependent B₀ q := by
    intro h
    let inc : B →ₐ[B₀] F := B.val.restrictScalars B₀
    have hle := (h.map' (f := inc) Subtype.val_injective).cardinalMk_le_trdeg
    rw [htr, Cardinal.mk_fintype I, Cardinal.mk_fintype J, Nat.cast_le] at hle
    exact hcard.not_ge hle
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨R, hR, hR₀⟩ := hdep
  refine ⟨R, hR₀, ?_⟩
  intro K _ _ z hz
  -- Evaluation at z extends to A[1/d], even if it does not extend to F.
  have hu : IsUnit (aeval z d) := isUnit_iff_ne_zero.mpr hz
  let φ : B →ₐ[B₀] K := IsLocalization.Away.liftAlgHom (f := aeval z) d hu
  have hbase (a : A) : φ (algebraMap A B a) = aeval z a :=
    IsLocalization.Away.lift_eq d (g := (aeval z).toRingHom) hu a
  have hq (i : I) : φ (q i) = aeval z (p i) / aeval z d := by
    rw [eq_div_iff hz, ← hbase d, ← map_mul, ← hbase (p i)]
    exact congrArg φ (IsLocalization.mk'_spec B (p i) D)
  simpa only [comp_aeval_apply, hq, map_zero] using congrArg φ hR

end Erdos571.Lower
