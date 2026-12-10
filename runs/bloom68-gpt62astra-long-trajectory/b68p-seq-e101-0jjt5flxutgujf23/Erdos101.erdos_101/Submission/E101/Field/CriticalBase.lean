import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Detecting a transcendental value by a derivation

The derivations here are algebraic, with no continuity assumption. In a
characteristic-zero field extension `K/k`, a transcendental `y` can be included
in a transcendence basis. Differentiate in that one variable and extend from
the polynomial subalgebra to `K`: localization followed by a separable
algebraic extension is formally étale. Kähler base change gives the extension
even when neither the basis nor the algebraic extension is finite.
-/

namespace E101.Critical

open MvPolynomial

/-- Kähler base change extends an `R`-derivation with values in `T` across a
formally étale extension `T/S`, without changing its values on `S`. -/
theorem exists_derivation_of_formallyEtale {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra.FormallyEtale S T] (d : Derivation R S T) :
    ∃ D : Derivation R T T, ∀ s, D (algebraMap S T s) = d s := by
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  let f := (d.liftKaehlerDifferential.liftBaseChange T).comp e.symm.toLinearMap
  refine ⟨f.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  change d.liftKaehlerDifferential.liftBaseChange T
    (e.symm (KaehlerDifferential.D R T (algebraMap S T s))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_one_tmul, Derivation.liftKaehlerDifferential_comp_D]

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [CharZero k]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- A single basis direction, extended to the entire ambient field. -/
theorem exists_derivation_of_transcendental {y : K} (hy : Transcendental k y) :
    ∃ D : Derivation k K K, D y = 1 := by
  classical
  have hsingle : AlgebraicIndepOn k id {y} :=
    (algebraicIndependent_singleton_iff (i := (⟨y, rfl⟩ : ({y} : Set K)))).mpr hy
  obtain ⟨s, hys, hs⟩ := exists_isTranscendenceBasis_superset hsingle
  let i : s := ⟨y, hys rfl⟩
  let A := Algebra.adjoin k (Set.range ((↑) : s → K))
  let B := IntermediateField.adjoin k (Set.range ((↑) : s → K))
  have : Algebra.IsAlgebraic B K := hs.isAlgebraic_field
  have : CharZero B := charZero_of_injective_algebraMap (algebraMap k B).injective
  have : Algebra.FormallyEtale A B := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale B K := .of_isSeparable B K
  have : Algebra.FormallyEtale A K := .comp A B K
  let e := hs.1.aevalEquiv
  let d : Derivation k A A := Derivation.liftOfSurjective (f := e) e.surjective
    (d := pderiv i) (by intro p hp; simp [e.injective (hp.trans (map_zero e).symm)])
  obtain ⟨D, hD⟩ := exists_derivation_of_formallyEtale ((Algebra.linearMap A K).compDer d)
  refine ⟨D, ?_⟩
  have he : algebraMap A K (e (X i)) = y := (hs.1.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  rw [← he, hD]
  change algebraMap A K (d (e (X i))) = 1
  simp [d]

/-- The common kernel of the `k`-derivations of `K` is the relative algebraic
closure of `k` in `K`. The reverse implication is the critical-value test. -/
theorem isAlgebraic_iff_forall_derivation_eq_zero (y : K) :
    IsAlgebraic k y ↔ ∀ D : Derivation k K K, D y = 0 := by
  constructor
  · intro hy D
    have h := D.map_aeval (minpoly k y) y
    rw [minpoly.aeval, map_zero, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval k y))
  · intro h
    by_contra hy
    obtain ⟨D, hD⟩ := exists_derivation_of_transcendental hy
    exact zero_ne_one ((h D).symm.trans hD)

end E101.Critical
