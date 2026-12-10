import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # Irreducibility under purely transcendental coefficient extension

An irreducible bivariate polynomial over `k` stays irreducible over `RatFunc k`.
The proof adjoins a polynomial variable, moves it into the coefficient ring,
then localizes at its nonzero polynomials. It also works over finite fields.
-/

namespace Erdos104.Section

open Polynomial

/-- Moving the new variable in `R[x][y][u]` to the inside gives `R[u][x][y]`. -/
private theorem prime_adjoin_parameter {R : Type*} [CommRing R]
    {F : R[X][X]} (hF : Prime F) : Prime (F.map (mapRingHom (C : R →+* R[X]))) := by
  have h₁ : Prime (F.map (C : R[X] →+* R[X][X])) := by
    rw [← Bivariate.swap_C, MulEquiv.prime_iff, Polynomial.prime_C_iff]
    exact hF
  let e := (Bivariate.swap (R := R)).toRingEquiv
  have he : e.toRingHom.comp C = mapRingHom (C : R →+* R[X]) :=
    RingHom.ext fun p => Bivariate.swap_C p
  rw [← he, ← map_map]
  change Prime ((mapEquiv e) (F.map (C : R[X] →+* R[X][X])))
  rwa [MulEquiv.prime_iff]

/-- A field extension cannot turn a bivariate nonunit into a unit. -/
private theorem not_isUnit_bivariate_map {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) {F : k[X][X]} (hF : ¬ IsUnit F) : ¬ IsUnit (F.map (mapRingHom φ)) := by
  intro h
  have hinj : Function.Injective (mapRingHom φ) := map_injective φ φ.injective
  have hd := natDegree_eq_zero_of_isUnit h
  rw [natDegree_map_eq_of_injective hinj] at hd
  obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hd
  apply hF
  simpa only [map_C, coe_mapRingHom, isUnit_C, Polynomial.isUnit_map] using h

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- An irreducible polynomial in `k[x][y]` remains irreducible in `k(u)[x][y]`. -/
theorem pure_irreducible {k : Type*} [Field k] {F : k[X][X]} (hF : Irreducible F) :
    Irreducible (F.map (mapRingHom (algebraMap k (RatFunc k)))) := by
  let K := RatFunc k
  let S := nonZeroDivisors k[X]
  let S₁ : Submonoid k[X][X] := S.map C
  let S₂ : Submonoid k[X][X][X] := S₁.map C
  let loc := IsLocalization.toLocalizationMap (R := k[X][X][X]) S₂ K[X][X]
  let P := F.map (mapRingHom (C : k →+* k[X]))
  have hP : Prime P := prime_adjoin_parameter hF.prime
  have hloc : loc P = F.map (mapRingHom (algebraMap k K)) := by
    change (F.map (mapRingHom C)).map (mapRingHom (algebraMap k[X] K)) = _
    rw [map_map, mapRingHom_comp]
    rfl
  rw [← hloc]
  refine (loc.map_prime hP ?_ ?_).irreducible
  · rw [hloc]
    exact (Polynomial.map_ne_zero_iff (map_injective _ (algebraMap k K).injective)).2 hF.ne_zero
  · rw [hloc]
    exact not_isUnit_bivariate_map _ hF.not_isUnit

end Erdos104.Section
