import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Pairs of power series with a common transcendental constant term

Factoring a bivariate polynomial along the diagonal shows that distinct lifts of the
same transcendental element to a domain are algebraically independent. For power series,
different linear coefficients also give a simple zero of the difference. Multiplication
by a series with nonzero constant term preserves this simple zero, obstructing a square
in the fraction field.
-/

namespace Erdos104.PairTaylor

open Polynomial
open scoped Polynomial.Bivariate

section Specialization

/-- Distinct elements of a domain which specialize to the same transcendental element
are algebraically independent. Neither a field assumption nor characteristic zero is needed. -/
theorem algebraicIndependent_of_common_transcendental_image
    {R A B : Type*} [CommRing R] [CommRing A] [IsDomain A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {x y : A} {t : B}
    (hx : f x = t) (hy : f y = t) (ht : Transcendental R t) (hne : x ≠ y) :
    AlgebraicIndependent R ![x, y] := by
  let e := aevalAeval (R := R) x y
  -- Specializing after `e` evaluates the univariate diagonal restriction at `t`.
  have diag : f.comp e = (aeval t).comp
      ((aeval (R := R[X]) (X : R[X])).restrictScalars R) := by
    ext <;> simp [e, hx, hy]
  have hinj : Function.Injective e := by
    apply (injective_iff_map_eq_zero e).2
    intro P hP
    by_contra hneP
    -- Remove the full power of `Y - X`; the remaining `Q(X, X)` is nonzero.
    obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hneP (X : R[X])
    have hres : e Q ≠ 0 := by
      intro h0
      apply hQ ∘ dvd_iff_isRoot.mpr
      apply (transcendental_iff.mp ht) (Q.eval X)
      exact (DFunLike.congr_fun diag Q).symm.trans (by simp [h0])
    have hfactor : e (Y - C X) ≠ 0 := by simpa [e] using sub_ne_zero.mpr hne.symm
    rw [hPQ, map_mul, map_pow] at hP
    exact (mul_ne_zero (pow_ne_zero _ hfactor) hres) hP
  have heval : MvPolynomial.aeval ![x, y] =
      e.comp (Bivariate.equivMvPolynomial R).symm.toAlgHom := by
    ext i
    fin_cases i <;> simp [e]
  rw [AlgebraicIndependent, heval]
  exact hinj.comp (Bivariate.equivMvPolynomial R).symm.injective

end Specialization

variable {k : Type*} [Field k] {x y : PowerSeries k}

local notation "F" => FractionRing (PowerSeries k)
local notation "ι" => algebraMap (PowerSeries k) F

section Series

variable {k₀ : Type*} [Field k₀] [Algebra k₀ k] {t : k}

/-- A common transcendental constant term and distinct linear coefficients give an
algebraically independent pair already in the power series ring. -/
theorem algebraicIndependent_series_of_coeff_one_ne
    (hx : x.constantCoeff = t) (hy : y.constantCoeff = t) (ht : Transcendental k₀ t)
    (h₁ : x.coeff 1 ≠ y.coeff 1) : AlgebraicIndependent k₀ ![x, y] := by
  let c : PowerSeries k →ₐ[k₀] k :=
    { PowerSeries.constantCoeff with commutes' := fun a ↦ by simp [PowerSeries.algebraMap_apply] }
  exact algebraicIndependent_of_common_transcendental_image c hx hy ht
    (fun h ↦ h₁ (congrArg (PowerSeries.coeff 1) h))

/-- The corresponding pair of images in `Frac(k⟦T⟧)` is algebraically independent. -/
theorem algebraicIndependent_frac_of_coeff_one_ne
    (hx : x.constantCoeff = t) (hy : y.constantCoeff = t) (ht : Transcendental k₀ t)
    (h₁ : x.coeff 1 ≠ y.coeff 1) : AlgebraicIndependent k₀ ![ι x, ι y] := by
  let j := IsScalarTower.toAlgHom k₀ (PowerSeries k) F
  have hj : j ∘ ![x, y] = ![ι x, ι y] := by funext i; fin_cases i <;> rfl
  rw [← hj]
  exact (algebraicIndependent_series_of_coeff_one_ne hx hy ht h₁).map'
    (f := j) (IsFractionRing.injective _ F)

end Series

section SimpleZero

variable {w₁ w₂ : PowerSeries k}

/-- Matching constant terms and different linear terms give a simple zero of `x - y`. -/
theorem order_sub_of_coeff_one_ne (h₀ : x.constantCoeff = y.constantCoeff)
    (h₁ : x.coeff 1 ≠ y.coeff 1) : (x - y).order = 1 := by
  apply le_antisymm
  · exact PowerSeries.order_le 1 (by simpa using sub_ne_zero.mpr h₁)
  · exact PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (by simp [h₀])

/-- The second difference is a unit, so it does not change the order of the first. -/
theorem order_sub_mul_sub (h₀ : x.constantCoeff = y.constantCoeff) (h₁ : x.coeff 1 ≠ y.coeff 1)
    (hw : w₁.constantCoeff ≠ w₂.constantCoeff) : ((x - y) * (w₁ - w₂)).order = 1 := by
  have hw₀ : (w₁ - w₂).order = 0 :=
    PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.not_right.mpr
      (by simpa using sub_ne_zero.mpr hw)
  rw [PowerSeries.order_mul, order_sub_of_coeff_one_ne h₀ h₁, hw₀, add_zero]

/-- A simple zero cannot become a square in the fraction field: a putative square root
is integral over `k⟦T⟧`, hence is itself a power series, and its square has even order. -/
theorem not_isSquare_frac_of_order_eq_one {a : PowerSeries k} (ha : a.order = 1) :
    ¬ IsSquare (ι a) := by
  intro hs
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq _).mp hs
  have hint : IsIntegral (PowerSeries k) (r ^ 2) := hr ▸ isIntegral_algebraMap
  obtain ⟨s, rfl⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hint
  have has : a = s * s := IsFractionRing.injective _ F (by simpa only [map_mul, pow_two] using hr)
  rw [has, PowerSeries.order_mul] at ha
  cases hν : s.order with
  | top => simp [hν] at ha
  | coe n =>
    rw [hν] at ha
    have : n + n = 1 := by exact_mod_cast ha
    omega

/-- If `b` has order one, then `b - 4` has nonzero constant term in characteristic zero,
so `b * (b - 4)` still has a simple zero. The conclusion is written in the fraction field. -/
theorem not_isSquare_frac_mul_sub_four [CharZero k] {b : PowerSeries k} (hb : b.order = 1) :
    ¬ IsSquare (ι b * (ι b - 4)) := by
  have hb₀ := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mp hb.ge
  have h₄ : (b - 4).order = 0 :=
    PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.not_right.mpr (by norm_num [hb₀, map_ofNat])
  have hprod : (b * (b - 4)).order = 1 := by rw [PowerSeries.order_mul, hb, h₄, add_zero]
  simpa only [map_mul, map_sub, map_ofNat] using not_isSquare_frac_of_order_eq_one hprod

/-- The order and nonsquare obstruction for the weighted difference, with no transcendence
assumption needed for either conclusion. -/
theorem order_one_and_not_isSquare_sub_mul_sub [CharZero k]
    (h₀ : x.constantCoeff = y.constantCoeff) (h₁ : x.coeff 1 ≠ y.coeff 1)
    (hw : w₁.constantCoeff ≠ w₂.constantCoeff) :
    let b := (x - y) * (w₁ - w₂)
    b.order = 1 ∧ ¬ IsSquare (ι (b * (b - 4))) := by
  have hb := order_sub_mul_sub h₀ h₁ hw
  exact ⟨hb, by simpa only [map_mul, map_sub, map_ofNat] using not_isSquare_frac_mul_sub_four hb⟩

end SimpleZero

end Erdos104.PairTaylor
