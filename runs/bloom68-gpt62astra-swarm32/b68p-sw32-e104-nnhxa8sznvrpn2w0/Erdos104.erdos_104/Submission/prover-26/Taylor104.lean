import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.Tactic.FieldSimp

/-!
# Taylor homomorphisms and the constants of the power series fraction field

For a derivation `D` of a characteristic-zero field `k`, `taylorOfDeriv D` sends `x` to
its formal Taylor series, with `n`-th coefficient `D^[n] x / n!`. It intertwines `D` and
formal differentiation in the series variable. The latter derivation extends to the fraction
field of `PowerSeries k`, where its constants are precisely the image of `k`.
-/

namespace Erdos104

noncomputable section

section Taylor

variable {k0 k : Type*} [CommSemiring k0] [Field k] [Algebra k0 k]

section Series

variable (D : Derivation k0 k k)

private def taylorSeries (x : k) : PowerSeries k :=
  PowerSeries.mk fun n ↦ D^[n] x / (n.factorial : k)

private lemma constantCoeff_taylorSeries (x : k) :
    PowerSeries.constantCoeff (taylorSeries D x) = x := by
  simp [taylorSeries]

private lemma taylorSeries_zero : taylorSeries D 0 = 0 := by
  ext n
  simp [taylorSeries, iterate_map_zero]

private lemma taylorSeries_add (x y : k) :
    taylorSeries D (x + y) = taylorSeries D x + taylorSeries D y := by
  ext n
  simp [taylorSeries, iterate_map_add, add_div]

end Series

variable [CharZero k] (D : Derivation k0 k k)

private lemma derivative_taylorSeries (x : k) :
    PowerSeries.derivative k (taylorSeries D x) = taylorSeries D (D x) := by
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [taylorSeries, PowerSeries.coeff_mk, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

private lemma taylorSeries_eq_C_of_deriv_eq_zero {x : k} (h : D x = 0) :
    taylorSeries D x = PowerSeries.C x := by
  apply PowerSeries.derivative.ext
  · rw [derivative_taylorSeries, h, taylorSeries_zero, PowerSeries.derivative_C]
  · rw [constantCoeff_taylorSeries, PowerSeries.constantCoeff_C]

private lemma taylorSeries_mul (x y : k) :
    taylorSeries D (x * y) = taylorSeries D x * taylorSeries D y := by
  apply PowerSeries.ext
  intro n
  -- The product rule reduces equality in degree `n + 1` to equality in degree `n`
  -- for the pairs `(x, D y)` and `(y, D x)`.
  induction n generalizing x y with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_taylorSeries]
  | succ n ih =>
    apply mul_right_cancel₀ (show (n : k) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    rw [← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative,
      derivative_taylorSeries, D.leibniz, (PowerSeries.derivative k).leibniz]
    simp only [smul_eq_mul, taylorSeries_add, map_add, ih, derivative_taylorSeries]

/-- The Hasse–Taylor homomorphism attached to `D`, with coefficients `D^[n] x / n!`. -/
def taylorOfDeriv : k →ₐ[k0] PowerSeries k where
  toFun := taylorSeries D
  map_zero' := taylorSeries_zero D
  map_one' := by simpa using taylorSeries_eq_C_of_deriv_eq_zero D D.map_one_eq_zero
  map_add' := taylorSeries_add D
  map_mul' := taylorSeries_mul D
  commutes' c := by
    rw [PowerSeries.algebraMap_apply]
    exact taylorSeries_eq_C_of_deriv_eq_zero D (D.map_algebraMap c)

theorem coeff_taylorOfDeriv (x : k) (n : ℕ) :
    PowerSeries.coeff n (taylorOfDeriv D x) = D^[n] x / (n.factorial : k) := by
  simp [taylorOfDeriv, taylorSeries]

@[simp] theorem coeff_zero_taylorOfDeriv (x : k) :
    PowerSeries.coeff 0 (taylorOfDeriv D x) = x := by
  simp [coeff_taylorOfDeriv]

@[simp] theorem coeff_one_taylorOfDeriv (x : k) :
    PowerSeries.coeff 1 (taylorOfDeriv D x) = D x := by
  simp [coeff_taylorOfDeriv]

@[simp] theorem constantCoeff_taylorOfDeriv (x : k) :
    PowerSeries.constantCoeff (taylorOfDeriv D x) = x := constantCoeff_taylorSeries D x

@[simp] theorem derivative_taylorOfDeriv (x : k) :
    PowerSeries.derivative k (taylorOfDeriv D x) = taylorOfDeriv D (D x) :=
  derivative_taylorSeries D x

/-- The Taylor image is the original constant series precisely when `D` kills `x`. -/
theorem taylorOfDeriv_eq_C_iff (x : k) : taylorOfDeriv D x = PowerSeries.C x ↔ D x = 0 := by
  refine ⟨fun h ↦ ?_, taylorSeries_eq_C_of_deriv_eq_zero D⟩
  simpa using congrArg (PowerSeries.coeff 1) h

end Taylor

section FractionExtension

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Extend a derivation to the total quotient ring (the fraction field for a domain).
Kähler differentials commute with localization, so their defining linear map extends by scalars. -/
def extendDerivToFractionRing (D : Derivation R A A) :
    Derivation R (FractionRing A) (FractionRing A) :=
  let F := FractionRing A
  letI : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let l := (Algebra.linearMap A F).comp D.liftKaehlerDifferential
  ((l.liftBaseChange F).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A F).symm.toLinearMap).compDer
      (KaehlerDifferential.D R F)

@[simp] theorem extendDerivToFractionRing_algebraMap (D : Derivation R A A) (x : A) :
    extendDerivToFractionRing D (algebraMap A (FractionRing A) x) =
      algebraMap A (FractionRing A) (D x) := by
  simp only [extendDerivToFractionRing, Derivation.coe_comp, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars, Derivation.coeFn_coe, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D,
    Algebra.linearMap_apply]

end FractionExtension

section FractionDerivative

variable (k : Type*) [Field k]

/-- Formal differentiation in the series variable on the fraction field of `PowerSeries k`. -/
def fracDeriv : Derivation k (FractionRing (PowerSeries k)) (FractionRing (PowerSeries k)) :=
  extendDerivToFractionRing (PowerSeries.derivative k)

variable {k}
local notation "F" => FractionRing (PowerSeries k)

@[simp] theorem fracDeriv_algebraMap (f : PowerSeries k) :
    fracDeriv k (algebraMap (PowerSeries k) F f) =
      algebraMap (PowerSeries k) F (PowerSeries.derivative k f) :=
  extendDerivToFractionRing_algebraMap _ _

@[simp] theorem fracDeriv_X : fracDeriv k (algebraMap (PowerSeries k) F PowerSeries.X) = 1 := by
  simp

variable [CharZero k]

private lemma mem_range_of_isInteger_of_fracDeriv_eq_zero {x : F}
    (hx : IsLocalization.IsInteger (PowerSeries k) x) (hD : fracDeriv k x = 0) :
    x ∈ Set.range (algebraMap k F) := by
  obtain ⟨f, rfl⟩ := hx
  rw [fracDeriv_algebraMap, IsFractionRing.to_map_eq_zero_iff] at hD
  have hC : f = PowerSeries.C (PowerSeries.constantCoeff f) :=
    PowerSeries.derivative.ext (hD.trans PowerSeries.derivative_C.symm)
      (PowerSeries.constantCoeff_C _).symm
  exact ⟨PowerSeries.constantCoeff f, (IsScalarTower.algebraMap_apply k (PowerSeries k) F _).trans
    (congrArg (algebraMap (PowerSeries k) F) hC.symm)⟩

/-- The constants of formal differentiation on `Frac(k⟦T⟧)` are exactly `k`.
Indeed `k⟦T⟧` is a valuation ring, so either `x` or `x⁻¹` is a power series. -/
theorem fracDeriv_eq_zero_iff (x : F) : fracDeriv k x = 0 ↔ x ∈ Set.range (algebraMap k F) := by
  constructor
  · intro hD
    rcases ValuationRing.isInteger_or_isInteger (PowerSeries k) x with hx | hx
    · exact mem_range_of_isInteger_of_fracDeriv_eq_zero hx hD
    · have hDi : fracDeriv k x⁻¹ = 0 := by rw [(fracDeriv k).leibniz_inv, hD, smul_zero]
      obtain ⟨c, hc⟩ := mem_range_of_isInteger_of_fracDeriv_eq_zero hx hDi
      exact ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩
  · rintro ⟨c, rfl⟩
    exact (fracDeriv k).map_algebraMap c

theorem fracDeriv_constants : {x : F | fracDeriv k x = 0} = Set.range (algebraMap k F) :=
  Set.ext fracDeriv_eq_zero_iff

@[simp] theorem fracDeriv_taylorOfDeriv {k0 : Type*} [CommSemiring k0] [Algebra k0 k]
    (D : Derivation k0 k k) (x : k) :
    fracDeriv k (algebraMap (PowerSeries k) F (taylorOfDeriv D x)) =
      algebraMap (PowerSeries k) F (taylorOfDeriv D (D x)) := by
  simp

end FractionDerivative

end

end Erdos104
