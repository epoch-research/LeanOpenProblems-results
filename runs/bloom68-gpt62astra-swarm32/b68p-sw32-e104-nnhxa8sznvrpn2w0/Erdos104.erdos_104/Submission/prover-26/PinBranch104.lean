import Submission.PinField104

/-! # A uniform simple-root obstruction for arbitrary square tests

The finite exceptional set depends only on the field extension and on the parameter `z`,
not on the numerator or denominator. This is the separate fiber input for the `D = 4`
calculation after a Möbius graph has been found.
-/
namespace Erdos104.PinField
open Polynomial Filter IntermediateField
open Erdos104.PinFiber
variable {K E : Type*} [Field K] [Field E]

/-- A nonunit radical element occurs to order one in a product with a coprime factor,
so that product cannot become a square in the fraction field of the integral closure. -/
lemma nonsquare_integral_coprime {A : Type*} [CommRing A] [Algebra A E] {p m : A}
    (hcop : IsCoprime p m) (hp0 : algebraMap A (integralClosure A E) p ≠ 0)
    (hpu : ¬IsUnit (algebraMap A (integralClosure A E) p))
    (hred : IsRadical (algebraMap A (integralClosure A E) p)) :
    ¬ IsSquare (algebraMap A E (p*m)) := by
  let B := integralClosure A E
  let f := algebraMap A B
  rintro ⟨r, hr⟩
  have hi : IsIntegral A r := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [sq, ← hr]; exact isIntegral_algebraMap)
  let R : B := ⟨r, hi⟩
  have he : f p * f m = R^2 := Subtype.ext (by
    change algebraMap A E p * algebraMap A E m = r^2
    simpa only [map_mul, sq] using hr)
  have hpr : f p ∣ R := hred 2 R <| he ▸ dvd_mul_right ..
  obtain ⟨s, hs⟩ := hpr
  have he' : f p * f m = f p * (f p * s^2) := by rw [he, hs]; ring
  exact hpu ((hcop.map f).isUnit_of_dvd ⟨_, mul_left_cancel₀ hp0 he'⟩)

/-- Simple zeros obstruct squares outside a fixed finite set, in a one-variable
fraction-field presentation. -/
theorem eventually_no_simple_square_of_finite (L E : Type*) [Field L] [Field E]
    [Algebra K[X] L] [IsFractionRing K[X] L] [Algebra L E] [Algebra K[X] E]
    [IsScalarTower K[X] L E] [FiniteDimensional L E] [CharZero K] :
    ∀ᶠ a : K in cofinite, ∀ g : K[X], g.eval a = 0 → g.derivative.eval a ≠ 0 →
      ¬ IsSquare (algebraMap K[X] E g) := by
  let A := K[X]
  let B := integralClosure A E
  let f := algebraMap A B
  have : CharZero L := charZero_of_injective_algebraMap (IsFractionRing.injective A L)
  have : Module.IsTorsionFree A E := .trans_faithfulSMul A L E
  have : Module.IsTorsionFree A B := IsIntegralClosure.isTorsionFree A E
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain A L E B
  have : Module.Finite A B := IsIntegralClosure.finite A L E B
  filter_upwards [eventually_isRadical_X_sub_C (K := K) B] with a ha
  intro g h0 h1
  obtain ⟨m, rfl⟩ := dvd_iff_isRoot.mpr h0
  have hm : m.eval a ≠ 0 := by simpa [derivative_mul] using h1
  have hp := irreducible_X_sub_C a
  exact nonsquare_integral_coprime (hp.coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hm))
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hp.ne_zero)
    (mt (isUnit_of_map_unit f _) hp.not_isUnit) ha

/-- Uniform branch obstruction in a finitely generated field of *any* transcendence
degree. For every nonexceptional `a`, no polynomial with a simple root there represents
a square in `E`. -/
theorem eventually_no_simple_square [Algebra K E] [Algebra.EssFiniteType K E] [CharZero K]
    (z : E) (hz : Transcendental K z) : ∀ᶠ a : K in cofinite,
    ∀ g : K[X], g.eval a = 0 → g.derivative.eval a ≠ 0 → ¬ IsSquare (aeval z g) := by
  obtain ⟨K', hK', hfin⟩ := exists_parameter_field z hz
  let f := algebraMap K K'
  apply with_parameter z hK'
  intro _ _ _ _ hF
  filter_upwards [f.injective.tendsto_cofinite.eventually
    (eventually_no_simple_square_of_finite K'⟮z⟯ E)] with a ha
  intro g h0 h1
  have h := ha (g.map f) (by simp [eval_map_apply, h0])
    (by simpa only [derivative_map, eval_map_apply, ne_eq, map_eq_zero] using h1)
  simpa only [hF, f, aeval_map_algebraMap] using h

/-- Rational variant: denominators nonzero at the tested point are allowed. -/
theorem eventually_no_simple_square_div [Algebra K E] [Algebra.EssFiniteType K E] [CharZero K]
    (z : E) (hz : Transcendental K z) : ∀ᶠ a : K in cofinite,
    ∀ p q : K[X], p.eval a = 0 → p.derivative.eval a ≠ 0 → q.eval a ≠ 0 →
      ¬ IsSquare (aeval z p / aeval z q) := by
  filter_upwards [eventually_no_simple_square z hz] with a ha
  intro p q hp hd hq hsq
  have hq' : q ≠ 0 := by rintro rfl; simp at hq
  have hqz : aeval z q ≠ 0 := (map_ne_zero_iff _ (transcendental_iff_injective.mp hz)).mpr hq'
  apply ha (p*q) (by simp [hp]) (by simp [derivative_mul, hp, hd, hq])
  rw [show aeval z (p*q) = (aeval z p / aeval z q) * (aeval z q)^2 by rw [map_mul]; field_simp]
  exact hsq.mul (IsSquare.sq (aeval z q))

end Erdos104.PinField
