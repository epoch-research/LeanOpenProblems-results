import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Taylor expansion for a derivation at a rational point

Given a `k`-derivation `E` of `A` and a point `R : A →ₐ[k] k`, `Taylor E R` sends
`x` to the power series with `n`-th coefficient `R (E^[n] x) / n!`. To prove the
product rule for this map, we compare constant terms, then use the Leibniz rules in
`A` and `PowerSeries k` to pass from one coefficient to the next.
-/

namespace Erdos104.FFTaylor

open PowerSeries

variable {k A : Type*} [Field k] [CommSemiring A] [Algebra k A]
variable (E : Derivation k A A) (R : A →ₐ[k] k)

private noncomputable def series (x : A) : PowerSeries k :=
  PowerSeries.mk fun n => R (E^[n] x) / (n.factorial : k)

private theorem coeff_series (x : A) (n : ℕ) :
    coeff n (series E R x) = R (E^[n] x) / (n.factorial : k) :=
  coeff_mk _ _

private theorem constantCoeff_series (x : A) : constantCoeff (series E R x) = R x := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_series]
  simp

private theorem series_zero : series E R 0 = 0 := by
  apply PowerSeries.ext
  intro n
  simp [coeff_series, iterate_map_zero]

private theorem series_add (x y : A) : series E R (x + y) = series E R x + series E R y := by
  apply PowerSeries.ext
  intro n
  simp [coeff_series, iterate_map_add, add_div]

variable [CharZero k]

private theorem derivative_series (x : A) : derivative k (series E R x) = series E R (E x) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_series, coeff_series, Function.iterate_succ_apply,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, div_mul_eq_div_div_swap,
    div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero n)]

private theorem series_algebraMap (c : k) :
    series E R (algebraMap k A c) = algebraMap k (PowerSeries k) c := by
  apply derivative.ext
  · simp [derivative_series, series_zero]
  · simp [constantCoeff_series]

private theorem series_mul (x y : A) : series E R (x * y) = series E R x * series E R y := by
  apply PowerSeries.ext
  intro n
  induction n generalizing x y with
  | zero => simp [constantCoeff_series]
  | succ n ih =>
    apply mul_right_cancel₀ (Nat.cast_add_one_ne_zero (R := k) n)
    rw [← coeff_derivative, ← coeff_derivative]
    simp only [derivative_series, Derivation.leibniz, smul_eq_mul, series_add, map_add, ih]

/-- Taylor expansion along `E`, evaluated at the point `R`. -/
noncomputable def Taylor : A →ₐ[k] PowerSeries k where
  toFun := series E R
  map_zero' := series_zero E R
  map_one' := by simpa using series_algebraMap E R 1
  map_add' := series_add E R
  map_mul' := series_mul E R
  commutes' := series_algebraMap E R

/-- Each Taylor coefficient is the evaluated iterated derivative divided by its factorial. -/
@[simp] theorem coeff_Taylor (x : A) (n : ℕ) :
    coeff n (Taylor E R x) = R (E^[n] x) / (n.factorial : k) :=
  coeff_series E R x n

@[simp] theorem constantCoeff_Taylor (x : A) : constantCoeff (Taylor E R x) = R x :=
  constantCoeff_series E R x

theorem coeff_zero_Taylor (x : A) : coeff 0 (Taylor E R x) = R x := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_Taylor]

/-- Formal differentiation intertwines Taylor expansion and `E`. -/
@[simp] theorem derivative_Taylor (x : A) : derivative k (Taylor E R x) = Taylor E R (E x) :=
  derivative_series E R x

/-- A parameter vanishing at `R` with derivative one expands to the series variable. -/
theorem Taylor_eq_X {π : A} (hR : R π = 0) (hE : E π = 1) : Taylor E R π = X := by
  apply derivative.ext
  · simp [hE]
  · simp [hR]

end Erdos104.FFTaylor

#print axioms Erdos104.FFTaylor.Taylor
#print axioms Erdos104.FFTaylor.coeff_Taylor
#print axioms Erdos104.FFTaylor.coeff_zero_Taylor
#print axioms Erdos104.FFTaylor.constantCoeff_Taylor
#print axioms Erdos104.FFTaylor.derivative_Taylor
#print axioms Erdos104.FFTaylor.Taylor_eq_X
