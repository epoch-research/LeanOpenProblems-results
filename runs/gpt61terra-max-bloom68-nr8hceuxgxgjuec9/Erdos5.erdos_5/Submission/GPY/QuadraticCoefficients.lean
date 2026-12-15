import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic

/-!
# Squares in the coefficients of `ζ(s)L(s,χ)`

For a quadratic Dirichlet character the Dirichlet-convolution coefficients
of `ζ(s)L(s,χ)` are nonnegative and are at least `1` at every positive
square.  This elementary fact is a useful ingredient in Siegel-type
arguments; it is not a lower bound for `L(1,χ)` by itself.
-/

open Complex Finset ArithmeticFunction
open scoped ComplexOrder BigOperators
set_option maxHeartbeats 4000000

namespace GPY.QuadraticCoefficients

set_option backward.isDefEq.respectTransparency.types false in
/-- At every even prime-power exponent, the quadratic divisor sum is at
least one. -/
theorem one_le_zetaMul_even_prime_pow {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    1 ≤ χ.zetaMul (p ^ (2 * k)) := by
  simp only [DirichletCharacter.zetaMul, toArithmeticFunction,
    ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq,
    false_and, ↓reduceIte, Nat.cast_pow, map_pow]
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
  · simp only [h]
    have hsum := Finset.single_le_sum (f := fun i : ℕ => (0 : ℂ) ^ i)
      (fun i hi => pow_nonneg (by rfl) i) (Finset.mem_range.mpr (by omega : 0 < 2 * k + 1))
    simpa using hsum
  · simp [h]
    exact_mod_cast (Nat.zero_le (2 * k))
  · simp [h, neg_one_geom_sum]

/-- Every positive square contributes at least one to the coefficients of
`ζ(s)L(s,χ)`. -/
theorem one_le_zetaMul_square {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ ^ 2 = 1) {m : ℕ} (hm : m ≠ 0) :
    1 ≤ χ.zetaMul (m ^ 2) := by
  rw [χ.isMultiplicative_zetaMul.multiplicative_factorization _ (pow_ne_zero _ hm)]
  apply Finset.one_le_prod
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  exact one_le_zetaMul_even_prime_pow χ hχ hpprime _

#print axioms one_le_zetaMul_even_prime_pow
#print axioms one_le_zetaMul_square
end GPY.QuadraticCoefficients
