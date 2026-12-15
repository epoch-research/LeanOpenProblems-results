import Submission.GPY.QuadraticCoefficients

/-!
# Coefficients of a four-factor quadratic L-series

For two quadratic characters `χ` and `ψ` of the same modulus, the
coefficients of `ζ(s)L(s,χ)L(s,ψ)L(s,χψ)` are nonnegative and are at
least `1` on positive squares.  This is the basic coefficient positivity in
the classical two-character Siegel argument.  No zero-repulsion or Siegel
lower bound is claimed here.
-/

open Complex Finset ArithmeticFunction
open scoped ComplexOrder BigOperators
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency.types false

namespace GPY.FourCharacterCoefficients
open GPY.QuadraticCoefficients

/-- A Dirichlet character regarded as a zero-preserving arithmetic function. -/
noncomputable def charArith {q : ℕ} (χ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n : ℕ => χ (n : ZMod q))

@[simp] theorem charArith_apply {q : ℕ} (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : n ≠ 0) : charArith χ n = χ (n : ZMod q) :=
  (DirichletCharacter.apply_eq_toArithmeticFunction_apply χ hn).symm

@[simp] theorem charArith_mul {q : ℕ} (χ ψ : DirichletCharacter ℂ q) :
    charArith (χ * ψ) = (charArith χ).pmul (charArith ψ) := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · simp [charArith_apply _ hn, MulChar.coeToFun_mul]

/-- The coefficients of the four-factor product. -/
noncomputable def fourCoeff {q : ℕ} (χ ψ : DirichletCharacter ℂ q) : ArithmeticFunction ℂ :=
  χ.zetaMul * (charArith ψ * charArith (χ * ψ))

/-- Convolving a character with a product of two characters is the same as
pointwise twisting the quadratic divisor sum. -/
theorem character_twist_zetaMul {q : ℕ} (χ ψ : DirichletCharacter ℂ q) :
    charArith ψ * charArith (χ * ψ) = (χ.zetaMul).pmul (charArith ψ) := by
  ext n
  by_cases hn : n = 0
  · subst n; simp
  · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
        (fun a b => charArith ψ a * charArith (χ * ψ) b),
      ArithmeticFunction.pmul_apply, DirichletCharacter.zetaMul,
      ArithmeticFunction.coe_zeta_mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)).ne'
    have hdiv : n / d ≠ 0 := by
      intro hz
      have hh := Nat.div_mul_cancel hdvd
      rw [hz, zero_mul] at hh
      exact hn hh.symm
    change charArith ψ (n / d) * charArith (χ * ψ) d =
      charArith χ d * charArith ψ n
    rw [charArith_apply _ hdiv, charArith_apply _ hd0,
      charArith_apply _ hd0, charArith_apply _ hn]
    simp only [MulChar.coeToFun_mul, Pi.mul_apply]
    have hψ : ψ ((n / d : ℕ) : ZMod q) * ψ (d : ZMod q) = ψ (n : ZMod q) := by
      rw [← map_mul, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    rw [← hψ]
    ring

/-- Interchanging the two real characters does not change the coefficients. -/
theorem fourCoeff_comm {q : ℕ} (χ ψ : DirichletCharacter ℂ q) :
    fourCoeff χ ψ = fourCoeff ψ χ := by
  unfold fourCoeff DirichletCharacter.zetaMul
  change ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charArith χ) *
      (charArith ψ * charArith (χ * ψ)) =
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charArith ψ) *
      (charArith χ * charArith (ψ * χ))
  rw [mul_comm ψ χ]
  ring

/-- A prime-power convolution is a finite additive convolution of local
coefficients. -/
theorem mul_prime_pow (f g : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := by have := Finset.mem_range.mp hi; omega
  rw [Nat.pow_div hi' hp.pos]

/-- At a prime on which `χ` is `-1`, its quadratic divisor sum is the
indicator of an even exponent. -/
theorem zetaMul_prime_pow_of_neg_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) (hneg : χ (p : ZMod q) = -1) (k : ℕ) :
    χ.zetaMul (p ^ k) = if Even k then 1 else 0 := by
  simp only [DirichletCharacter.zetaMul, toArithmeticFunction,
    ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_mk,
    Nat.sum_divisors_prime_pow hp, pow_eq_zero_iff', hp.ne_zero, ne_eq,
    false_and, ↓reduceIte, Nat.cast_pow, map_pow, hneg, neg_one_geom_sum,
    Nat.even_add_one]
  split_ifs <;> simp_all

/-- A quadratic character raised to an even power takes a nonnegative value. -/
theorem char_power_even_nonneg {q : ℕ} (ψ : DirichletCharacter ℂ q)
    (hψ : ψ ^ 2 = 1) (a k : ℕ) (hk : Even k) :
    0 ≤ ψ (a : ZMod q) ^ k := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ a with h | h | h
  · simp [h]
  · simp [h]
  · simp [h, hk.neg_one_pow]

/-- A negative value of `χ` forces its divisor-sum factor to annihilate the
odd powers, so every coefficient in the twist by `ψ` is nonnegative. -/
theorem twisted_zetaMul_prime_pow_nonneg_of_neg_one {q : ℕ}
    (χ ψ : DirichletCharacter ℂ q) (hψ : ψ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hneg : χ (p : ZMod q) = -1) (k : ℕ) :
    0 ≤ ((χ.zetaMul).pmul (charArith ψ)) (p ^ k) := by
  rw [ArithmeticFunction.pmul_apply, charArith_apply _ (pow_ne_zero _ hp.ne_zero),
    Nat.cast_pow, map_pow ψ, zetaMul_prime_pow_of_neg_one χ hp hneg k]
  split_ifs with hk
  · simpa using char_power_even_nonneg ψ hψ p k hk
  · simp

/-- The four-factor coefficients are multiplicative. -/
theorem isMultiplicative_fourCoeff {q : ℕ} (χ ψ : DirichletCharacter ℂ q) :
    (fourCoeff χ ψ).IsMultiplicative := by
  unfold fourCoeff
  exact χ.isMultiplicative_zetaMul.mul
    ((DirichletCharacter.isMultiplicative_toArithmeticFunction ψ).mul
      (DirichletCharacter.isMultiplicative_toArithmeticFunction (χ * ψ)))

/-- A twist by a character taking a nonnegative value at the prime has
nonnegative local coefficients. -/
theorem twisted_zetaMul_prime_pow_nonneg_of_nonneg {q : ℕ}
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hψp : 0 ≤ ψ (p : ZMod q)) (k : ℕ) :
    0 ≤ ((χ.zetaMul).pmul (charArith ψ)) (p ^ k) := by
  rw [ArithmeticFunction.pmul_apply, charArith_apply _ (pow_ne_zero _ hp.ne_zero),
    Nat.cast_pow, map_pow ψ]
  exact mul_nonneg (DirichletCharacter.zetaMul_prime_pow_nonneg hχ hp k) (pow_nonneg hψp k)

/-- If the twist has nonnegative local coefficients, the four-factor
coefficient is nonnegative, and at least one at even exponents. -/
theorem local_properties_of_twist_nonneg {q : ℕ}
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime)
    (htwist : ∀ k : ℕ, 0 ≤ ((χ.zetaMul).pmul (charArith ψ)) (p ^ k)) (k : ℕ) :
    0 ≤ fourCoeff χ ψ (p ^ k) ∧ (Even k → 1 ≤ fourCoeff χ ψ (p ^ k)) := by
  have hpoint (i : ℕ) :
      0 ≤ χ.zetaMul (p ^ i) * ((χ.zetaMul).pmul (charArith ψ)) (p ^ (k - i)) :=
    mul_nonneg (DirichletCharacter.zetaMul_prime_pow_nonneg hχ hp i) (htwist (k - i))
  have heq : fourCoeff χ ψ (p ^ k) = ∑ i ∈ Finset.range (k + 1),
      χ.zetaMul (p ^ i) * ((χ.zetaMul).pmul (charArith ψ)) (p ^ (k - i)) := by
    rw [fourCoeff, character_twist_zetaMul, mul_prime_pow _ _ hp]
  constructor
  · rw [heq]
    exact Finset.sum_nonneg (fun i hi => hpoint i)
  · intro hk
    have hsingle := Finset.single_le_sum (f := fun i : ℕ =>
      χ.zetaMul (p ^ i) * ((χ.zetaMul).pmul (charArith ψ)) (p ^ (k - i)))
      (fun i hi => hpoint i) (Finset.mem_range.mpr (show k < k + 1 by omega))
    have hsingle' : χ.zetaMul (p ^ k) ≤ fourCoeff χ ψ (p ^ k) := by
      simpa [heq, ArithmeticFunction.pmul_apply, χ.isMultiplicative_zetaMul.map_one,
        charArith_apply] using hsingle
    obtain ⟨j, hj⟩ := hk
    have hprime := one_le_zetaMul_even_prime_pow χ hχ hp j
    have heven : k = 2 * j := by omega
    rw [heven]
    exact hprime.trans (by simpa [heven] using hsingle')

/-- Each local coefficient is nonnegative, with an even-exponent lower
bound.  The two cases correspond to either annihilating odd powers with
`χ(p) = -1`, or interchanging the characters and twisting by a nonnegative
prime value. -/
theorem fourCoeff_prime_pow_properties {q : ℕ}
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ fourCoeff χ ψ (p ^ k) ∧ (Even k → 1 ≤ fourCoeff χ ψ (p ^ k)) := by
  by_cases hneg : χ (p : ZMod q) = -1
  · exact local_properties_of_twist_nonneg χ ψ hχ hp
      (twisted_zetaMul_prime_pow_nonneg_of_neg_one χ ψ hψ hp hneg) k
  · have hχp : 0 ≤ χ (p : ZMod q) := by
      rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h | h | h
      · simp [h]
      · simp [h]
      · exact (hneg h).elim
    rw [fourCoeff_comm χ ψ]
    exact local_properties_of_twist_nonneg ψ χ hψ hp
      (twisted_zetaMul_prime_pow_nonneg_of_nonneg ψ χ hψ hp hχp) k

/-- The coefficients of `ζ L(χ) L(ψ) L(χψ)` are nonnegative. -/
theorem fourCoeff_nonneg {q : ℕ}
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1) (n : ℕ) :
    0 ≤ fourCoeff χ ψ n := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [(isMultiplicative_fourCoeff χ ψ).multiplicative_factorization _ hn]
    apply Finset.prod_nonneg
    intro p hp
    exact (fourCoeff_prime_pow_properties χ ψ hχ hψ (Nat.prime_of_mem_primeFactors hp) _).1

/-- Every positive square has coefficient at least one. -/
theorem one_le_fourCoeff_square {q : ℕ}
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ ^ 2 = 1) (hψ : ψ ^ 2 = 1)
    {m : ℕ} (hm : m ≠ 0) : 1 ≤ fourCoeff χ ψ (m ^ 2) := by
  rw [(isMultiplicative_fourCoeff χ ψ).multiplicative_factorization _ (pow_ne_zero _ hm)]
  apply Finset.one_le_prod
  intro p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  apply (fourCoeff_prime_pow_properties χ ψ hχ hψ hpprime _).2
  exact even_two_mul _

#print axioms character_twist_zetaMul
#print axioms fourCoeff_comm
#print axioms fourCoeff_prime_pow_properties
#print axioms fourCoeff_nonneg
#print axioms one_le_fourCoeff_square
end GPY.FourCharacterCoefficients
