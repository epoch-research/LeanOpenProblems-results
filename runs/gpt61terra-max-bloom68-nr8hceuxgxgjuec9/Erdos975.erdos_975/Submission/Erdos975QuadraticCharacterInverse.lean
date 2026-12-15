import Submission.Erdos975QuadraticArithmetic

/-!
# An explicit inverse for a quadratic-character root factor

For a completely multiplicative real character with values `0, 1, -1` at
primes, the Dirichlet convolution `μ² * χ` has an explicit inverse
`λ * (μ·χ)`.  Its local prime-power coefficients are uniformly bounded, and
its local series at `s=1` is positive.  The arguments are purely algebraic
apart from the elementary geometric-series evaluation.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
namespace Erdos975QuadraticCharacterInverse

open Erdos975SourceAudit Erdos975QuadraticArithmetic

/-- The exact character properties used by the elementary argument. -/
structure RealQuadraticCoeff where
  coeff : ArithmeticFunction ℝ
  one : coeff 1 = 1
  mul : ∀ m n : ℕ, coeff (m * n) = coeff m * coeff n
  prime_cases : ∀ p : ℕ, p.Prime → coeff p = 1 ∨ coeff p = -1 ∨ coeff p = 0

namespace RealQuadraticCoeff
variable (χ : RealQuadraticCoeff)

lemma multiplicative : χ.coeff.IsMultiplicative := by
  refine ⟨χ.one, ?_⟩
  intro m n _
  exact χ.mul m n

lemma pow (n k : ℕ) : χ.coeff (n ^ k) = χ.coeff n ^ k := by
  induction k with
  | zero => simp [χ.one]
  | succ k ih => rw [pow_succ, χ.mul, ih, pow_succ]

/-- Liouville coefficients `(-1)^Ω(n)` as a real arithmetic function. -/
noncomputable def lambda : ArithmeticFunction ℝ := ArithmeticFunction.liouville

lemma lambda_multiplicative : lambda.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_liouville.intCast

lemma lambda_one : lambda 1 = 1 := lambda_multiplicative.map_one

lemma lambda_prime_pow (p k : ℕ) (hp : p.Prime) : lambda (p ^ k) = (-1 : ℝ) ^ k := by
  change ((ArithmeticFunction.liouville (p ^ k) : ℤ) : ℝ) = _
  rw [ArithmeticFunction.liouville_apply (pow_ne_zero _ hp.ne_zero),
    ArithmeticFunction.cardFactors_apply_prime_pow hp]
  simp

/-- Pointwise Möbius twist of the completely multiplicative character. -/
noncomputable def moebiusTwist : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ).pmul χ.coeff

lemma moebiusTwist_multiplicative : χ.moebiusTwist.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.pmul χ.multiplicative

lemma moebiusTwist_one : χ.moebiusTwist 1 = 1 := χ.moebiusTwist_multiplicative.map_one

lemma moebiusTwist_prime (p : ℕ) (hp : p.Prime) :
    χ.moebiusTwist p = -χ.coeff p := by
  simp [moebiusTwist, ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_apply_prime hp]

lemma moebiusTwist_prime_pow_ge_two (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    χ.moebiusTwist (p ^ k) = 0 := by
  have hmu : ArithmeticFunction.moebius (p ^ k) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k ≠ 0)]
    simp [show k ≠ 1 by omega]
  simp [moebiusTwist, ArithmeticFunction.pmul_apply, hmu]

/-- Only the first two local coefficients of the twisted Möbius function
contribute. -/
lemma twist_convolution_prime_pow_succ (g : ArithmeticFunction ℝ) (p k : ℕ) (hp : p.Prime) :
    (χ.moebiusTwist * g) (p ^ (k + 1)) = g (p ^ (k + 1)) - χ.coeff p * g (p ^ k) := by
  rw [convolution_prime_pow _ _ _ _ hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ i ∈ Finset.range k,
      χ.moebiusTwist (p ^ (i + 1 + 1)) * g (p ^ (k + 1 - (i + 1 + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [χ.moebiusTwist_prime_pow_ge_two p (i + 1 + 1) hp (by omega), zero_mul]
  rw [hzero]
  simp [χ.moebiusTwist_one, χ.moebiusTwist_prime p hp, sub_eq_add_neg, add_comm]

/-- `μ² * λ = 1` as arithmetic functions. -/
theorem squarefree_mul_lambda : squarefreeCoeff * lambda = 1 := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (squarefreeCoeff_multiplicative.mul lambda_multiplicative) _
    ArithmeticFunction.isMultiplicative_one).2
  intro p k hp
  cases k with
  | zero => simp [squarefreeCoeff_one, lambda_one]
  | succ k =>
    rw [squarefree_convolution_prime_pow_succ lambda p k hp,
      lambda_prime_pow p (k + 1) hp, lambda_prime_pow p k hp, pow_succ]
    have hne : p ^ (k + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    rw [ArithmeticFunction.one_apply_ne hne]
    ring

/-- `χ * (μ·χ) = 1`, using complete rather than merely coprime
multiplicativity. -/
theorem character_mul_moebiusTwist : χ.coeff * χ.moebiusTwist = 1 := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (χ.multiplicative.mul χ.moebiusTwist_multiplicative) _
    ArithmeticFunction.isMultiplicative_one).2
  intro p k hp
  cases k with
  | zero => simp [χ.one, χ.moebiusTwist_one]
  | succ k =>
    rw [mul_comm, χ.twist_convolution_prime_pow_succ χ.coeff p k hp, χ.pow, χ.pow, pow_succ]
    have hne : p ^ (k + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    rw [ArithmeticFunction.one_apply_ne hne]
    ring

/-- The algebraic inverse of the root coefficient `μ² * χ`. -/
noncomputable def inverse : ArithmeticFunction ℝ := lambda * χ.moebiusTwist

lemma inverse_multiplicative : χ.inverse.IsMultiplicative :=
  lambda_multiplicative.mul χ.moebiusTwist_multiplicative

lemma inverse_one : χ.inverse 1 = 1 := χ.inverse_multiplicative.map_one

/-- Exact global convolution inverse identity. -/
theorem factor_mul_inverse : (squarefreeCoeff * χ.coeff) * χ.inverse = 1 := by
  calc
    (squarefreeCoeff * χ.coeff) * χ.inverse =
        (squarefreeCoeff * lambda) * (χ.coeff * χ.moebiusTwist) := by
      dsimp [inverse]
      ring
    _ = 1 := by rw [squarefree_mul_lambda, χ.character_mul_moebiusTwist, one_mul]

/-- Local inverse coefficients at positive powers of `p`. -/
lemma inverse_prime_pow_succ (p k : ℕ) (hp : p.Prime) :
    χ.inverse (p ^ (k + 1)) = (1 + χ.coeff p) * (-1 : ℝ) ^ (k + 1) := by
  rw [inverse, mul_comm, χ.twist_convolution_prime_pow_succ lambda p k hp,
    lambda_prime_pow p (k + 1) hp, lambda_prime_pow p k hp, pow_succ]
  ring

lemma inverse_prime_pow_bound (p k : ℕ) (hp : p.Prime) :
    ‖χ.inverse (p ^ k)‖ ≤ 2 := by
  cases k with
  | zero => simp [χ.inverse_one]
  | succ k =>
    rw [χ.inverse_prime_pow_succ p k hp]
    rcases χ.prime_cases p hp with h | h | h <;> norm_num [h, norm_mul, norm_pow]

/-- The root-factor coefficients have the same uniform prime-power bound. -/
lemma squarefree_mul_character_prime_pow_bound (p k : ℕ) (hp : p.Prime) :
    ‖(squarefreeCoeff * χ.coeff) (p ^ k)‖ ≤ 2 := by
  cases k with
  | zero => simp [squarefreeCoeff_one, χ.one]
  | succ k =>
    rw [squarefree_convolution_prime_pow_succ χ.coeff p k hp, χ.pow, χ.pow]
    rcases χ.prime_cases p hp with h | h | h
    · norm_num [h]
    · rw [h, pow_succ]
      have : (-1 : ℝ) ^ k * -1 + (-1 : ℝ) ^ k = 0 := by ring
      simp [this]
    · cases k <;> simp [h]

/-- Absolute convergence of the inverse local series follows from the
uniform bound and the geometric series. -/
lemma inverse_local_summable (p : ℕ) (hp : p.Prime) :
    Summable (fun k : ℕ ↦ ‖χ.inverse (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by positivity
  have hgeom : Summable (fun k : ℕ ↦ 2 * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le)
      (inv_lt_one_of_one_lt₀ hp1)).mul_left 2
  apply hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro k
  rw [norm_div, Real.norm_natCast, Nat.cast_pow]
  calc
    ‖χ.inverse (p ^ k)‖ / (p : ℝ) ^ k ≤ 2 / (p : ℝ) ^ k :=
      div_le_div_of_nonneg_right (χ.inverse_prime_pow_bound p k hp) (by positivity)
    _ = 2 * ((p : ℝ)⁻¹) ^ k := by rw [inv_pow, div_eq_mul_inv]

/-- The inverse local Euler factor is `(p - χ(p))/(p + 1)`. -/
theorem inverse_local_mass (p : ℕ) (hp : p.Prime) :
    (∑' k : ℕ, χ.inverse (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
      ((p : ℝ) - χ.coeff p) / ((p : ℝ) + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hg : ‖(-1 / (p : ℝ))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (lt_trans zero_lt_one hp1)]
    exact (div_lt_one (lt_trans zero_lt_one hp1)).2 hp1
  have hs : Summable (fun k : ℕ ↦ χ.inverse (p ^ k) / ((p ^ k : ℕ) : ℝ)) :=
    (χ.inverse_local_summable p hp).of_norm
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, χ.inverse_one, Nat.cast_one, div_one]
  have hterm (k : ℕ) : χ.inverse (p ^ (k + 1)) / ((p ^ (k + 1) : ℕ) : ℝ) =
      (-(1 + χ.coeff p) / (p : ℝ)) * ((-1 / (p : ℝ)) ^ k) := by
    rw [χ.inverse_prime_pow_succ p k hp, Nat.cast_pow, pow_succ, div_pow, pow_succ]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [tsum_geometric_of_norm_lt_one hg]
  field_simp
  <;> ring

lemma inverse_local_mass_pos (p : ℕ) (hp : p.Prime) :
    0 < ∑' k : ℕ, χ.inverse (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
  rw [χ.inverse_local_mass p hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hχ : χ.coeff p ≤ 1 := by
    rcases χ.prime_cases p hp with h | h | h <;> linarith
  apply _root_.div_pos <;> linarith

#print axioms factor_mul_inverse
#print axioms inverse_prime_pow_bound
#print axioms inverse_local_mass_pos
end RealQuadraticCoeff
end Erdos975QuadraticCharacterInverse
