import Submission.Erdos975LocalConvergence
import Submission.Erdos975QuadraticRootBridge

/-!
# Arithmetic factorization for roots of `X² + 1`

The quadratic root-counting function factors as the Dirichlet convolution
of the squarefree indicator and the character modulo 4.  We also isolate the
square-supported Möbius correction relating the squarefree indicator to the
constant-one arithmetic function.

This file does not import `Submission.Spec`.
-/

open Polynomial Filter Finset Topology Nat
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

namespace Erdos975QuadraticArithmetic

open Erdos975SourceAudit

/-- The real-valued primitive quadratic character modulo four. -/
noncomputable def chi4 : ArithmeticFunction ℝ :=
  (toArithmeticFunction (fun n : ℕ ↦ ZMod.χ₄ (n : ZMod 4)) : ArithmeticFunction ℤ)

/-- The indicator of squarefree natural numbers. -/
noncomputable def squarefreeCoeff : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ).ppow 2

/-- The coefficients of `1 / ζ(2s)`, defined via Dirichlet inversion. -/
noncomputable def squareMoebius : ArithmeticFunction ℝ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * squarefreeCoeff

lemma chi4_apply (n : ℕ) : chi4 n = (ZMod.χ₄ (n : ZMod 4) : ℝ) := by
  by_cases h : n = 0
  · subst n
    simp [chi4, toArithmeticFunction]
  · change (((toArithmeticFunction (fun n : ℕ ↦ ZMod.χ₄ (n : ZMod 4)) :
        ArithmeticFunction ℤ) n : ℤ) : ℝ) = _
    rw [← DirichletCharacter.apply_eq_toArithmeticFunction_apply ZMod.χ₄ h]

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  simp [chi4_apply, Nat.cast_mul, map_mul]

lemma chi4_pow (n k : ℕ) : chi4 (n ^ k) = (chi4 n) ^ k := by
  simp [chi4_apply, Nat.cast_pow, map_pow]

lemma chi4_one : chi4 1 = 1 := by simp [chi4_apply]

lemma chi4_multiplicative : chi4.IsMultiplicative := by
  refine ⟨chi4_one, ?_⟩
  intro m n _
  exact chi4_mul m n

lemma squarefreeCoeff_apply (n : ℕ) :
    squarefreeCoeff n = if Squarefree n then 1 else 0 := by
  rw [squarefreeCoeff, ArithmeticFunction.ppow_apply (by decide)]
  change ((ArithmeticFunction.moebius n : ℤ) : ℝ) ^ 2 = _
  rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
  split_ifs <;> simp

lemma squarefreeCoeff_multiplicative : squarefreeCoeff.IsMultiplicative := by
  exact ArithmeticFunction.isMultiplicative_moebius.intCast.ppow

lemma squareMoebius_multiplicative : squareMoebius.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.mul squarefreeCoeff_multiplicative

lemma squarefreeCoeff_one : squarefreeCoeff 1 = 1 := squarefreeCoeff_multiplicative.map_one

lemma squarefreeCoeff_prime (p : ℕ) (hp : p.Prime) : squarefreeCoeff p = 1 := by
  simp [squarefreeCoeff_apply, hp.squarefree]

lemma squarefreeCoeff_prime_pow_ge_two (p k : ℕ) (hp : p.Prime) (hk : 2 ≤ k) :
    squarefreeCoeff (p ^ k) = 0 := by
  rw [squarefreeCoeff_apply, if_neg]
  rw [Nat.squarefree_pow_iff hp.ne_one (by omega : k ≠ 0)]
  exact fun h ↦ by omega

lemma squareMoebius_one : squareMoebius 1 = 1 := squareMoebius_multiplicative.map_one

/-- Dirichlet convolution at a prime power, with the exponent made explicit. -/
lemma convolution_prime_pow (f g : ArithmeticFunction ℝ) (p k : ℕ) (hp : p.Prime) :
    (f * g) (p ^ k) = ∑ i ∈ Finset.range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b), Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.pow_div (by simpa using Finset.mem_range.mp hi) hp.pos]

/-- Only the first two prime powers of the squarefree indicator contribute. -/
lemma squarefree_convolution_prime_pow_succ (g : ArithmeticFunction ℝ)
    (p k : ℕ) (hp : p.Prime) :
    (squarefreeCoeff * g) (p ^ (k + 1)) = g (p ^ (k + 1)) + g (p ^ k) := by
  rw [convolution_prime_pow _ _ _ _ hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ i ∈ Finset.range k,
      squarefreeCoeff (p ^ (i + 1 + 1)) * g (p ^ (k + 1 - (i + 1 + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [squarefreeCoeff_prime_pow_ge_two p (i + 1 + 1) hp (by omega), zero_mul]
  rw [hzero]
  simp [squarefreeCoeff_one, squarefreeCoeff_prime p hp, add_comm]

lemma chi4_two : chi4 2 = 0 := by
  norm_num [chi4_apply, ZMod.χ₄]

lemma chi4_prime_odd_cases (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    chi4 p = 1 ∨ chi4 p = -1 := by
  have hz : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    simp
  have h := legendreSym.eq_one_or_neg_one p hz
  rw [legendreSym.at_neg_one hp2] at h
  rcases h with h | h
  · left; simp [chi4_apply, h]
  · right; simp [chi4_apply, h]

/-- The root-count coefficient is the convolution `μ² * χ₄`. -/
theorem rootCoeff_eq_squarefree_mul_chi4 :
    polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) = squarefreeCoeff * chi4 := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (polynomialRootCoeff_multiplicative _) _
    (squarefreeCoeff_multiplicative.mul chi4_multiplicative)).2
  intro p k hp
  let : Fact p.Prime := ⟨hp⟩
  cases k with
  | zero => simp [polynomialRootCoeff_one, squarefreeCoeff_one, chi4_one]
  | succ k =>
    rw [squarefree_convolution_prime_pow_succ chi4 p k hp]
    by_cases hp2 : p = 2
    · subst p
      cases k with
      | zero => simp [rho_X_sq_plus_one_two, chi4_two, chi4_one]
      | succ k =>
        rw [rho_X_sq_plus_one_two_power (k + 2) (by omega)]
        simp [chi4_pow, chi4_two]
    · rw [rho_X_sq_plus_one_odd_prime_power p hp2 (k + 1) (by omega)]
      rcases chi4_prime_odd_cases p hp2 with hc | hc
      · have hleg : legendreSym p (-1) = 1 := by
          rw [legendreSym.at_neg_one hp2]
          have hc' := hc
          rw [chi4_apply] at hc'
          exact_mod_cast hc'
        norm_num [hleg, chi4_pow, hc]
      · have hleg : legendreSym p (-1) = -1 := by
          rw [legendreSym.at_neg_one hp2]
          have hc' := hc
          rw [chi4_apply] at hc'
          exact_mod_cast hc'
        rw [hleg, if_neg (by norm_num : (-1 : ℤ) ≠ 1),
          chi4_pow p (k + 1), chi4_pow p k, hc, pow_succ]
        ring

/-- The squarefree coefficient is `ζ(s) / ζ(2s)` formally. -/
theorem squarefree_eq_squareMoebius_mul_zeta :
    squarefreeCoeff = squareMoebius * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
  symm
  calc
    squareMoebius * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
        squarefreeCoeff * ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
      dsimp [squareMoebius]
      ring
    _ = squarefreeCoeff := by rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]

/-- The root coefficient is the character divisor-sum coefficient, corrected
by the square-supported Möbius factor. -/
theorem rootCoeff_eq_squareMoebius_mul_chi4_zeta :
    polynomialRootCoeff (X ^ 2 + 1 : ℤ[X]) =
      squareMoebius * (chi4 * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
  rw [rootCoeff_eq_squarefree_mul_chi4, squarefree_eq_squareMoebius_mul_zeta]
  ring

lemma squareMoebius_prime_pow_succ_formula (p k : ℕ) (hp : p.Prime) :
    squareMoebius (p ^ (k + 1)) =
      (ArithmeticFunction.moebius (p ^ (k + 1)) : ℝ) +
        (ArithmeticFunction.moebius (p ^ k) : ℝ) := by
  rw [squareMoebius, mul_comm, squarefree_convolution_prime_pow_succ _ p k hp]
  simp

/-- The correction has local coefficients `1, 0, -1, 0, 0, ...`. -/
lemma squareMoebius_prime_pow_succ (p k : ℕ) (hp : p.Prime) :
    squareMoebius (p ^ (k + 1)) = if k = 1 then -1 else 0 := by
  rw [squareMoebius_prime_pow_succ_formula p k hp]
  cases k with
  | zero => simp [ArithmeticFunction.moebius_apply_prime hp]
  | succ k =>
    cases k with
    | zero =>
      have h2 : ArithmeticFunction.moebius (p ^ 2) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by decide : 2 ≠ 0)]
        rfl
      simp [h2, ArithmeticFunction.moebius_apply_prime hp]
    | succ k =>
      have h2 : ArithmeticFunction.moebius (p ^ (k + 1 + 1)) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k + 1 + 1 ≠ 0)]
        simp
      have h3 : ArithmeticFunction.moebius (p ^ (k + 1 + 1 + 1)) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega : k + 1 + 1 + 1 ≠ 0)]
        simp
      simp [h2, h3]

/-- The weighted prime-power tails of the square correction are summable. -/
lemma squareMoebius_prime_power_tail_summable :
    Summable (fun pk : Nat.Primes × ℕ ↦
      ‖squareMoebius ((pk.1 : ℕ) ^ (pk.2 + 1)) /
        (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖) := by
  let T : Nat.Primes × ℕ → ℝ := fun pk ↦
    ‖squareMoebius ((pk.1 : ℕ) ^ (pk.2 + 1)) /
      (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖
  change Summable T
  have hsingle (p : Nat.Primes) : (∑' k : ℕ, T (p, k)) = 1 / ((p : ℕ) : ℝ) ^ 2 := by
    rw [tsum_eq_single 1]
    · have h : squareMoebius ((p : ℕ) ^ 2) = -1 := by
        simpa using squareMoebius_prime_pow_succ (p : ℕ) 1 p.property
      change ‖squareMoebius ((p : ℕ) ^ 2) / (((p : ℕ) ^ 2 : ℕ) : ℝ)‖ = _
      rw [h]
      simp [Nat.cast_pow, div_eq_mul_inv]
    · intro k hk
      have h := squareMoebius_prime_pow_succ (p : ℕ) k p.property
      rw [if_neg hk] at h
      change ‖squareMoebius ((p : ℕ) ^ (k + 1)) / _‖ = 0
      simp [h]
  have hprime : Summable (fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ 2) := by
    have hnat : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    exact hnat.subtype _
  apply (summable_prod_of_nonneg (f := T) (fun pk ↦ norm_nonneg _)).2
  refine ⟨?_, ?_⟩
  · intro p
    apply summable_of_ne_finset_zero (s := {1})
    intro k hk
    have hne : k ≠ 1 := by simpa using hk
    have h := squareMoebius_prime_pow_succ (p : ℕ) k p.property
    rw [if_neg hne] at h
    change ‖squareMoebius ((p : ℕ) ^ (k + 1)) / _‖ = 0
    simp [h]
  · have heq : (fun p : Nat.Primes ↦ ∑' k : ℕ, T (p, k)) =
        (fun p : Nat.Primes ↦ 1 / ((p : ℕ) : ℝ) ^ 2) := funext hsingle
    rw [heq]
    exact hprime

/-- The square-supported Möbius correction has an absolutely convergent
weighted series at `s = 1`. -/
theorem squareMoebius_weight_summable :
    Summable (fun n : ℕ ↦ ‖squareMoebius n / (n : ℝ)‖) := by
  have hs := (absolute_summable_iff_prime_power_tails
    (divideByIndex squareMoebius)
    (divideByIndex_multiplicative _ squareMoebius_multiplicative)).2 (by
      simpa only [divideByIndex_apply] using squareMoebius_prime_power_tail_summable)
  simpa only [divideByIndex_apply] using hs

/-- Every local correction factor equals `1 - p⁻²`, and is positive. -/
lemma squareMoebius_local_sum (p : Nat.Primes) :
    (∑' k : ℕ, squareMoebius ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)) =
      1 - 1 / ((p : ℕ) : ℝ) ^ 2 := by
  have htwo : squareMoebius ((p : ℕ) ^ 2) = -1 := by
    simpa using squareMoebius_prime_pow_succ (p : ℕ) 1 p.property
  rw [tsum_eq_sum (s := {0, 2})]
  · simp [squareMoebius_one, htwo, Nat.cast_pow, sub_eq_add_neg, div_eq_mul_inv]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk0 : k ≠ 0 := hk.1
    have hk2 : k ≠ 2 := hk.2
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [squareMoebius_prime_pow_succ (p : ℕ) j p.property, if_neg (by omega : j ≠ 1), zero_div]

lemma squareMoebius_local_positive (p : Nat.Primes) :
    0 < ∑' k : ℕ, squareMoebius ((p : ℕ) ^ k) /
      (((p : ℕ) ^ k : ℕ) : ℝ) := by
  rw [squareMoebius_local_sum]
  have hp : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.property.one_lt
  have hp2 : (1 : ℝ) < ((p : ℕ) : ℝ) ^ 2 := by nlinarith
  have hfrac : 1 / ((p : ℕ) : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).2 hp2
  linarith

/-- The total weighted correction is strictly positive. -/
theorem squareMoebius_weight_positive :
    0 < ∑' n : ℕ, squareMoebius n / (n : ℝ) := by
  have hp := positive_tsum_of_positive_local_factors
    (divideByIndex squareMoebius)
    (divideByIndex_multiplicative _ squareMoebius_multiplicative)
    (by simpa only [divideByIndex_apply] using squareMoebius_weight_summable)
    (by simpa only [divideByIndex_apply] using squareMoebius_local_positive)
  simpa only [divideByIndex_apply] using hp

#print axioms rootCoeff_eq_squareMoebius_mul_chi4_zeta
#print axioms squareMoebius_weight_summable
#print axioms squareMoebius_weight_positive
end Erdos975QuadraticArithmetic
