import Submission.Erdos975QuadraticCharacterInverse
import Submission.Erdos975QuadraticAffineBound
import Submission.Erdos975ArithmeticMeanTransfer

/-!
# Positive root means under arbitrary nonzero affine substitution

Assume the root coefficients of a base polynomial are `μ² * χ`, where `χ`
is a real quadratic coefficient character, and that the base root mean is
positive.  For every positive natural `a` and integer `b`, the polynomial
`f(aX+b)` also has a positive root mean.  The proof constructs the explicit
correction `ρ_{f(aX+b)} * (λ * μχ)`.  Its prime-power coefficients vanish
at every prime not dividing `a`; its remaining local series are absolutely
summable and have strictly positive sums.  No general root-mean theorem or
admitted specification declaration is used.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975QuadraticAffineMean

open Erdos975SourceAudit Erdos975QuadraticArithmetic
open Erdos975QuadraticCharacterInverse Erdos975QuadraticAffineBound Erdos975ArithmeticMeanTransfer

lemma rootCoeff_nonneg (f : ℤ[X]) (n : ℕ) : 0 ≤ polynomialRootCoeff f n := by
  by_cases hn : n = 0 <;> simp [polynomialRootCoeff, hn]

/-- Normalized prime-power coefficients of a convolution form the usual
Cauchy product. -/
lemma normalized_mul_prime_pow (F G : ArithmeticFunction ℝ) (p k : ℕ) (hp : p.Prime) :
    (F * G) (p ^ k) / ((p ^ k : ℕ) : ℝ) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        (F (p ^ ij.1) / ((p ^ ij.1 : ℕ) : ℝ)) *
        (G (p ^ ij.2) / ((p ^ ij.2 : ℕ) : ℝ)) := by
  rw [convolution_prime_pow _ _ _ _ hp, Finset.sum_div,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (F (p ^ i) / ((p ^ i : ℕ) : ℝ)) *
        (G (p ^ j) / ((p ^ j : ℕ) : ℝ))) k]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := by simpa using Finset.mem_range.mp hi
  have heq : p ^ k = p ^ i * p ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  rw [heq, Nat.cast_mul]
  exact mul_div_mul_comm (F (p ^ i)) (G (p ^ (k - i)))
    ((p ^ i : ℕ) : ℝ) ((p ^ (k - i) : ℕ) : ℝ)

variable (χ : RealQuadraticCoeff) (f : ℤ[X]) (a : ℕ) (b : ℤ)

/-- The correction compares the transformed root coefficients with the
character-model root coefficients. -/
noncomputable def affineCorrection : ArithmeticFunction ℝ :=
  polynomialRootCoeff (affinePrecomp f a b) * χ.inverse

lemma affineCorrection_multiplicative : (affineCorrection χ f a b).IsMultiplicative :=
  (polynomialRootCoeff_multiplicative _).mul χ.inverse_multiplicative

lemma affineCorrection_factor
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff) :
    polynomialRootCoeff (affinePrecomp f a b) =
      affineCorrection χ f a b * polynomialRootCoeff f := by
  dsimp [affineCorrection]
  rw [hfactor]
  calc
    polynomialRootCoeff (affinePrecomp f a b) =
        polynomialRootCoeff (affinePrecomp f a b) * 1 := (mul_one _).symm
    _ = polynomialRootCoeff (affinePrecomp f a b) *
        (χ.inverse * (squarefreeCoeff * χ.coeff)) := by
      rw [mul_comm χ.inverse, χ.factor_mul_inverse]
    _ = _ := by ring

/-- Away from the prime divisors of the slope the whole local correction is
trivial, not just its first coefficient. -/
lemma affineCorrection_good_prime_pow
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff)
    (p k : ℕ) (hp : p.Prime) (hpa : ¬ p ∣ a) :
    affineCorrection χ f a b (p ^ (k + 1)) = 0 := by
  have hcop : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hpa).symm
  have hcompare :
      affineCorrection χ f a b (p ^ (k + 1)) =
        (polynomialRootCoeff f * χ.inverse) (p ^ (k + 1)) := by
    rw [affineCorrection, convolution_prime_pow _ _ _ _ hp,
      convolution_prime_pow _ _ _ _ hp]
    apply Finset.sum_congr rfl
    intro i hi
    rw [affine_rootCoeff_eq_of_coprime f a b (p ^ i) (hcop.pow_right i)]
  rw [hcompare, hfactor, χ.factor_mul_inverse]
  exact ArithmeticFunction.one_apply_ne ((Nat.one_lt_pow (by omega) hp.one_lt).ne')

/-- The transformed root counts have a uniform prime-power bound. -/
lemma affine_root_prime_pow_bound (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff)
    (p k : ℕ) (hp : p.Prime) :
    ‖polynomialRootCoeff (affinePrecomp f a b) (p ^ k)‖ ≤ 2 * (a : ℝ) := by
  have hbase := χ.squarefree_mul_character_prime_pow_bound p k hp
  rw [← hfactor, Real.norm_eq_abs, abs_of_nonneg (rootCoeff_nonneg f _)] at hbase
  have hroot := affine_rootCoeff_le f a ha b (p ^ k)
  rw [Real.norm_eq_abs, abs_of_nonneg (rootCoeff_nonneg _ _)]
  have ha0 : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- At every prime, including primes dividing the slope, the normalized
transformed-root series converges absolutely. -/
lemma affine_root_local_summable (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff)
    (p : ℕ) (hp : p.Prime) :
    Summable (fun k : ℕ ↦ ‖polynomialRootCoeff (affinePrecomp f a b) (p ^ k) /
      ((p ^ k : ℕ) : ℝ)‖) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by positivity
  have hgeom : Summable (fun k : ℕ ↦ (2 * (a : ℝ)) * ((p : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr hp0.le)
      (inv_lt_one_of_one_lt₀ hp1)).mul_left _
  apply hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro k
  rw [norm_div, Real.norm_natCast, Nat.cast_pow]
  calc
    ‖polynomialRootCoeff (affinePrecomp f a b) (p ^ k)‖ / (p : ℝ) ^ k ≤
        (2 * (a : ℝ)) / (p : ℝ) ^ k :=
      div_le_div_of_nonneg_right (affine_root_prime_pow_bound χ f a b ha hfactor p k hp)
        (by positivity)
    _ = (2 * (a : ℝ)) * ((p : ℝ)⁻¹) ^ k := by rw [inv_pow, div_eq_mul_inv]

lemma affineCorrection_local_summable (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff)
    (p : ℕ) (hp : p.Prime) :
    Summable (fun k : ℕ ↦ ‖affineCorrection χ f a b (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm
    (affine_root_local_summable χ f a b ha hfactor p hp) (χ.inverse_local_summable p hp)
  apply h.congr
  intro k
  rw [affineCorrection, normalized_mul_prime_pow _ _ p k hp]

/-- Each correction factor is the product of a strictly positive root
factor and a strictly positive inverse-character factor. -/
theorem affineCorrection_local_positive (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff)
    (p : ℕ) (hp : p.Prime) :
    0 < ∑' k : ℕ, affineCorrection χ f a b (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
  have hroot := affine_root_local_summable χ f a b ha hfactor p hp
  have hinv := χ.inverse_local_summable p hp
  have heq : (∑' k : ℕ, affineCorrection χ f a b (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
      (∑' k : ℕ, polynomialRootCoeff (affinePrecomp f a b) (p ^ k) / ((p ^ k : ℕ) : ℝ)) *
        (∑' k : ℕ, χ.inverse (p ^ k) / ((p ^ k : ℕ) : ℝ)) := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hroot hinv]
    apply tsum_congr
    intro k
    rw [affineCorrection, normalized_mul_prime_pow _ _ p k hp]
  rw [heq]
  apply mul_pos _ (χ.inverse_local_mass_pos p hp)
  refine hroot.of_norm.tsum_pos (fun k ↦ ?_) 0 ?_
  · exact div_nonneg (rootCoeff_nonneg _ _) (by positivity)
  · simp [polynomialRootCoeff_one]

/-- The finite set of prime divisors of a positive slope, with prime proofs
stored in the subtype. -/
noncomputable def primeDivisors (a : ℕ) : Finset Nat.Primes := by
  have hf : {p : Nat.Primes | (p : ℕ) ∈ a.primeFactors}.Finite := by
    exact a.primeFactors.finite_toSet.preimage (f := fun p : Nat.Primes ↦ (p : ℕ))
      Nat.Primes.coe_nat_injective.injOn
  exact hf.toFinset

lemma mem_primeDivisors (a : ℕ) (ha : 0 < a) (p : Nat.Primes) :
    p ∈ primeDivisors a ↔ (p : ℕ) ∣ a := by
  classical
  rw [primeDivisors, Set.Finite.mem_toFinset]
  simpa [Nat.mem_primeFactors, p.property, ha.ne']

/-- The total prime-power tail is a finite sum of convergent local tails. -/
lemma affineCorrection_pair_summable (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      ‖affineCorrection χ f a b ((pk.1 : ℕ) ^ (pk.2 + 1)) /
        (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖) := by
  classical
  apply (summable_prod_of_nonneg (fun pk ↦ norm_nonneg _)).mpr
  constructor
  · intro p
    have hs := affineCorrection_local_summable χ f a b ha hfactor p p.property
    exact (summable_nat_add_iff (f := fun k : ℕ ↦
      ‖affineCorrection χ f a b ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)‖) 1).mpr hs
  · apply summable_of_ne_finset_zero (s := primeDivisors a)
    intro p hp
    have hp' : ¬ (p : ℕ) ∣ a := by
      intro hd
      exact hp ((mem_primeDivisors a ha p).mpr hd)
    have hzero : ∀ k : ℕ,
        affineCorrection χ f a b ((p : ℕ) ^ (k + 1)) = 0 := fun k ↦
      affineCorrection_good_prime_pow χ f a b hfactor p k p.property hp'
    simp [hzero]

/-- The global weighted correction is absolutely summable. -/
theorem affineCorrection_summable (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff) :
    Summable (fun n : ℕ ↦ ‖affineCorrection χ f a b n / (n : ℝ)‖) := by
  have hs := (absolute_summable_iff_prime_power_tails
    (divideByIndex (affineCorrection χ f a b))
    (divideByIndex_multiplicative _ (affineCorrection_multiplicative χ f a b))).2
      (by simpa only [divideByIndex_apply] using
        affineCorrection_pair_summable χ f a b ha hfactor)
  simpa only [divideByIndex_apply] using hs

/-- All local correction factors are positive, so the total correction
mass is strictly positive. -/
theorem affineCorrection_mass_positive (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff) :
    0 < ∑' n : ℕ, affineCorrection χ f a b n / (n : ℝ) := by
  have hs := affineCorrection_summable χ f a b ha hfactor
  have hp := positive_tsum_of_positive_local_factors
    (divideByIndex (affineCorrection χ f a b))
    (divideByIndex_multiplicative _ (affineCorrection_multiplicative χ f a b))
    (by simpa only [divideByIndex_apply] using hs)
    (by simpa only [divideByIndex_apply] using fun p : Nat.Primes ↦
      affineCorrection_local_positive χ f a b ha hfactor p p.property)
  simpa only [divideByIndex_apply] using hp

/-- General positive-mean transfer under any nonzero natural affine slope. -/
theorem affine_positive_root_mean (ha : 0 < a)
    (hfactor : polynomialRootCoeff f = squarefreeCoeff * χ.coeff) (C : ℝ) (hC : 0 < C)
    (hmean : Tendsto (fun N : ℕ ↦ arithmeticSum (polynomialRootCoeff f) N / (N : ℝ))
      atTop (𝓝 C)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦
      arithmeticSum (polynomialRootCoeff (affinePrecomp f a b)) N / (N : ℝ)) atTop (𝓝 c) := by
  let c := (∑' n : ℕ, affineCorrection χ f a b n / (n : ℝ)) * C
  refine ⟨c, mul_pos (affineCorrection_mass_positive χ f a b ha hfactor) hC, ?_⟩
  have h := arithmetic_convolution_mean (polynomialRootCoeff f) (affineCorrection χ f a b) C hmean
    (affineCorrection_summable χ f a b ha hfactor)
  rw [← affineCorrection_factor χ f a b hfactor] at h
  exact h

#print axioms affineCorrection_summable
#print axioms affineCorrection_mass_positive
#print axioms affine_positive_root_mean
end Erdos975QuadraticAffineMean
