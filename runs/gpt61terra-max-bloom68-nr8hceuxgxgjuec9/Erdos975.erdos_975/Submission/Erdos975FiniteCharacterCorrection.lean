import Submission.Erdos975QuadraticAffineMean

/-!
# Positive means under finitely many local quadratic-character corrections

Let `F` be a nonnegative multiplicative arithmetic function.  Suppose it
agrees at all prime powers, outside a finite set of primes, with the model
`μ² * χ` for a real quadratic coefficient character `χ`.  If the normalized
local series of `F` converge absolutely and the model has a positive mean,
then `F` has a positive mean as well.  No polynomial or affine-shape
assumption is needed.

The correction `F * (μ² * χ)⁻¹` is supported at the exceptional primes.
Its local factor is the product of the positive local factor of `F` and the
explicit positive inverse-character factor.  The global mass is therefore
positive.  This proof does not use the specification or an ideal-counting
root-mean theorem.
-/

open Polynomial Filter Finset Topology Nat
namespace Erdos975FiniteCharacterCorrection

open Erdos975SourceAudit Erdos975QuadraticArithmetic
open Erdos975QuadraticCharacterInverse Erdos975QuadraticAffineMean
open Erdos975ArithmeticMeanTransfer

variable (χ : RealQuadraticCoeff) (F : ArithmeticFunction ℝ)

/-- The multiplicative comparison with the standard quadratic model. -/
noncomputable def finiteCorrection : ArithmeticFunction ℝ := F * χ.inverse

lemma finiteCorrection_multiplicative (hF : F.IsMultiplicative) :
    (finiteCorrection χ F).IsMultiplicative := hF.mul χ.inverse_multiplicative

lemma finiteCorrection_factor :
    F = finiteCorrection χ F * (squarefreeCoeff * χ.coeff) := by
  dsimp [finiteCorrection]
  calc
    F = F * 1 := (mul_one _).symm
    _ = F * (χ.inverse * (squarefreeCoeff * χ.coeff)) := by
      rw [mul_comm χ.inverse, χ.factor_mul_inverse]
    _ = _ := by ring

/-- If two multiplicative functions have the same whole local factor, the
local correction is trivial at all positive powers of that prime. -/
lemma finiteCorrection_good_prime_pow (p k : ℕ) (hp : p.Prime)
    (hlocal : ∀ j : ℕ, F (p ^ j) = (squarefreeCoeff * χ.coeff) (p ^ j)) :
    finiteCorrection χ F (p ^ (k + 1)) = 0 := by
  have heq : finiteCorrection χ F (p ^ (k + 1)) =
      ((squarefreeCoeff * χ.coeff) * χ.inverse) (p ^ (k + 1)) := by
    rw [finiteCorrection, convolution_prime_pow _ _ _ _ hp,
      convolution_prime_pow _ _ _ _ hp]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hlocal i]
  rw [heq, χ.factor_mul_inverse]
  exact ArithmeticFunction.one_apply_ne ((Nat.one_lt_pow (by omega) hp.one_lt).ne')

lemma finiteCorrection_local_summable (p : ℕ) (hp : p.Prime)
    (hlocal : Summable (fun k : ℕ ↦ ‖F (p ^ k) / ((p ^ k : ℕ) : ℝ)‖)) :
    Summable (fun k : ℕ ↦ ‖finiteCorrection χ F (p ^ k) / ((p ^ k : ℕ) : ℝ)‖) := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hlocal
    (χ.inverse_local_summable p hp)
  apply h.congr
  intro k
  rw [finiteCorrection, normalized_mul_prime_pow _ _ p k hp]

/-- Each local correction has strictly positive mass. -/
theorem finiteCorrection_local_positive (hF : F.IsMultiplicative) (hF0 : ∀ n, 0 ≤ F n)
    (p : ℕ) (hp : p.Prime)
    (hlocal : Summable (fun k : ℕ ↦ ‖F (p ^ k) / ((p ^ k : ℕ) : ℝ)‖)) :
    0 < ∑' k : ℕ, finiteCorrection χ F (p ^ k) / ((p ^ k : ℕ) : ℝ) := by
  have hinv := χ.inverse_local_summable p hp
  have heq : (∑' k : ℕ, finiteCorrection χ F (p ^ k) / ((p ^ k : ℕ) : ℝ)) =
      (∑' k : ℕ, F (p ^ k) / ((p ^ k : ℕ) : ℝ)) *
        (∑' k : ℕ, χ.inverse (p ^ k) / ((p ^ k : ℕ) : ℝ)) := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hlocal hinv]
    apply tsum_congr
    intro k
    rw [finiteCorrection, normalized_mul_prime_pow _ _ p k hp]
  rw [heq]
  apply mul_pos _ (χ.inverse_local_mass_pos p hp)
  refine hlocal.of_norm.tsum_pos (fun k ↦ ?_) 0 ?_
  · exact div_nonneg (hF0 _) (by positivity)
  · simp [hF.map_one]

variable (S : Finset Nat.Primes)

/-- With finitely many exceptional primes, all weighted local correction
tails are jointly summable. -/
lemma finiteCorrection_pair_summable
    (hlocal : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦
      ‖F ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)‖))
    (hgood : ∀ p : Nat.Primes, p ∉ S → ∀ k : ℕ,
      F ((p : ℕ) ^ k) = (squarefreeCoeff * χ.coeff) ((p : ℕ) ^ k)) :
    Summable (fun pk : Nat.Primes × ℕ ↦
      ‖finiteCorrection χ F ((pk.1 : ℕ) ^ (pk.2 + 1)) /
        (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ℝ)‖) := by
  classical
  apply (summable_prod_of_nonneg (fun pk ↦ norm_nonneg _)).mpr
  constructor
  · intro p
    have hs := finiteCorrection_local_summable χ F p p.property (hlocal p)
    exact (summable_nat_add_iff (f := fun k : ℕ ↦
      ‖finiteCorrection χ F ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)‖) 1).mpr hs
  · apply summable_of_ne_finset_zero (s := S)
    intro p hp
    have hzero : ∀ k : ℕ, finiteCorrection χ F ((p : ℕ) ^ (k + 1)) = 0 := fun k ↦
      finiteCorrection_good_prime_pow χ F p k p.property (hgood p hp)
    simp [hzero]

/-- The correction has an absolutely convergent Dirichlet series at 1. -/
theorem finiteCorrection_summable (hF : F.IsMultiplicative)
    (hlocal : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦
      ‖F ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)‖))
    (hgood : ∀ p : Nat.Primes, p ∉ S → ∀ k : ℕ,
      F ((p : ℕ) ^ k) = (squarefreeCoeff * χ.coeff) ((p : ℕ) ^ k)) :
    Summable (fun n : ℕ ↦ ‖finiteCorrection χ F n / (n : ℝ)‖) := by
  have hs := (absolute_summable_iff_prime_power_tails
    (divideByIndex (finiteCorrection χ F))
    (divideByIndex_multiplicative _ (finiteCorrection_multiplicative χ F hF))).2
      (by simpa only [divideByIndex_apply] using
        finiteCorrection_pair_summable χ F S hlocal hgood)
  simpa only [divideByIndex_apply] using hs

/-- The product of local factors is positive, not merely nonnegative. -/
theorem finiteCorrection_mass_positive (hF : F.IsMultiplicative) (hF0 : ∀ n, 0 ≤ F n)
    (hlocal : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦
      ‖F ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)‖))
    (hgood : ∀ p : Nat.Primes, p ∉ S → ∀ k : ℕ,
      F ((p : ℕ) ^ k) = (squarefreeCoeff * χ.coeff) ((p : ℕ) ^ k)) :
    0 < ∑' n : ℕ, finiteCorrection χ F n / (n : ℝ) := by
  have hs := finiteCorrection_summable χ F S hF hlocal hgood
  have hp := positive_tsum_of_positive_local_factors
    (divideByIndex (finiteCorrection χ F))
    (divideByIndex_multiplicative _ (finiteCorrection_multiplicative χ F hF))
    (by simpa only [divideByIndex_apply] using hs)
    (by simpa only [divideByIndex_apply] using fun p : Nat.Primes ↦
      finiteCorrection_local_positive χ F hF hF0 p p.property (hlocal p))
  simpa only [divideByIndex_apply] using hp

/-- General finite-prime transfer for nonnegative multiplicative functions. -/
theorem finite_prime_positive_mean (hF : F.IsMultiplicative) (hF0 : ∀ n, 0 ≤ F n)
    (hlocal : ∀ p : Nat.Primes, Summable (fun k : ℕ ↦
      ‖F ((p : ℕ) ^ k) / (((p : ℕ) ^ k : ℕ) : ℝ)‖))
    (hgood : ∀ p : Nat.Primes, p ∉ S → ∀ k : ℕ,
      F ((p : ℕ) ^ k) = (squarefreeCoeff * χ.coeff) ((p : ℕ) ^ k))
    (C : ℝ) (hC : 0 < C)
    (hmean : Tendsto (fun N : ℕ ↦
      arithmeticSum (squarefreeCoeff * χ.coeff) N / (N : ℝ)) atTop (𝓝 C)) :
    ∃ c > (0 : ℝ), Tendsto (fun N : ℕ ↦ arithmeticSum F N / (N : ℝ)) atTop (𝓝 c) := by
  let c := (∑' n : ℕ, finiteCorrection χ F n / (n : ℝ)) * C
  refine ⟨c, mul_pos (finiteCorrection_mass_positive χ F S hF hF0 hlocal hgood) hC, ?_⟩
  have h := arithmetic_convolution_mean (squarefreeCoeff * χ.coeff) (finiteCorrection χ F) C
    hmean (finiteCorrection_summable χ F S hF hlocal hgood)
  rw [← finiteCorrection_factor χ F] at h
  exact h

#print axioms finiteCorrection_summable
#print axioms finiteCorrection_mass_positive
#print axioms finite_prime_positive_mean
end Erdos975FiniteCharacterCorrection
