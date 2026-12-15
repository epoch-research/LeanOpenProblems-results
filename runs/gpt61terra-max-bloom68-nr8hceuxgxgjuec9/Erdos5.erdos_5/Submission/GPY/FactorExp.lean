import Submission.GPY.LocalPerturbation
import Submission.GPY.PrimeReciprocalProduct

/-!
# Uniform exponential bound for a normalized local factor

A local occupancy bounded by `V` and three kernels of modulus at most `ρ ≤
1/2` give a normalized factor bounded by `exp((3V+5k)ρ)`.  The estimate
is valid even when the local factor vanishes and is uniform in the imaginary
parts.  It is an algebraic analytic bound, not a local asymptotic formula.
-/

open Complex Real Finset Filter
open scoped Topology
set_option maxHeartbeats 4000000
namespace GPY.FactorExp
open GPY.LocalAnalytic

/-- The reciprocal of `1-ρ` is bounded by `exp(2ρ)` on the half-unit
interval. -/
theorem inv_one_sub_le_exp (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) :
    (1 - ρ)⁻¹ ≤ Real.exp (2 * ρ) := by
  have hp : 0 < 1 - ρ := by linarith
  have hrat : (1 - ρ)⁻¹ ≤ 1 + 2 * ρ := by
    rw [← one_div]
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg hρ0 (show 0 ≤ 1 - 2 * ρ by linarith)]
  have hexp := Real.add_one_le_exp (2 * ρ)
  linarith

/-- On the half-unit disk, the inverse of `1-a` satisfies the same bound. -/
theorem norm_inv_one_sub_le_exp (a : ℂ) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (ha : ‖a‖ ≤ ρ) : ‖(1 - a)⁻¹‖ ≤ Real.exp (2 * ρ) := by
  have hlower : 1 - ρ ≤ ‖1 - a‖ := by
    have h := norm_sub_norm_le (1 : ℂ) a
    simp only [norm_one] at h
    linarith
  have hp : 0 < 1 - ρ := by linarith
  have hinv : ‖1 - a‖⁻¹ ≤ (1 - ρ)⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le hp hlower) hp).2 hlower
  rw [norm_inv]
  exact hinv.trans (inv_one_sub_le_exp ρ hρ0 hρ1)

/-- Exponential upper bound for an arbitrary occupancy-normalized factor. -/
theorem norm_perturbed_factor_le_exp (k : ℕ) (v a b c : ℂ) (V ρ : ℝ)
    (hV : 0 ≤ V) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2)
    (hv : ‖v‖ ≤ V) (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ) :
    ‖perturbedNumerator k v a b c / denominator k a b‖ ≤
      Real.exp ((3 * V + 5 * (k : ℝ)) * ρ) := by
  have hsum : ‖a + b - c‖ ≤ 3 * ρ := by
    have h1 := norm_add_le a b
    have h2 := norm_sub_le (a + b) c
    linarith
  have hfirst : ‖1 - v * (a + b - c)‖ ≤ Real.exp (3 * V * ρ) := by
    have h1 := norm_sub_le (1 : ℂ) (v * (a + b - c))
    simp only [norm_one, norm_mul] at h1
    have hmul : ‖v‖ * ‖a + b - c‖ ≤ V * (3 * ρ) :=
      mul_le_mul hv hsum (norm_nonneg _) hV
    have hexp := Real.add_one_le_exp (3 * V * ρ)
    nlinarith
  have hc' : ‖1 - c‖ ≤ Real.exp ρ := by
    have h1 := norm_sub_le (1 : ℂ) c
    simp only [norm_one] at h1
    have hexp := Real.add_one_le_exp ρ
    linarith
  have ha' := norm_inv_one_sub_le_exp a ρ hρ0 hρ1 ha
  have hb' := norm_inv_one_sub_le_exp b ρ hρ0 hρ1 hb
  have hcPow : ‖1 - c‖ ^ k ≤ Real.exp ρ ^ k := pow_le_pow_left₀ (norm_nonneg _) hc' k
  have haPow : ‖(1 - a)⁻¹‖ ^ k ≤ Real.exp (2 * ρ) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) ha' k
  have hbPow : ‖(1 - b)⁻¹‖ ^ k ≤ Real.exp (2 * ρ) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) hb' k
  have heq : ‖perturbedNumerator k v a b c / denominator k a b‖ =
      ‖1 - v * (a + b - c)‖ * ‖1 - c‖ ^ k *
        ‖(1 - a)⁻¹‖ ^ k * ‖(1 - b)⁻¹‖ ^ k := by
    simp only [perturbedNumerator, denominator, div_eq_mul_inv, mul_inv_rev,
      norm_mul, norm_pow]
    simp only [norm_inv, norm_pow, inv_pow]
    ring
  rw [heq]
  calc
    _ ≤ Real.exp (3 * V * ρ) * Real.exp ρ ^ k *
        Real.exp (2 * ρ) ^ k * Real.exp (2 * ρ) ^ k := by gcongr
    _ = Real.exp ((3 * V + 5 * (k : ℝ)) * ρ) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

#print axioms inv_one_sub_le_exp
#print axioms norm_inv_one_sub_le_exp
#print axioms norm_perturbed_factor_le_exp
end GPY.FactorExp
