import Submission.GPY.DivisorSecondMoment
import Submission.GPY.DyadicLargeSieve
import Submission.GPY.VaughanTypeI

/-!
# Energy bounds for Vaughan's long coefficients

The two long coefficients in the Type-II part are supported beyond the
Vaughan thresholds.  Their pointwise and mean-square estimates are elementary
consequences of the divisor second moment and hold uniformly in the
truncation parameters.  We also record the corresponding energy bounds for
the long part of the third Vaughan term.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

set_option maxHeartbeats 1500000

namespace GPY.VaughanLongCoefficients

open GPY.VaughanIdentity GPY.VaughanCoefficients GPY.VaughanTypeI
open GPY.ScaleBounds GPY.CharacterConvolution GPY.DivisorSecondMoment
open GPY.HyperbolaIdentity

/-- The long von Mangoldt coefficient in Vaughan's fourth term. -/
noncomputable def longVonMangoldt (U : ℕ) : ArithmeticFunction ℝ := Λ - term1 U

/-- The long truncated Möbius divisor coefficient in Vaughan's fourth term. -/
noncomputable def longMobius (V : ℕ) : ArithmeticFunction ℝ := mobiusDivisorSum V - 1

theorem longVonMangoldt_apply (U n : ℕ) :
    longVonMangoldt U n = if U < n then Λ n else 0 :=
  vonMangoldt_sub_term1_apply U n

theorem longMobius_apply (V n : ℕ) (hV : 1 ≤ V) :
    longMobius V n = if V < n then mobiusDivisorSum V n else 0 :=
  mobiusDivisorSum_sub_one_apply V n hV

theorem longVonMangoldt_eq_zero_of_le (U n : ℕ) (hn : n ≤ U) :
    longVonMangoldt U n = 0 := by simp [longVonMangoldt_apply, not_lt_of_ge hn]

theorem longMobius_eq_zero_of_le (V n : ℕ) (hV : 1 ≤ V) (hn : n ≤ V) :
    longMobius V n = 0 := by simp [longMobius_apply V n hV, not_lt_of_ge hn]

theorem abs_longVonMangoldt_le_log (U n : ℕ) :
    |longVonMangoldt U n| ≤ Real.log (n : ℝ) := by
  rw [longVonMangoldt_apply]
  split_ifs
  · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log
  · simpa using Real.log_natCast_nonneg n

theorem abs_longMobius_le_card (V n : ℕ) (hV : 1 ≤ V) :
    |longMobius V n| ≤ (n.divisors.card : ℝ) := by
  rw [longMobius_apply V n hV]
  split_ifs
  · exact abs_mobiusDivisorSum_le_card V n
  · simp

/-- Uniform divisor-second-moment bound for the long coefficient. -/
theorem sum_longMobius_sq_le (V N : ℕ) (hV : 1 ≤ V) :
    (∑ n ∈ Finset.Icc 1 N, longMobius V n ^ 2) ≤
      (N : ℝ) * logScale N ^ 3 := by
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := pow_le_pow_left₀ (abs_nonneg (longMobius V n))
        (abs_longMobius_le_card V n hV) 2
      simpa only [sq_abs] using h
    _ ≤ _ := sum_divisor_card_sq_le_log_cube N

/-- The fourth Vaughan term is the negative convolution of the two long
coefficients. -/
theorem term4_eq_long_convolution (U V : ℕ) :
    term4 U V = -(longVonMangoldt U * longMobius V) := rfl

/-- Doubling a natural endpoint costs at most a factor two in the logarithmic
scale. -/
theorem logScale_two_mul_le (T : ℕ) : logScale (2 * T) ≤ 2 * logScale T := by
  by_cases hT : T = 0
  · simp [hT, logScale]
  · have hTr : (T : ℝ) ≠ 0 := by exact_mod_cast hT
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlogT := Real.log_natCast_nonneg T
    unfold logScale
    rw [Nat.cast_mul, Real.log_mul (by norm_num) hTr]
    push_cast
    linarith

/-- A dyadic interval of length `M ≤ T` has squared coefficient energy at
most `M (2 logScale T)^2` whenever the coefficient is bounded by the
logarithmic scale. -/
theorem left_dyadic_energy_le (T M : ℕ) (hMT : M ≤ T) (f : ArithmeticFunction ℝ)
    (hf : ∀ n, |f n| ≤ logScale n) :
    (∑ i : Fin M, ‖(f (M + i.val) : ℂ)‖ ^ 2) ≤
      (M : ℝ) * (2 * logScale T) ^ 2 := by
  have hL : 0 ≤ 2 * logScale T := by have := logScale_ge_one T; positivity
  calc
    _ ≤ ∑ _i : Fin M, (2 * logScale T) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hi2 : M + i.val ≤ 2 * T := by have := i.isLt; omega
      have hlog := (logScale_mono hi2).trans (logScale_two_mul_le T)
      have habs := (hf (M + i.val)).trans hlog
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = _ := by simp

/-- The truncated Möbius coefficient has dyadic right-hand energy at most
`N (logScale T)^3`, whenever `N ≤ T`. -/
theorem right_longMobius_energy_le (T N V : ℕ) (hNT : N ≤ T) (hV : 1 ≤ V) :
    (∑ i : Fin N, ‖(longMobius V (1 + i.val) : ℂ)‖ ^ 2) ≤
      (N : ℝ) * logScale T ^ 3 := by
  have heq : (∑ i : Fin N, ‖(longMobius V (1 + i.val) : ℂ)‖ ^ 2) =
      ∑ n ∈ Finset.Icc 1 N, longMobius V n ^ 2 := by
    rw [sum_Icc_one_eq_range]
    rw [show (∑ i : Fin N, ‖(longMobius V (1 + i.val) : ℂ)‖ ^ 2) =
      ∑ i ∈ Finset.range N, ‖(longMobius V (1 + i) : ℂ)‖ ^ 2 from
        Fin.sum_univ_eq_sum_range (fun i => ‖(longMobius V (1 + i) : ℂ)‖ ^ 2) N]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [heq]
  have hpow := pow_le_pow_left₀ (by have := logScale_ge_one N; linarith)
    (logScale_mono hNT) 3
  exact (sum_longMobius_sq_le V N hV).trans
    (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N))

/-- The constant coefficient has the same (weaker but convenient) energy
bound. -/
theorem right_zeta_energy_le (T N : ℕ) (hNT : N ≤ T) :
    (∑ i : Fin N, ‖((ζ : ArithmeticFunction ℝ) (1 + i.val) : ℂ)‖ ^ 2) ≤
      (N : ℝ) * logScale T ^ 3 := by
  have hL := logScale_ge_one T
  have hpow : (1 : ℝ) ≤ logScale T ^ 3 := one_le_pow₀ hL
  calc
    _ = (N : ℝ) := by simp [ArithmeticFunction.zeta_apply]
    _ ≤ (N : ℝ) * logScale T ^ 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- Von Mangoldt's coefficient also has the convenient cubic-logarithmic
right energy bound; this handles large moduli directly. -/
theorem right_vonMangoldt_energy_le (T N : ℕ) (hNT : N ≤ T) :
    (∑ i : Fin N, ‖(Λ (1 + i.val) : ℂ)‖ ^ 2) ≤
      (N : ℝ) * logScale T ^ 3 := by
  have hL : 1 ≤ logScale T := logScale_ge_one T
  have hL0 : 0 ≤ logScale T := by linarith
  have hpow : logScale T ^ 2 ≤ logScale T ^ 3 := by nlinarith [sq_nonneg (logScale T)]
  calc
    _ ≤ ∑ _i : Fin N, logScale T ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hiT : 1 + i.val ≤ T := by have := i.isLt; omega
      have habs : |Λ (1 + i.val)| ≤ logScale T := by
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans (log_nat_le_logScale hiT)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (N : ℝ) * logScale T ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N)

#print axioms right_vonMangoldt_energy_le
#print axioms longVonMangoldt_eq_zero_of_le
#print axioms longMobius_eq_zero_of_le
#print axioms abs_longVonMangoldt_le_log
#print axioms sum_longMobius_sq_le
#print axioms term4_eq_long_convolution
#print axioms left_dyadic_energy_le
#print axioms right_longMobius_energy_le
#print axioms right_zeta_energy_le

end GPY.VaughanLongCoefficients
