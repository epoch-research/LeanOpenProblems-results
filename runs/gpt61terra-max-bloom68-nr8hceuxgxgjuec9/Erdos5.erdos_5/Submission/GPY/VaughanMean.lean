import Submission.GPY.VaughanShapeBounds
import Submission.GPY.VaughanShortMean

/-!
# Vaughan's maximal primitive-character mean

This file assembles the verified Vaughan identity, short Pólya–Vinogradov
bounds, maximal bilinear large sieve, divisor second moment, and dyadic
estimates.  A fixed sixth-root cutoff handles `Q² ≤ T`; the complementary
range is handled directly by the maximal large sieve.  The resulting
unconditional estimate proves the relaxed `VaughanPrimitiveMaximalMean`
proposition used in the Bombieri–Vinogradov reduction.

The proof does not use Siegel–Walfisz, a prime number theorem, or the GPY
local-divisor asymptotics.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.zeta

set_option maxHeartbeats 2000000

namespace GPY.VaughanMean

open GPY.ScaleBounds GPY.PrefixHarmonic GPY.VaughanReduction
open GPY.VaughanFinite GPY.VaughanShortMean GPY.VaughanLongMean
open GPY.VaughanShapeBounds GPY.VaughanParameters GPY.VaughanIdentity GPY.VaughanTypeI

/-- An explicit absolute constant for the relaxed Vaughan mean. -/
noncomputable def vaughanConstant : ℝ := 20 * (1 + dyadicLogConstant)

theorem vaughanConstant_pos : 0 < vaughanConstant := by
  have h := dyadicLogConstant_pos
  unfold vaughanConstant
  positivity

/-- The three short Vaughan pieces in the range `Q² ≤ T`, with all
logarithmic factors absorbed into the sixth power. -/
theorem short_three_means_le (T Q : ℕ) (hT : 1 ≤ T) (hQT : Q ≤ T)
    (hQsq : Q ^ 2 ≤ T) :
    let U := sixthRootCutoff T
    arithmeticMean T Q (term1 U) + arithmeticMean T Q (term2 U) +
      arithmeticMean T Q (shortTypeI U U) ≤
        10 * logScale T ^ 6 * reducedShape T Q := by
  let U := sixthRootCutoff T
  let L := logScale T
  let R := reducedShape T Q
  let a : ℝ := T
  let b : ℝ := (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ)
  let c : ℝ := (Q : ℝ) * (T : ℝ) ^ (11 / 12 : ℝ)
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hR : R = a + b + c := rfl
  have hR0 : 0 ≤ R := reducedShape_nonneg T Q
  have hL1 : 1 ≤ L := logScale_ge_one T
  have hL0 : 0 ≤ L := by linarith
  have hL16 : L ≤ L ^ 6 := by simpa using (pow_le_pow_right₀ hL1 (show 1 ≤ 6 by norm_num))
  have hL26 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL60 : 0 ≤ L ^ 6 := pow_nonneg hL0 _
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have hUroot := sixthRootCutoff_le_sqrt T hT
  have hshort := cutoff_mul_sqrtQ_le_sqrtT T Q hT hQsq
  have hq2 : 0 ≤ (Q : ℝ) ^ 2 := sq_nonneg _
  have h1coef : (Q : ℝ) ^ 2 * (U : ℝ) ≤ b := by
    exact mul_le_mul_of_nonneg_left hUroot hq2
  have hshortcoef : (U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) ≤ b := by
    have h := mul_le_mul_of_nonneg_left hshort hq2
    dsimp [b] at *
    nlinarith
  have h1 : arithmeticMean T Q (term1 U) ≤ L ^ 6 * R := by
    calc
      _ ≤ (Q : ℝ) ^ 2 * (U : ℝ) * L := term1_mean_le T Q U
      _ ≤ b * L := mul_le_mul_of_nonneg_right h1coef hL0
      _ ≤ b * L ^ 6 := mul_le_mul_of_nonneg_left hL16 hb
      _ ≤ R * L ^ 6 := mul_le_mul_of_nonneg_right (by rw [hR]; linarith) hL60
      _ = _ := by ring
  have h2coef : a + 6 * ((U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ)) ≤ 6 * R := by
    rw [hR]
    linarith
  have h2 : arithmeticMean T Q (term2 U) ≤ 6 * L ^ 6 * R := by
    calc
      _ ≤ (T : ℝ) * L ^ 2 +
          6 * (U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * L ^ 2 :=
        term2_mean_le T Q U hQT
      _ = (a + 6 * ((U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ))) * L ^ 2 := by
        dsimp [a]; ring
      _ ≤ (6 * R) * L ^ 2 := mul_le_mul_of_nonneg_right h2coef (sq_nonneg L)
      _ ≤ (6 * R) * L ^ 6 := mul_le_mul_of_nonneg_left hL26 (by positivity)
      _ = _ := by ring
  have h3coef : a + 3 * ((U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ)) ≤ 3 * R := by
    rw [hR]
    linarith
  have h3 : arithmeticMean T Q (shortTypeI U U) ≤ 3 * L ^ 6 * R := by
    calc
      _ ≤ (T : ℝ) * L ^ 2 +
          3 * (U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ) * L ^ 2 :=
        shortTypeI_mean_le T Q U U hQT
      _ = (a + 3 * ((U : ℝ) * (Q : ℝ) ^ 2 * Real.sqrt (Q : ℝ))) * L ^ 2 := by
        dsimp [a]; ring
      _ ≤ (3 * R) * L ^ 2 := mul_le_mul_of_nonneg_right h3coef (sq_nonneg L)
      _ ≤ (3 * R) * L ^ 6 := mul_le_mul_of_nonneg_left hL26 (by positivity)
      _ = _ := by ring
  change arithmeticMean T Q (term1 U) + arithmeticMean T Q (term2 U) +
    arithmeticMean T Q (shortTypeI U U) ≤ 10 * L ^ 6 * R
  linarith

/-- The complete Vaughan mean in the range `Q² ≤ T`. -/
theorem vaughan_mean_small_moduli (T Q : ℕ) (hT : 1 ≤ T) (hQ : 0 < Q)
    (hQT : Q ≤ T) (hQsq : Q ^ 2 ≤ T) :
    prefixSum (vaughanTerm T) Q ≤
      (10 + 11 * dyadicLogConstant) * logScale T ^ 6 * reducedShape T Q := by
  let U := sixthRootCutoff T
  let L := logScale T
  let R := reducedShape T Q
  let C := dyadicLogConstant
  have hU : 0 < U := by have := (sixthRootCutoff_bounds T hT).1; omega
  have hU1 : 1 ≤ U := (sixthRootCutoff_bounds T hT).1
  have hL0 : 0 ≤ L := by have := logScale_ge_one T; positivity
  have hC0 : 0 ≤ C := dyadicLogConstant_pos.le
  have hfac : 0 ≤ C * L ^ 6 := by positivity
  have hshort := short_three_means_le T Q hT hQT hQsq
  have hlongI : arithmeticMean T Q (longTypeI U U) ≤ 5 * C * L ^ 6 * R := by
    calc
      _ ≤ C * L ^ 6 * longBlockShape T Q U (U * U) :=
        longTypeI_mean_le T Q U U hT hQ hQT hU
      _ ≤ C * L ^ 6 * (5 * R) := mul_le_mul_of_nonneg_left (longTypeI_shape_le T Q hT) hfac
      _ = _ := by ring
  have hlong4 : arithmeticMean T Q (term4 U U) ≤ 6 * C * L ^ 6 * R := by
    calc
      _ ≤ C * L ^ 6 * longBlockShape T Q U (T / (U + 1)) :=
        term4_mean_le T Q U U hT hQ hQT hU hU1
      _ ≤ C * L ^ 6 * (6 * R) := mul_le_mul_of_nonneg_left (term4_shape_le T Q hT) hfac
      _ = _ := by ring
  have hsplit := vaughan_prefix_le_five_means T Q U U
  calc
    _ ≤ 10 * L ^ 6 * R + 5 * C * L ^ 6 * R + 6 * C * L ^ 6 * R := by linarith
    _ = _ := by dsimp [L, R, C]; ring

/-- The complete Vaughan mean in the complementary range `T ≤ Q²`. -/
theorem vaughan_mean_large_moduli (T Q : ℕ) (hT : 1 ≤ T) (hQ : 0 < Q)
    (hQT : Q ≤ T) (hlarge : T ≤ Q ^ 2) :
    prefixSum (vaughanTerm T) Q ≤
      5 * dyadicLogConstant * logScale T ^ 6 * reducedShape T Q := by
  rw [vaughan_prefix_eq_arithmeticMean]
  have h := vonMangoldt_mean_large_moduli T Q hT hQ hQT hlarge
  have hR : (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) ≤ reducedShape T Q := by
    unfold reducedShape
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hp : 0 ≤ (Q : ℝ) * (T : ℝ) ^ (11 / 12 : ℝ) := by positivity
    linarith
  have hfac : 0 ≤ 5 * dyadicLogConstant * logScale T ^ 6 := by
    have := dyadicLogConstant_pos
    have := logScale_ge_one T
    positivity
  exact h.trans (mul_le_mul_of_nonneg_left hR hfac)

/-- Uniform, unconditional relaxed Vaughan bound with explicit constants. -/
theorem vaughan_bound : VaughanBound vaughanConstant 6 := by
  intro T Q hT hQT
  have hT1 : 1 ≤ T := by omega
  have hC0 : 0 ≤ dyadicLogConstant := dyadicLogConstant_pos.le
  have hL0 : 0 ≤ logScale T := by have := logScale_ge_one T; positivity
  have hR0 : 0 ≤ reducedShape T Q := reducedShape_nonneg T Q
  have hshape := reducedShape_le_vaughanShape T Q
  have hfac : 0 ≤ vaughanConstant * logScale T ^ 6 := by
    exact mul_nonneg vaughanConstant_pos.le (pow_nonneg hL0 _)
  by_cases hQ : Q = 0
  · subst Q
    have hzero : prefixSum (vaughanTerm T) 0 = 0 := by simp [prefixSum, vaughanTerm]
    rw [hzero]
    exact mul_nonneg hfac (vaughanShape_nonneg T 0)
  · have hQp : 0 < Q := Nat.pos_of_ne_zero hQ
    have hRbound : prefixSum (vaughanTerm T) Q ≤
        vaughanConstant * logScale T ^ 6 * reducedShape T Q := by
      by_cases hsmall : Q ^ 2 ≤ T
      · have h := vaughan_mean_small_moduli T Q hT1 hQp hQT hsmall
        have hcoef : 10 + 11 * dyadicLogConstant ≤ vaughanConstant := by
          unfold vaughanConstant
          linarith
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hL0 _)) hR0)
      · have hlarge : T ≤ Q ^ 2 := by omega
        have h := vaughan_mean_large_moduli T Q hT1 hQp hQT hlarge
        have hcoef : 5 * dyadicLogConstant ≤ vaughanConstant := by
          unfold vaughanConstant
          linarith
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hL0 _)) hR0)
    exact hRbound.trans (mul_le_mul_of_nonneg_left hshape hfac)

/-- **Unconditional Vaughan primitive maximal mean.**  This proves the
formerly isolated `VaughanPrimitiveMaximalMean` proposition; no
Siegel–Walfisz or Bombieri–Vinogradov hypothesis is used. -/
theorem vaughanPrimitiveMaximalMean : VaughanPrimitiveMaximalMean := by
  exact ⟨vaughanConstant, 6, vaughanConstant_pos.le, vaughan_bound⟩

#print axioms short_three_means_le
#print axioms vaughan_mean_small_moduli
#print axioms vaughan_mean_large_moduli
#print axioms vaughan_bound
#print axioms vaughanPrimitiveMaximalMean

end GPY.VaughanMean
