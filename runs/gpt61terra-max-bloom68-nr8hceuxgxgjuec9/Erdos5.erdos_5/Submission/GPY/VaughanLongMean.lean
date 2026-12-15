import Submission.GPY.VaughanBlockShape

/-!
# Long Vaughan means from the maximal large sieve

The dyadic support conditions, coefficient energies, and maximal bilinear
large sieve combine to give unconditional estimates for both long pieces of
Vaughan's identity.  The parameter-dependent expressions have not yet
been optimized into the final Vaughan mean shape.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.zeta

set_option maxHeartbeats 2000000

namespace GPY.VaughanLongMean

open GPY.ScaleBounds GPY.BVViaPrimitive GPY.CharacterConvolution
open GPY.VaughanIdentity GPY.VaughanTypeI GPY.VaughanLongCoefficients
open GPY.VaughanFinite GPY.VaughanDyadicBounds GPY.VaughanBlockShape
open GPY.DyadicLargeSieve

/-- A fixed constant for the logarithmic number of dyadic blocks. -/
noncomputable def dyadicLogConstant : ℝ := 13376 * (1 + (Real.log 2)⁻¹)

theorem dyadicLogConstant_pos : 0 < dyadicLogConstant := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold dyadicLogConstant
  positivity

/-- The parameter-dependent expression appearing in the long-block sum. -/
noncomputable def longBlockShape (T Q U D : ℕ) : ℝ :=
  (T : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) +
    (Q : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (D : ℝ)) +
    2 * (Q : ℝ) * (T : ℝ) / Real.sqrt (U : ℝ)

theorem longBlockShape_nonneg (T Q U D : ℕ) : 0 ≤ longBlockShape T Q U D := by
  unfold longBlockShape
  positivity

/-- The number of dyadic blocks is bounded by a constant times `1+log T`. -/
theorem dyadic_count_le (T : ℕ) :
    ((Finset.Icc 0 (Nat.log 2 T)).card : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * logScale T := by
  have hlog := natLog_two_le_logScale T
  have hL := logScale_ge_one T
  have heq : (Finset.Icc 0 (Nat.log 2 T)).card = Nat.log 2 T + 1 := by simp
  rw [heq, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- Generic dyadic long-convolution estimate.  The upper-support condition
is stated directly as block vanishing, so it can come either from the left
coefficient or from the product cutoff and the right coefficient. -/
theorem long_convolution_mean_le (T Q U D : ℕ) (hT : 1 ≤ T) (hQ : 0 < Q)
    (hQT : Q ≤ T) (hU : 0 < U) (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, |f n| ≤ logScale n)
    (hfsmall : ∀ n, n < U → f n = 0)
    (hg : ∀ N ≤ T, (∑ i : Fin N, ‖(g (1 + i.val) : ℂ)‖ ^ 2) ≤
      (N : ℝ) * logScale T ^ 3)
    (hlarge : ∀ j, D < 2 ^ j → dyadicMean T Q j f g = 0) :
    arithmeticMean T Q (f * g) ≤
      dyadicLogConstant * logScale T ^ 6 * longBlockShape T Q U D := by
  classical
  let L := logScale T
  let B := longBlockShape T Q U D
  let K : ℝ := 13376 * L ^ 5 * B
  have hL : 1 ≤ L := logScale_ge_one T
  have hL0 : 0 ≤ L := by linarith
  have hB : 0 ≤ B := longBlockShape_nonneg T Q U D
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (j : ℕ) (hj : j ∈ Finset.Icc 0 (Nat.log 2 T)) :
      dyadicMean T Q j f g ≤ K := by
    have hj' := (Finset.mem_Icc.mp hj).2
    by_cases hsmall : 2 * 2 ^ j ≤ U
    · rw [dyadicMean_eq_zero_of_small_left T Q j U f g hsmall hfsmall]
      exact hK
    by_cases hbig : D < 2 ^ j
    · rw [hlarge j hbig]
      exact hK
    have hMD : 2 ^ j ≤ D := Nat.le_of_not_gt hbig
    have hUM : U ≤ 2 * 2 ^ j := by omega
    have hMN : (2 ^ j) * (T / (2 ^ j)) ≤ T := Nat.mul_div_le T (2 ^ j)
    have hNT : T / (2 ^ j) ≤ T := Nat.div_le_self _ _
    have henergy := dyadicMean_le_energy_shape T Q j hT hQ hQT hj' f g hf
      (hg (T / (2 ^ j)) hNT)
    have hshape := two_sqrt_shape_le (T : ℝ) (Q : ℝ) (U : ℝ) (D : ℝ)
      ((2 ^ j : ℕ) : ℝ) ((T / (2 ^ j) : ℕ) : ℝ)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hU)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hMN) (by exact_mod_cast hMD) (by exact_mod_cast hUM)
    have hfactor : 0 ≤ 13376 * L ^ 5 := by positivity
    change dyadicMean T Q j f g ≤ 13376 * L ^ 5 * _ at henergy
    change _ ≤ B at hshape
    exact henergy.trans (mul_le_mul_of_nonneg_left hshape hfactor)
  have hsplit := arithmeticMean_convolution_le_dyadic T Q f g
  have hcount := dyadic_count_le T
  calc
    _ ≤ ∑ j ∈ Finset.Icc 0 (Nat.log 2 T), dyadicMean T Q j f g := hsplit
    _ ≤ ∑ _j ∈ Finset.Icc 0 (Nat.log 2 T), K := Finset.sum_le_sum hpoint
    _ = ((Finset.Icc 0 (Nat.log 2 T)).card : ℝ) * K := by simp
    _ ≤ ((1 + (Real.log 2)⁻¹) * L) * K := mul_le_mul_of_nonneg_right hcount hK
    _ = _ := by dsimp [K, L, B, dyadicLogConstant]; ring

/-- The long part of Vaughan's third term, before parameter optimization. -/
theorem longTypeI_mean_le (T Q U V : ℕ) (hT : 1 ≤ T) (hQ : 0 < Q)
    (hQT : Q ≤ T) (hU : 0 < U) :
    arithmeticMean T Q (longTypeI U V) ≤
      dyadicLogConstant * logScale T ^ 6 * longBlockShape T Q U (U * V) := by
  unfold longTypeI
  apply long_convolution_mean_le T Q U (U * V) hT hQ hQT hU
  · intro n
    exact (abs_longTypeICoefficient_le_log U V n).trans (log_nat_le_logScale le_rfl)
  · intro n hn
    rw [longTypeICoefficient_apply]
    simp [not_lt_of_ge hn.le]
  · intro N hNT
    exact right_zeta_energy_le T N hNT
  · intro j hj
    apply dyadicMean_eq_zero_of_large_left T Q j (U * V) _ _ hj
    intro n hn
    exact longTypeICoefficient_eq_zero_of_mul_lt U V n hn

/-- The long Type-II Vaughan term, before parameter optimization.  The
upper block cutoff `T/(V+1)` comes from the support of the right coefficient
and the actual `mn ≤ y` condition. -/
theorem term4_mean_le (T Q U V : ℕ) (hT : 1 ≤ T) (hQ : 0 < Q)
    (hQT : Q ≤ T) (hU : 0 < U) (hV : 1 ≤ V) :
    arithmeticMean T Q (term4 U V) ≤
      dyadicLogConstant * logScale T ^ 6 * longBlockShape T Q U (T / (V + 1)) := by
  rw [term4_eq_long_convolution, arithmeticMean_neg]
  apply long_convolution_mean_le T Q U (T / (V + 1)) hT hQ hQT hU
  · intro n
    exact (abs_longVonMangoldt_le_log U n).trans (log_nat_le_logScale le_rfl)
  · intro n hn
    exact longVonMangoldt_eq_zero_of_le U n hn.le
  · intro N hNT
    exact right_longMobius_energy_le T N V hNT hV
  · intro j hj
    apply dyadicMean_eq_zero_of_small_right T Q j V _ _
      (div_le_threshold_of_block_large T j V hj)
    intro n hn
    exact longMobius_eq_zero_of_le V n hV hn

/-- For large moduli, the same dyadic large sieve applies directly to
`1 * Λ` without Vaughan splitting. -/
theorem vonMangoldt_mean_large_moduli (T Q : ℕ) (hT : 1 ≤ T) (hQ : 0 < Q)
    (hQT : Q ≤ T) (hlarge : T ≤ Q ^ 2) :
    arithmeticMean T Q Λ ≤
      5 * dyadicLogConstant * logScale T ^ 6 * ((Q : ℝ) ^ 2 * Real.sqrt (T : ℝ)) := by
  have hunit : ∀ n, |(1 : ArithmeticFunction ℝ) n| ≤ logScale n := by
    intro n
    by_cases hn : n = 1
    · subst n
      simp [ArithmeticFunction.one_apply, logScale]
    · rw [ArithmeticFunction.one_apply_ne hn]
      have h := logScale_ge_one n
      simp only [abs_zero]
      linarith
  have hsmall : ∀ n, n < 1 → (1 : ArithmeticFunction ℝ) n = 0 := by
    intro n hn
    have hn0 : n = 0 := by omega
    subst n
    simp
  have hvanish : ∀ j, 1 < 2 ^ j →
      dyadicMean T Q j (1 : ArithmeticFunction ℝ) Λ = 0 := by
    intro j hj
    apply dyadicMean_eq_zero_of_large_left T Q j 1 _ _ hj
    intro n hn
    exact ArithmeticFunction.one_apply_ne (by omega)
  have h := long_convolution_mean_le T Q 1 1 hT hQ hQT (by norm_num)
    (1 : ArithmeticFunction ℝ) Λ hunit hsmall
    (fun N hNT => right_vonMangoldt_energy_le T N hNT) hvanish
  simp only [one_mul] at h
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQQ : (T : ℝ) ≤ (Q : ℝ) ^ 2 := by exact_mod_cast hlarge
  have hroot1 : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
    apply Real.le_sqrt (by norm_num) (Nat.cast_nonneg T) |>.2
    nlinarith
  have hrootQ : Real.sqrt (T : ℝ) ≤ (Q : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hQQ⟩
  have hroot0 := Real.sqrt_nonneg (T : ℝ)
  have hsquare := Real.sq_sqrt (Nat.cast_nonneg T)
  have hA : (T : ℝ) ≤ (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
    nlinarith [mul_nonneg (sq_nonneg (Q : ℝ)) (sub_nonneg.mpr hroot1)]
  have hB : (Q : ℝ) * Real.sqrt (T : ℝ) ≤ (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) hroot0) (sub_nonneg.mpr hQr)]
  have hC : (Q : ℝ) * (T : ℝ) ≤ (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg Q) hroot0) (sub_nonneg.mpr hrootQ)]
  have hshape : longBlockShape T Q 1 1 ≤ 5 * ((Q : ℝ) ^ 2 * Real.sqrt (T : ℝ)) := by
    simp only [longBlockShape, Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    linarith
  have hfac : 0 ≤ dyadicLogConstant * logScale T ^ 6 := by
    have := dyadicLogConstant_pos
    have := logScale_ge_one T
    positivity
  calc
    _ ≤ dyadicLogConstant * logScale T ^ 6 * longBlockShape T Q 1 1 := h
    _ ≤ dyadicLogConstant * logScale T ^ 6 * (5 * ((Q : ℝ) ^ 2 * Real.sqrt (T : ℝ))) :=
      mul_le_mul_of_nonneg_left hshape hfac
    _ = _ := by ring

#print axioms vonMangoldt_mean_large_moduli
#print axioms dyadic_count_le
#print axioms long_convolution_mean_le
#print axioms longTypeI_mean_le
#print axioms term4_mean_le

end GPY.VaughanLongMean
