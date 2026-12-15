import Submission.GPY.VaughanLongCoefficients
import Submission.GPY.VaughanShortMean

/-!
# Quantitative bounds for one dyadic Vaughan block

The explicit logarithmic losses in the maximal product-cutoff sieve are
bounded uniformly on a dyadic block.  Given elementary coefficient-energy
bounds, one obtains a concrete large-sieve estimate with a fifth power of
`1+log T`.  No Vaughan mean theorem or prime-distribution hypothesis is
used.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 2000000

namespace GPY.VaughanDyadicBounds

open GPY.ScaleBounds GPY.CharacterConvolution GPY.VaughanTypeI
open GPY.VaughanLongCoefficients GPY.BilinearLargeSieve GPY.MaximalBilinearSieve
open GPY.DyadicLargeSieve GPY.LogProductEncoding

/-- The large-sieve constant is bounded by `8(1+log T)(M+Q²)` when
`Q ≤ T`. -/
theorem sieveConstant_le_uniform (T Q M : ℕ) (hQT : Q ≤ T) :
    sieveConstant Q M ≤ 8 * logScale T * ((M : ℝ) + (Q : ℝ) ^ 2) := by
  let L := logScale T
  have hL : 1 ≤ L := logScale_ge_one T
  have hQlog : logScale Q ≤ L := logScale_mono hQT
  have hlog : 1 + Real.log ((Q : ℝ) ^ 2) ≤ 2 * L := by
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    dsimp [logScale] at hQlog
    linarith
  have hQ2 : 0 ≤ (Q : ℝ) ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hlog hQ2
  unfold sieveConstant
  rw [Nat.cast_pow]
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  dsimp [L] at *
  nlinarith

/-- Every dyadic index through `log₂ T` starts at most at `T`. -/
theorem dyadic_start_le (T j : ℕ) (hT : 0 < T) (hj : j ≤ Nat.log 2 T) :
    2 ^ j ≤ T := by
  exact (Nat.le_log_iff_pow_le (by norm_num : 1 < 2) hT.ne').mp hj

/-- The product box used for one dyadic block has size at most `4T`. -/
theorem dyadic_productBox_le (T j : ℕ) (hT : 0 < T) (hj : j ≤ Nat.log 2 T) :
    productBox (2 ^ j) (T / (2 ^ j)) (2 ^ j) 1 ≤ 4 * T := by
  let M := 2 ^ j
  have hMT : M ≤ T := dyadic_start_le T j hT hj
  have hdiv : M * (T / M) ≤ T := by
    simpa [mul_comm] using Nat.div_mul_le_self T M
  change productBox M (T / M) M 1 ≤ 4 * T
  unfold productBox
  calc
    _ = 2 * M + 2 * (M * (T / M)) := by ring
    _ ≤ _ := by omega

/-- The finite Fourier period is polynomial in the endpoint. -/
theorem period_le_polynomial (T Z : ℕ) (hZ : Z ≤ 4 * T) :
    period Z ≤ 100 * (T + 1) ^ 2 := by
  have hbase : Z + 1 ≤ 4 * (T + 1) := by omega
  have hsq : (Z + 1) ^ 2 ≤ (4 * (T + 1)) ^ 2 := Nat.pow_le_pow_left hbase 2
  have htpos : 0 < (T + 1) ^ 2 := by positivity
  have htone : 1 ≤ (T + 1) ^ 2 := by omega
  unfold period resolution
  nlinarith

/-- The logarithmic scale of the finite Fourier period is at most a fixed
multiple of the logarithmic scale of the endpoint. -/
theorem period_logScale_le (T Z : ℕ) (hT : 1 ≤ T) (hZ : Z ≤ 4 * T) :
    logScale (period Z) ≤ 104 * logScale T := by
  let L := logScale T
  have hL : 1 ≤ L := logScale_ge_one T
  have hper := period_le_polynomial T Z hZ
  have hmono := logScale_mono hper
  have hlog100 : Real.log (100 : ℝ) ≤ 99 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 100 by norm_num)
    linarith
  have hsucc : T + 1 ≤ 2 * T := by omega
  have hlogs : Real.log (((T + 1 : ℕ) : ℝ)) ≤ 2 * L := by
    exact (log_nat_le_logScale hsucc).trans (logScale_two_mul_le T)
  have hT0 : ((T + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrewrite : Real.log (((100 * (T + 1) ^ 2 : ℕ) : ℝ)) =
      Real.log (100 : ℝ) + 2 * Real.log (((T + 1 : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (pow_ne_zero _ hT0), Real.log_pow]
    norm_num
  change 1 + Real.log (period Z : ℝ) ≤
    1 + Real.log (((100 * (T + 1) ^ 2 : ℕ) : ℝ)) at hmono
  rw [hrewrite] at hmono
  change 1 + Real.log (period Z : ℝ) ≤ 104 * L
  linarith

/-- The logarithmic Fourier factor is uniformly bounded on dyadic blocks. -/
theorem dyadic_fourierFactor_le (T j : ℕ) (hT : 1 ≤ T) (hj : j ≤ Nat.log 2 T) :
    1 + 2 * (1 + Real.log (period (productBox (2 ^ j) (T / (2 ^ j)) (2 ^ j) 1) : ℝ)) ≤
      209 * logScale T := by
  have hZ := dyadic_productBox_le T j (by omega) hj
  have h := period_logScale_le T _ hT hZ
  have hL := logScale_ge_one T
  change 1 + Real.log (period (productBox (2 ^ j) (T / (2 ^ j)) (2 ^ j) 1) : ℝ) ≤
    104 * logScale T at h
  linarith

/-- A square-root energy bound for either factor in the bilinear sieve. -/
theorem sqrt_sieve_energy_le (T Q N : ℕ) (hQT : Q ≤ T) (E : ℝ)
    (hE0 : 0 ≤ E) (hE : E ≤ 4 * (N : ℝ) * logScale T ^ 3) :
    Real.sqrt (sieveConstant Q N * E) ≤
      8 * logScale T ^ 2 * Real.sqrt (((N : ℝ) + (Q : ℝ) ^ 2) * (N : ℝ)) := by
  let L := logScale T
  let X : ℝ := ((N : ℝ) + (Q : ℝ) ^ 2) * (N : ℝ)
  have hL : 1 ≤ L := logScale_ge_one T
  have hL0 : 0 ≤ L := by linarith
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hsieve := sieveConstant_le_uniform T Q N hQT
  have hsieve0 : 0 ≤ 8 * L * ((N : ℝ) + (Q : ℝ) ^ 2) := by positivity
  have hprod : sieveConstant Q N * E ≤
      (8 * L * ((N : ℝ) + (Q : ℝ) ^ 2)) * (4 * (N : ℝ) * L ^ 3) :=
    mul_le_mul hsieve hE hE0 hsieve0
  have hcomp : (8 * L * ((N : ℝ) + (Q : ℝ) ^ 2)) * (4 * (N : ℝ) * L ^ 3) ≤
      (8 * L ^ 2) ^ 2 * X := by
    calc
      _ = 32 * L ^ 4 * X := by dsimp [X]; ring
      _ ≤ 64 * L ^ 4 * X := by nlinarith [mul_nonneg (pow_nonneg hL0 4) hX]
      _ = _ := by ring
  have hroot := Real.sqrt_le_sqrt (hprod.trans hcomp)
  have h8 : 0 ≤ 8 * L ^ 2 := by positivity
  calc
    _ ≤ Real.sqrt ((8 * L ^ 2) ^ 2 * X) := hroot
    _ = 8 * L ^ 2 * Real.sqrt X := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h8]

/-- A single dyadic maximal block satisfies a concrete energy estimate. -/
theorem dyadicMean_le_energy_shape (T Q j : ℕ) (hT : 1 ≤ T) (hQ : 0 < Q)
    (hQT : Q ≤ T) (hj : j ≤ Nat.log 2 T) (f g : ArithmeticFunction ℝ)
    (hf : ∀ n, |f n| ≤ logScale n)
    (hg : (∑ i : Fin (T / (2 ^ j)), ‖(g (1 + i.val) : ℂ)‖ ^ 2) ≤
      (T / (2 ^ j) : ℕ) * logScale T ^ 3) :
    dyadicMean T Q j f g ≤
      13376 * logScale T ^ 5 *
        (Real.sqrt ((((2 ^ j : ℕ) : ℝ) + (Q : ℝ) ^ 2) * ((2 ^ j : ℕ) : ℝ)) *
         Real.sqrt (((((T / (2 ^ j) : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
           ((T / (2 ^ j) : ℕ) : ℝ)))) := by
  let M := 2 ^ j
  let N := T / M
  let L := logScale T
  let EA : ℝ := ∑ i : Fin M, ‖(f (M + i.val) : ℂ)‖ ^ 2
  let EB : ℝ := ∑ i : Fin N, ‖(g (1 + i.val) : ℂ)‖ ^ 2
  have hMT : M ≤ T := dyadic_start_le T j (by omega) hj
  have hL1 : 1 ≤ L := logScale_ge_one T
  have hL0 : 0 ≤ L := by linarith
  have hA0 : 0 ≤ EA := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hB0 : 0 ≤ EB := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hA : EA ≤ 4 * (M : ℝ) * L ^ 3 := by
    have h := left_dyadic_energy_le T M hMT f hf
    change EA ≤ (M : ℝ) * (2 * L) ^ 2 at h
    have hpow : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
    have hmul := mul_le_mul_of_nonneg_left hpow (show 0 ≤ 4 * (M : ℝ) by positivity)
    nlinarith
  have hB : EB ≤ 4 * (N : ℝ) * L ^ 3 := by
    change EB ≤ (N : ℝ) * L ^ 3 at hg
    have hpos : 0 ≤ (N : ℝ) * L ^ 3 := by positivity
    linarith
  have hsA := sqrt_sieve_energy_le T Q M hQT EA hA0 hA
  have hsB := sqrt_sieve_energy_le T Q N hQT EB hB0 hB
  have hfactor := dyadic_fourierFactor_le T j hT hj
  have hfactor0 : 0 ≤ 1 + 2 * (1 + Real.log (period (productBox M N M 1) : ℝ)) := by
    have hlog := Real.log_natCast_nonneg (period (productBox M N M 1))
    linarith
  have hleft0 : 0 ≤ 8 * L ^ 2 * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ)) := by positivity
  have hroots := mul_le_mul hsA hsB (Real.sqrt_nonneg _) hleft0
  have h := dyadicMean_le_sieve T Q j hQ f g
  change dyadicMean T Q j f g ≤
    (1 + 2 * (1 + Real.log (period (productBox M N M 1) : ℝ))) *
      (Real.sqrt (sieveConstant Q M * EA) * Real.sqrt (sieveConstant Q N * EB)) at h
  calc
    _ ≤ (1 + 2 * (1 + Real.log (period (productBox M N M 1) : ℝ))) *
      (Real.sqrt (sieveConstant Q M * EA) * Real.sqrt (sieveConstant Q N * EB)) := h
    _ ≤ (209 * L) *
      ((8 * L ^ 2 * Real.sqrt (((M : ℝ) + (Q : ℝ) ^ 2) * (M : ℝ))) *
       (8 * L ^ 2 * Real.sqrt (((N : ℝ) + (Q : ℝ) ^ 2) * (N : ℝ)))) := by
      apply mul_le_mul hfactor hroots
      · positivity
      · positivity
    _ = _ := by dsimp [L, M, N]; ring

#print axioms sieveConstant_le_uniform
#print axioms dyadic_productBox_le
#print axioms period_le_polynomial
#print axioms period_logScale_le
#print axioms sqrt_sieve_energy_le
#print axioms dyadicMean_le_energy_shape

end GPY.VaughanDyadicBounds
