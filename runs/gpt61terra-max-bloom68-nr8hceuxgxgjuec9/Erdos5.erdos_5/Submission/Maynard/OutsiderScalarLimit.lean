import Submission.Maynard.OutsiderLocalBound
import Submission.Maynard.PrimeEffectiveDifference
import Submission.Maynard.WheelHarmonicRelative

/-!
# Wheel-density normalization of the outside local bound

The scalar `B` sum appearing in the pointwise outside local-form bound is at
most a constant times `(φ(W)/W) log R` for the explicit growing wheel and
fixed-power sieve level.  This file also bounds the remaining scalar edge
factors by a dimension-only constant.  The result is a uniform pointwise
local-form estimate; averaging the distance factor is still separate.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.OutsiderScalarLimit

open Maynard.CoefficientSupport Maynard.CollisionBudget Maynard.TotientWeights
open Maynard.PrimeBWeights Maynard.PrimeEffectiveDifference
open Maynard.WheelHarmonicRelative Maynard.WheelRatio Maynard.GrowingWheel
open Maynard.OutsiderTransformBound Maynard.OutsiderLocalBound Maynard.OutsiderLocal
open Maynard.CollisionKernel GPY.Bridge GPY.ScaleBounds GPY.DivisorSquareTail

/-- The `B` sum is controlled by the wheel-restricted reciprocal-totient
sum plus a convergent large-edge convolution tail. -/
theorem BSum_le_harmonic_add_tail {W D R : ℕ} (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) :
    BSum W R ≤ harmonicSum W R + edgeTail W D R * harmonicSum 1 R := by
  have hpoint (n : ℕ) : BWeight W n ≤
      harmonicWeight W n + (edgeTailAF W D * sfHarmonicAF) n :=
    BWeight_le_harmonic_add_edgeTail hD hW
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 R,
        (harmonicWeight W n + (edgeTailAF W D * sfHarmonicAF) n) := by
      unfold BSum
      exact Finset.sum_le_sum (fun n hn => hpoint n)
    _ = harmonicSum W R + ∑ n ∈ Finset.Icc 1 R,
        (edgeTailAF W D * sfHarmonicAF) n := by
      rw [Finset.sum_add_distrib]
      rfl
    _ ≤ _ := add_le_add_right (sum_edgeTail_convolution_le W D R) _

/-- Along the existing growing wheel and any fixed-power level, the scalar
`B` sum is at most three times its natural wheel-density logarithmic scale. -/
theorem eventually_BSum_le_density_log (δ : ℝ) (hδ : δ < 1 / 4) :
    ∀ᶠ X : ℕ in atTop,
      BSum (wheel X) (level δ X) ≤
        3 * (((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X) := by
  let C : ℝ := Real.sqrt (∑' n : ℕ, squareWeight 16 n) * (∑' n : ℕ, squareWeight 2 n)
  have hr : Tendsto (fun X : ℕ => C *
      (((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using (tendsto_wheel_ratio_pow_mul_sqrt_inv 1).const_mul C
  have hsmall := hr.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have herror := tendsto_wheel_harmonic_relative_error δ hδ (level δ)
    (Filter.Eventually.of_forall fun X => le_rfl)
  have herrsmall := herror.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hsmall, herrsmall, tendsto_wheelDepth.eventually_ge_atTop 1] with X hsmallX herrX hD
  let W := wheel X
  let D := wheelDepth X
  let R := level δ X
  let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
  let L := logScale R
  have hW : 0 < W := (wheel_properties X).1
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hφ : (0 : ℝ) < W.totient := by exact_mod_cast (Nat.totient_pos.mpr hW)
  have hρ : 0 < ρ := div_pos hφ hWr
  have hL : 0 < L := by dsimp [L]; have := logScale_ge_one R; linarith
  have hden : 0 < ρ * L := mul_pos hρ hL
  have hWcontains : ContainsSmallPrimes W D := primorial_contains_small_primes D
  have hbase := BSum_le_harmonic_add_tail hD hWcontains (R := R)
  have htail := edgeTail_le_sqrt (W := W) (R := R) hD
  have hharm := harmonicSum_le_constant_logScale 1 R
  have htail0 := edgeTail_nonneg W D R
  have hharm0 := harmonicSum_nonneg 1 R
  have htailbound : edgeTail W D R * harmonicSum 1 R ≤
      C * L * Real.sqrt (1 / (D : ℝ)) := by
    calc
      _ ≤ (Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ))) *
          ((∑' n : ℕ, squareWeight 2 n) * L) := by gcongr
      _ = _ := by dsimp [C]; ring
  change C * (((W : ℝ) / (W.totient : ℝ)) * Real.sqrt (1 / (D : ℝ))) < 1 at hsmallX
  have htailrel : C * L * Real.sqrt (1 / (D : ℝ)) < ρ * L := by
    have hident : (C * L * Real.sqrt (1 / (D : ℝ))) / (ρ * L) =
        C * (((W : ℝ) / (W.totient : ℝ)) * Real.sqrt (1 / (D : ℝ))) := by
      dsimp [ρ]
      field_simp
    exact (div_lt_one hden).mp (by rw [hident]; exact hsmallX)
  change (harmonicSum W R - ρ * Real.log (R : ℝ)) / (ρ * L) < 1 at herrX
  have hharmrel : harmonicSum W R < ρ * Real.log (R : ℝ) + ρ * L := by
    have := (div_lt_one hden).mp herrX
    linarith
  have hlogle : Real.log (R : ℝ) ≤ L := by dsimp [L, logScale]; linarith
  have hρlog := mul_le_mul_of_nonneg_left hlogle hρ.le
  apply le_of_lt
  change BSum W R < 3 * ρ * L
  calc
    _ ≤ harmonicSum W R + edgeTail W D R * harmonicSum 1 R := hbase
    _ < (ρ * Real.log (R : ℝ) + ρ * L) + ρ * L :=
      add_lt_add hharmrel (htailbound.trans_lt htailrel)
    _ ≤ 3 * ρ * L := by linarith

/-- A finite, explicit constant depending only on the dimension. -/
noncomputable def outsideLocalConstant (k : ℕ) : ℝ :=
  (∑' n : ℕ, squareWeight 4 n) ^ (2 * k) * (3 : ℝ) ^ k *
    (1 + (Fintype.card (Edge k) : ℝ) * Real.sqrt (∑' n : ℕ, squareWeight 256 n) *
      (∑' n : ℕ, squareWeight 16 n) ^ (Fintype.card (Edge k) - 1))

theorem outsideLocalConstant_nonneg (k : ℕ) : 0 ≤ outsideLocalConstant k := by
  unfold outsideLocalConstant
  have h4 : 0 ≤ ∑' n : ℕ, squareWeight 4 n := tsum_nonneg (squareWeight_nonneg 4)
  have h16 : 0 ≤ ∑' n : ℕ, squareWeight 16 n := tsum_nonneg (squareWeight_nonneg 16)
  positivity

/-- Uniform normalized pointwise upper bound for the outside local form.
The dimension and profile are fixed, while the moving tuple, outsider shift,
and bounded `y` values are arbitrary. -/
theorem eventually_outsiderLocalForm_le {k : ℕ} (δ : ℝ) (hδ : δ < 1 / 4) :
    ∀ᶠ X : ℕ in atTop, ∀ (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ),
      Y ⊆ validVectors k (level δ X) (wheel X) → (∀ r ∈ Y, |y r| ≤ 1) →
      ∀ (h : Fin k → ℕ) (s : ℕ),
      outsiderLocalForm (validVectors k (level δ X) (wheel X)) (coefficient Y y) h s ≤
        outsideLocalConstant k *
          ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)) ^ k *
          distanceBudget (wheel X) (level δ X) h s ^ 2 := by
  have hB := eventually_BSum_le_density_log δ hδ
  have hR := (GPY.LocalUniformInput.tendsto_level_atTop δ hδ).eventually_ge_atTop 1
  filter_upwards [hB, hR, tendsto_wheelDepth.eventually_ge_atTop 1] with X hBX hRX hDX
  intro Y y hY hy h s
  let W := wheel X
  let D := wheelDepth X
  let R := level δ X
  let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
  let L := logScale R
  let C4 : ℝ := ∑' n : ℕ, squareWeight 4 n
  let C16 : ℝ := ∑' n : ℕ, squareWeight 16 n
  let C256 : ℝ := Real.sqrt (∑' n : ℕ, squareWeight 256 n)
  let B := distanceBudget W R h s
  let E : ℝ := Fintype.card (Edge k)
  let T : ℝ := 1 + E * C256 * C16 ^ (Fintype.card (Edge k) - 1)
  have hC4 : 0 ≤ C4 := tsum_nonneg (squareWeight_nonneg 4)
  have hC16 : 0 ≤ C16 := tsum_nonneg (squareWeight_nonneg 16)
  have hC256 : 0 ≤ C256 := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := distanceBudget_nonneg W R h s
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hL0 : 0 ≤ L := by dsimp [L]; have := logScale_ge_one R; linarith
  have hE : 0 ≤ E := Nat.cast_nonneg _
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hW : ContainsSmallPrimes W D := primorial_contains_small_primes D
  have hbase := outsiderLocalForm_le_distance_budget hRX Y y hY hy hW h s
  have hedge := edgeSum_le_constant W R
  have hedge0 := edgeSum_nonneg W R
  have hBs := BSquareSum_le_constant W R
  have hBs0 := BSquareSum_nonneg W R
  have hBt := BSquareTail_le_sqrt (W := W) (R := R) hDX
  have hBt0 := BSquareTail_nonneg W D R
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hDX
  have hsqrt : Real.sqrt (1 / (D : ℝ)) ≤ 1 := by
    have hdiv : 1 / (D : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hD1
    simpa using Real.sqrt_le_sqrt hdiv
  have hBt' : BSquareTail W D R ≤ C256 := by
    calc
      _ ≤ C256 * Real.sqrt (1 / (D : ℝ)) := hBt
      _ ≤ C256 * 1 := mul_le_mul_of_nonneg_left hsqrt hC256
      _ = _ := mul_one _
  have hTbound : 1 + E * BSquareTail W D R * BSquareSum W R ^ (Fintype.card (Edge k) - 1) ≤ T := by
    dsimp [T]
    gcongr
  have hT0 : 0 ≤ 1 + E * BSquareTail W D R * BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by positivity
  have hbx : BSum W R ≤ 3 * ρ * L := hBX
  calc
    _ ≤ (edgeSum W R ^ k * B) ^ 2 * BSum W R ^ k *
        (1 + E * BSquareTail W D R * BSquareSum W R ^ (Fintype.card (Edge k) - 1)) := hbase
    _ ≤ (C4 ^ k * B) ^ 2 * (3 * ρ * L) ^ k * T := by
      gcongr
      all_goals first | exact BSum_nonneg W R | exact pow_nonneg (BSum_nonneg W R) _ | positivity
    _ = _ := by
      dsimp [outsideLocalConstant, C4, C16, C256, T, E, B, ρ, L, W, R, D]
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul]
      ring

#print axioms BSum_le_harmonic_add_tail
#print axioms eventually_BSum_le_density_log
#print axioms outsideLocalConstant_nonneg
#print axioms eventually_outsiderLocalForm_le

end Maynard.OutsiderScalarLimit
