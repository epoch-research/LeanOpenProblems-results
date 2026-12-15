import Submission.Maynard.PrimeEffectiveWeight
import Submission.Maynard.WheelRatio

/-!
# Effective prime weight versus harmonic weight

For a wheel containing every prime through `D ≥ 2`, the total difference
between the effective prime-slice weight and the reciprocal-totient weight
is bounded by a squared-totient tail times one harmonic sum.  In particular,
the difference is negligible relative to the natural growing-wheel scalar
logarithmic scale.  This is an unconditional finite estimate, not yet the
full prime-slice asymptotic.
-/

open Filter Finset Set Real Classical
open scoped BigOperators Topology ArithmeticFunction.omega

namespace Maynard.PrimeEffectiveDifference

open Maynard.PrimeKernel Maynard.PrimeGWeights Maynard.PrimeBWeights
open Maynard.PrimeEffectiveWeight Maynard.CollisionBudget Maynard.TotientWeights
open Maynard.GrowingWheel Maynard.WheelRatio Maynard.RelativeErrors
open GPY.DivisorSquareTail GPY.ScaleBounds

/-- The squared-totient arithmetic function restricted to large
wheel-coprime divisors. -/
noncomputable def edgeTailAF (W D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if D < n ∧ Nat.Coprime W n then sfEdgeAF n else 0, by simp⟩

theorem edgeTailAF_apply (W D n : ℕ) :
    edgeTailAF W D n = if D < n ∧ Nat.Coprime W n then sfEdgeAF n else 0 := rfl

theorem edgeTailAF_nonneg (W D n : ℕ) : 0 ≤ edgeTailAF W D n := by
  rw [edgeTailAF_apply]
  split_ifs <;> simp [sfEdgeAF_nonneg]

/-- On squarefree wheel-coprime integers, the difference `B - 1/φ` is
exactly a convolution over divisors larger than the wheel cutoff. -/
theorem B_eq_harmonic_add_edgeTail {W D n : ℕ} (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) (hsq : Squarefree n) (hc : Nat.Coprime W n) :
    B n = 1 / (n.totient : ℝ) + (edgeTailAF W D * sfHarmonicAF) n := by
  have hn : 0 < n := Nat.pos_of_ne_zero hsq.ne_zero
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  have hrest (d : ℕ) (hd : d ∈ n.divisors.erase 1) :
      edgeTailAF W D d = sfEdgeAF d := by
    have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
    have hddvd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hddvd hn
    have hdW := Nat.Coprime.of_dvd_right hddvd hc
    have hlarge := cutoff_lt_of_coprime_nonunit hW hdpos hd1 hdW
    rw [edgeTailAF_apply, if_pos ⟨hlarge, hdW⟩]
  have htail : (edgeTailAF W D * sfHarmonicAF) n =
      ∑ d ∈ n.divisors.erase 1, sfEdgeAF d * sfHarmonicAF (n / d) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d m => edgeTailAF W D d * sfHarmonicAF m)]
    rw [← Finset.sum_erase_add n.divisors
      (fun d => edgeTailAF W D d * sfHarmonicAF (n / d)) h1]
    have hz : edgeTailAF W D 1 = 0 := by
      rw [edgeTailAF_apply, if_neg]
      intro h
      omega
    rw [hz, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hrest d hd]
  have hfull : (sfEdgeAF * sfHarmonicAF) n =
      1 / (n.totient : ℝ) +
        ∑ d ∈ n.divisors.erase 1, sfEdgeAF d * sfHarmonicAF (n / d) := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d m => sfEdgeAF d * sfHarmonicAF m)]
    rw [← Finset.add_sum_erase n.divisors
      (fun d => sfEdgeAF d * sfHarmonicAF (n / d)) h1]
    simp [sfEdgeAF, sfHarmonicAF, edgeWeight, harmonicWeight, hsq,
      squarefree_one, Nat.coprime_one_left, Nat.coprime_one_right]
  rw [← sfEdge_mul_sfHarmonic hsq, hfull, htail]

/-- Pointwise comparison with the nonnegative large-divisor convolution. -/
theorem BWeight_le_harmonic_add_edgeTail {W D n : ℕ} (hD : 0 < D)
    (hW : ContainsSmallPrimes W D) :
    BWeight W n ≤ harmonicWeight W n + (edgeTailAF W D * sfHarmonicAF) n := by
  have hconv0 : 0 ≤ (edgeTailAF W D * sfHarmonicAF) n := by
    rw [ArithmeticFunction.mul_apply]
    exact Finset.sum_nonneg (fun a ha => mul_nonneg (edgeTailAF_nonneg _ _ _) (sfHarmonicAF_nonneg _))
  by_cases hs : Squarefree n ∧ Nat.Coprime W n
  · change (if Squarefree n ∧ Nat.Coprime W n then B n else 0) ≤
      (if Squarefree n ∧ Nat.Coprime W n then 1 / (n.totient : ℝ) else 0) + _
    rw [if_pos hs, if_pos hs]
    exact (B_eq_harmonic_add_edgeTail hD hW hs.1 hs.2).le
  · have hB : BWeight W n = 0 := by unfold BWeight; rw [if_neg hs]
    rw [hB]
    exact add_nonneg (harmonicWeight_nonneg W n) hconv0

/-- The finite sum of the large arithmetic-function tail is exactly the
previously defined squared-totient edge tail. -/
theorem sum_edgeTailAF (W D R : ℕ) :
    (∑ n ∈ Finset.Icc 1 R, edgeTailAF W D n) = edgeTail W D R := by
  unfold edgeTail
  apply Finset.sum_congr rfl
  intro n hn
  rw [edgeTailAF_apply]
  by_cases hD : D < n <;> by_cases hsq : Squarefree n <;> by_cases hc : Nat.Coprime W n <;>
    simp [hD, hsq, hc, sfEdgeAF, edgeWeight]

/-- Summing the tail convolution costs at most one unrestricted harmonic
factor. -/
theorem sum_edgeTail_convolution_le (W D R : ℕ) :
    (∑ n ∈ Finset.Icc 1 R, (edgeTailAF W D * sfHarmonicAF) n) ≤
      edgeTail W D R * harmonicSum 1 R := by
  let A := Finset.Ioc 0 R
  have hA : A = Finset.Icc 1 R := by
    ext n
    simp only [A, Finset.mem_Ioc, Finset.mem_Icc]
    omega
  have hbox : (∑ n ∈ A, (edgeTailAF W D * sfHarmonicAF) n) ≤
      (∑ d ∈ A, edgeTailAF W D d) * (∑ m ∈ A, sfHarmonicAF m) := by
    rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ x ∈ A.product A, edgeTailAF W D x.1 * sfHarmonicAF x.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x hx hnot
        exact mul_nonneg (edgeTailAF_nonneg _ _ _) (sfHarmonicAF_nonneg _)
      _ = _ := by rw [Finset.product_eq_sprod, Finset.sum_product, ← Finset.sum_mul_sum]
  calc
    _ = ∑ n ∈ A, (edgeTailAF W D * sfHarmonicAF) n := by rw [hA]
    _ ≤ (∑ d ∈ A, edgeTailAF W D d) * (∑ m ∈ A, sfHarmonicAF m) := hbox
    _ = _ := by rw [hA, sum_edgeTailAF]; rfl

/-- The total effective-minus-harmonic discrepancy is nonnegative and
bounded by the finite large-prime tail budget. -/
theorem sum_effective_sub_harmonic_le {W D R : ℕ} (hD : 2 ≤ D)
    (hW : ContainsSmallPrimes W D) :
    0 ≤ (∑ n ∈ Finset.Icc 1 R, (effectiveWeight W n - harmonicWeight W n)) ∧
    (∑ n ∈ Finset.Icc 1 R, (effectiveWeight W n - harmonicWeight W n)) ≤
      edgeTail W D R * harmonicSum 1 R := by
  have hW2 : 2 ∣ W := hW 2 (by norm_num) hD
  constructor
  · exact Finset.sum_nonneg (fun n hn => sub_nonneg.mpr (harmonicWeight_le_effectiveWeight hW2))
  · calc
      _ ≤ ∑ n ∈ Finset.Icc 1 R, (edgeTailAF W D * sfHarmonicAF) n := by
        apply Finset.sum_le_sum
        intro n hn
        have hupper := effectiveWeight_le_BWeight W n
        have hB := BWeight_le_harmonic_add_edgeTail (show 0 < D by omega) hW (n := n)
        linarith
      _ ≤ _ := sum_edgeTail_convolution_le W D R

/-- Quantitative uniform estimate for the total scalar discrepancy. -/
theorem sum_effective_sub_harmonic_le_sqrt {W D R : ℕ} (hD : 2 ≤ D)
    (hW : ContainsSmallPrimes W D) :
    (∑ n ∈ Finset.Icc 1 R, (effectiveWeight W n - harmonicWeight W n)) ≤
      (Real.sqrt (∑' n : ℕ, squareWeight 16 n) * (∑' n : ℕ, squareWeight 2 n)) *
        logScale R * Real.sqrt (1 / (D : ℝ)) := by
  have hbase := (sum_effective_sub_harmonic_le (R := R) hD hW).2
  have hT := edgeTail_le_sqrt (W := W) (R := R) (show 0 < D by omega)
  have hH := harmonicSum_le_constant_logScale 1 R
  have hT0 := edgeTail_nonneg W D R
  have hH0 := harmonicSum_nonneg 1 R
  have hC2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have hL : 0 ≤ logScale R := le_trans (by norm_num) (logScale_ge_one R)
  calc
    _ ≤ edgeTail W D R * harmonicSum 1 R := hbase
    _ ≤ (Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ))) *
        ((∑' n : ℕ, squareWeight 2 n) * logScale R) := by gcongr
    _ = _ := by ring

/-- Relative `ℓ¹` discrepancy between the effective prime weight and the
harmonic weight tends to zero for the explicit growing wheel. -/
theorem tendsto_effective_sub_harmonic_relative (R : ℕ → ℕ) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 1 (R X),
        (effectiveWeight (wheel X) n - harmonicWeight (wheel X) n)) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (R X))) atTop (𝓝 0) := by
  let C : ℝ := Real.sqrt (∑' n : ℕ, squareWeight 16 n) * (∑' n : ℕ, squareWeight 2 n)
  have hlim : Tendsto (fun X : ℕ => C *
      (((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa only [pow_one, mul_zero] using (tendsto_wheel_ratio_pow_mul_sqrt_inv 1).const_mul C
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 2] with X hD
    have hW : ContainsSmallPrimes (wheel X) (wheelDepth X) :=
      primorial_contains_small_primes (wheelDepth X)
    exact div_nonneg (sum_effective_sub_harmonic_le (R := R X) hD hW).1 (mul_nonneg (by positivity) (by
      have := logScale_ge_one (R X); linarith))
  · filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 2] with X hD
    have hW : ContainsSmallPrimes (wheel X) (wheelDepth X) :=
      primorial_contains_small_primes (wheelDepth X)
    have hsum0 := (sum_effective_sub_harmonic_le (R := R X) hD hW).1
    have hbound := sum_effective_sub_harmonic_le_sqrt (R := R X) hD hW
    have hw : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
    have hφ : (0 : ℝ) < (wheel X).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
    have hL : 0 < logScale (R X) := by have := logScale_ge_one (R X); linarith
    have habs : |∑ n ∈ Finset.Icc 1 (R X),
        (effectiveWeight (wheel X) n - harmonicWeight (wheel X) n)| ≤
        C * logScale (R X) * Real.sqrt (1 / (wheelDepth X : ℝ)) := by
      rw [abs_of_nonneg hsum0]
      exact hbound
    have hnorm := normalize_bound 1 hL hw hφ (by simpa only [pow_one] using habs)
    simpa only [pow_one, abs_of_nonneg hsum0] using hnorm

#print axioms B_eq_harmonic_add_edgeTail
#print axioms sum_effective_sub_harmonic_le
#print axioms sum_effective_sub_harmonic_le_sqrt
#print axioms tendsto_effective_sub_harmonic_relative

end Maynard.PrimeEffectiveDifference
