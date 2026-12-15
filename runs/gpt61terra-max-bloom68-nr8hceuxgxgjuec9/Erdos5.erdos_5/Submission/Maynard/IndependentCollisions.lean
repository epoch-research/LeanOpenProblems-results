import Submission.Maynard.IndependentPairCollision
import Submission.Maynard.RelativeErrors

/-!
# Removing cross-coordinate squarefree collisions

The total independent scalar weight of vectors whose product is not
squarefree is `O_k((1+log R)^k / √D)` when the wheel contains all primes
through `D`.  A bad vector with nonzero weight has two coordinates sharing
a common divisor above `D`; summing the pair-multiple bound over such
divisors gives a convergent squared-totient tail.  The bound is uniform in
all remaining sample data.
-/

open Filter Finset Set Real Classical
open scoped BigOperators Topology ArithmeticFunction.omega

namespace Maynard.IndependentCollisions

open Maynard.CollisionKernel Maynard.CollisionBudget Maynard.TotientWeights
open Maynard.HarmonicMultiples Maynard.IndependentPairCollision Maynard.RelativeErrors
open Maynard.GrowingWheel Maynard.WheelRatio
open GPY.DivisorHarmonic GPY.DivisorSquareTail GPY.ScaleBounds

/-- Independent scalar weight on vectors with a nonsquarefree product. -/
noncomputable def badSquarefreeMass (k W R : ℕ) : ℝ :=
  ∑ u ∈ boxTuples k R,
    if Squarefree (∏ i, u i) then 0 else vectorHarmonicWeight W u

/-- Number of common divisors above the small-prime cutoff, summed over
ordered pairs of distinct coordinates. -/
noncomputable def commonDivisorCount {k : ℕ} (D R : ℕ) (u : Fin k → ℕ) : ℝ :=
  ∑ a : Edge k, ∑ d ∈ Finset.Icc 1 R,
    if D < d ∧ d ∣ u a.1.1 ∧ d ∣ u a.1.2 then 1 else 0

theorem commonDivisorCount_nonneg {k : ℕ} (D R : ℕ) (u : Fin k → ℕ) :
    0 ≤ commonDivisorCount D R u := by
  unfold commonDivisorCount
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro d hd
  split_ifs <;> norm_num

/-- Nonzero scalar weight forces each entry to be squarefree and coprime to
the wheel. -/
theorem coordinate_conditions_of_vectorWeight_ne_zero {k W : ℕ} {u : Fin k → ℕ}
    (hu : vectorHarmonicWeight W u ≠ 0) (i : Fin k) :
    Squarefree (u i) ∧ Nat.Coprime W (u i) := by
  have hi : harmonicWeight W (u i) ≠ 0 := by
    intro hz
    apply hu
    unfold vectorHarmonicWeight
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  by_contra h
  apply hi
  change (if Squarefree (u i) ∧ Nat.Coprime W (u i) then 1 / ((u i).totient : ℝ) else 0) = 0
  simp [h]

/-- If individually squarefree entries have a nonsquarefree product, two
distinct coordinates are not coprime. -/
theorem exists_nonCoprime_pair {k : ℕ} {u : Fin k → ℕ}
    (hsq : ∀ i, Squarefree (u i)) (hbad : ¬ Squarefree (∏ i, u i)) :
    ∃ i j : Fin k, i ≠ j ∧ ¬ Nat.Coprime (u i) (u j) := by
  by_contra hex
  have hc : ∀ i j : Fin k, i ≠ j → Nat.Coprime (u i) (u j) := by
    intro i j hij
    by_contra h
    exact hex ⟨i, j, hij, h⟩
  apply hbad
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i hi j hj hij
    exact Nat.coprime_iff_isRelPrime.mp (hc i j hij)
  · intro i hi
    exact hsq i

/-- Every nonzero bad vector has an ordered pair and a common divisor
larger than the wheel cutoff. -/
theorem exists_large_common_divisor {k W D R : ℕ} (hW : ContainsSmallPrimes W D)
    {u : Fin k → ℕ} (hu : u ∈ boxTuples k R)
    (hweight : vectorHarmonicWeight W u ≠ 0)
    (hbad : ¬ Squarefree (∏ i, u i)) :
    ∃ a : Edge k, ∃ d ∈ Finset.Icc 1 R,
      D < d ∧ d ∣ u a.1.1 ∧ d ∣ u a.1.2 := by
  have hcoord : ∀ i, Squarefree (u i) ∧ Nat.Coprime W (u i) :=
    fun i => coordinate_conditions_of_vectorWeight_ne_zero hweight i
  obtain ⟨i, j, hij, hnot⟩ := exists_nonCoprime_pair (fun i => (hcoord i).1) hbad
  let d := Nat.gcd (u i) (u j)
  have hui := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hui.1
  have hdi : d ∣ u i := Nat.gcd_dvd_left _ _
  have hdj : d ∣ u j := Nat.gcd_dvd_right _ _
  have hdR : d ≤ R := (Nat.le_of_dvd hui.1 hdi).trans hui.2
  have hdne : d ≠ 1 := by
    intro h
    exact hnot (Nat.coprime_iff_gcd_eq_one.mpr h)
  have hdc : Nat.Coprime W d := Nat.Coprime.of_dvd_right hdi (hcoord i).2
  have hlarge := cutoff_lt_of_coprime_nonunit hW hdpos hdne hdc
  refine ⟨⟨(i, j), hij⟩, d, Finset.mem_Icc.mpr ⟨hdpos, hdR⟩, ?_⟩
  exact ⟨hlarge, hdi, hdj⟩

theorem one_le_commonDivisorCount {k D R : ℕ} {u : Fin k → ℕ}
    (h : ∃ a : Edge k, ∃ d ∈ Finset.Icc 1 R,
      D < d ∧ d ∣ u a.1.1 ∧ d ∣ u a.1.2) : 1 ≤ commonDivisorCount D R u := by
  obtain ⟨a, d, hd, hlarge, hdi, hdj⟩ := h
  unfold commonDivisorCount
  have hd1 : (1 : ℝ) ≤ ∑ q ∈ Finset.Icc 1 R,
      if D < q ∧ q ∣ u a.1.1 ∧ q ∣ u a.1.2 then (1 : ℝ) else 0 := by
    have hsingle := Finset.single_le_sum (s := Finset.Icc 1 R)
      (f := fun q => if D < q ∧ q ∣ u a.1.1 ∧ q ∣ u a.1.2 then (1 : ℝ) else 0)
      (fun q hq => by split_ifs <;> norm_num) hd
    simpa [hlarge, hdi, hdj] using hsingle
  have ha := Finset.single_le_sum (s := (Finset.univ : Finset (Edge k)))
    (f := fun b => ∑ q ∈ Finset.Icc 1 R,
      if D < q ∧ q ∣ u b.1.1 ∧ q ∣ u b.1.2 then (1 : ℝ) else 0)
    (fun b hb => Finset.sum_nonneg (fun q hq => by split_ifs <;> norm_num)) (Finset.mem_univ a)
  exact hd1.trans ha

/-- Pointwise union bound for nonsquarefree products. -/
theorem bad_vector_le_commonDivisors {k W D R : ℕ} (hW : ContainsSmallPrimes W D)
    {u : Fin k → ℕ} (hu : u ∈ boxTuples k R) :
    (if Squarefree (∏ i, u i) then 0 else vectorHarmonicWeight W u) ≤
      vectorHarmonicWeight W u * commonDivisorCount D R u := by
  by_cases hs : Squarefree (∏ i, u i)
  · simp only [hs, if_true]
    exact mul_nonneg (vectorHarmonicWeight_nonneg W u) (commonDivisorCount_nonneg D R u)
  · simp only [hs, if_false]
    by_cases hw : vectorHarmonicWeight W u = 0
    · simp [hw]
    · have hc := one_le_commonDivisorCount (exists_large_common_divisor hW hu hw hs)
      nlinarith [vectorHarmonicWeight_nonneg W u]

/-- The weighted common-divisor count factors into pair-multiple sums. -/
theorem sum_commonDivisorCount {k W D R : ℕ} :
    (∑ u ∈ boxTuples k R, vectorHarmonicWeight W u * commonDivisorCount D R u) =
      ∑ a : Edge k, ∑ d ∈ Finset.Icc 1 R,
        if D < d then pairMultipleMass W R d a.1.1 a.1.2 else 0 := by
  unfold commonDivisorCount
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  by_cases hD : D < d
  · simp only [hD, true_and, if_true]
    unfold pairMultipleMass
    apply Finset.sum_congr rfl
    intro u hu
    by_cases h : d ∣ u a.1.1 ∧ d ∣ u a.1.2 <;> simp [h]
  · simp only [hD, false_and, if_false, mul_zero, Finset.sum_const_zero]

/-- Finite bound for all cross-coordinate squarefree failures. -/
theorem badSquarefreeMass_le_budget {k W D R : ℕ} (hW : ContainsSmallPrimes W D) :
    badSquarefreeMass k W R ≤
      (Fintype.card (Edge k) : ℝ) * edgeTail W D R * harmonicSum W R ^ k := by
  have hpoint : badSquarefreeMass k W R ≤
      ∑ u ∈ boxTuples k R, vectorHarmonicWeight W u * commonDivisorCount D R u := by
    unfold badSquarefreeMass
    exact Finset.sum_le_sum (fun u hu => bad_vector_le_commonDivisors hW hu)
  rw [sum_commonDivisorCount] at hpoint
  have hfactor : (∑ a : Edge k, ∑ d ∈ Finset.Icc 1 R,
      if D < d then pairMultipleMass W R d a.1.1 a.1.2 else 0) ≤
      ∑ _a : Edge k, ∑ d ∈ Finset.Icc 1 R,
        if D < d then edgeWeight W d * harmonicSum W R ^ k else 0 := by
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro d hd
    by_cases hD : D < d
    · simp only [hD, if_true]
      exact pairMultipleMass_le (Finset.mem_Icc.mp hd).1 a.1.1 a.1.2 a.2.symm
    · simp [hD]
  calc
    _ ≤ _ := hpoint.trans hfactor
    _ = (Fintype.card (Edge k) : ℝ) * edgeTail W D R * harmonicSum W R ^ k := by
      have hsum : (∑ d ∈ Finset.Icc 1 R,
          if D < d then edgeWeight W d * harmonicSum W R ^ k else 0) =
          edgeTail W D R * harmonicSum W R ^ k := by
        unfold edgeTail
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro d hd
        by_cases hD : D < d <;> simp [hD]
      simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- Dimension-only constant for independent squarefree collisions. -/
noncomputable def independentCollisionConstant (k : ℕ) : ℝ :=
  (Fintype.card (Edge k) : ℝ) * Real.sqrt (∑' n : ℕ, squareWeight 16 n) *
    (∑' n : ℕ, squareWeight 2 n) ^ k

/-- Explicit power-saving nonsquarefree-product estimate. -/
theorem badSquarefreeMass_le {k W D R : ℕ} (hD : 0 < D) (hW : ContainsSmallPrimes W D) :
    badSquarefreeMass k W R ≤
      independentCollisionConstant k * logScale R ^ k * Real.sqrt (1 / (D : ℝ)) := by
  have hbase := badSquarefreeMass_le_budget (k := k) (R := R) hW
  have hH := harmonicSum_le_constant_logScale W R
  have hT := edgeTail_le_sqrt (W := W) (R := R) hD
  have hH0 := harmonicSum_nonneg W R
  have hT0 := edgeTail_nonneg W D R
  have hC2 : 0 ≤ ∑' n : ℕ, squareWeight 2 n := tsum_nonneg (squareWeight_nonneg 2)
  have hL : 0 ≤ logScale R := le_trans (by norm_num) (logScale_ge_one R)
  calc
    _ ≤ (Fintype.card (Edge k) : ℝ) * edgeTail W D R * harmonicSum W R ^ k := hbase
    _ ≤ (Fintype.card (Edge k) : ℝ) *
        (Real.sqrt (∑' n : ℕ, squareWeight 16 n) * Real.sqrt (1 / (D : ℝ))) *
        ((∑' n : ℕ, squareWeight 2 n) * logScale R) ^ k := by gcongr
    _ = _ := by unfold independentCollisionConstant; rw [mul_pow]; ring

/-- The relative nonsquarefree-product weight vanishes for the growing
wheel on the natural mass scale. -/
theorem tendsto_badSquarefreeMass_relative (k : ℕ) (R : ℕ → ℕ) :
    Tendsto (fun X : ℕ => badSquarefreeMass k (wheel X) (R X) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (R X) ^ k)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun X : ℕ => independentCollisionConstant k *
      (((wheel X : ℝ) / ((wheel X).totient : ℝ)) ^ k *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_wheel_ratio_pow_mul_sqrt_inv k).const_mul (independentCollisionConstant k)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with X
    apply div_nonneg
    · unfold badSquarefreeMass
      apply Finset.sum_nonneg
      intro u hu
      split_ifs <;> simp [vectorHarmonicWeight_nonneg]
    · exact mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by
        have := logScale_ge_one (R X); linarith) _)
  · filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 1] with X hD
    have hW : ContainsSmallPrimes (wheel X) (wheelDepth X) :=
      primorial_contains_small_primes (wheelDepth X)
    have hbound := badSquarefreeMass_le (k := k) (R := R X) hD hW
    have hnonneg : 0 ≤ badSquarefreeMass k (wheel X) (R X) := by
      unfold badSquarefreeMass
      apply Finset.sum_nonneg
      intro u hu
      split_ifs <;> simp [vectorHarmonicWeight_nonneg]
    have hw : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
    have hφ : (0 : ℝ) < (wheel X).totient := by
      exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
    have hL : 0 < logScale (R X) := by have := logScale_ge_one (R X); linarith
    have habs : |badSquarefreeMass k (wheel X) (R X)| ≤
        independentCollisionConstant k * logScale (R X) ^ k *
          Real.sqrt (1 / (wheelDepth X : ℝ)) := by
      rw [abs_of_nonneg hnonneg]
      exact hbound
    have hnorm := normalize_bound k hL hw hφ habs
    simpa only [abs_of_nonneg hnonneg] using hnorm

#print axioms exists_large_common_divisor
#print axioms badSquarefreeMass_le_budget
#print axioms badSquarefreeMass_le
#print axioms tendsto_badSquarefreeMass_relative

end Maynard.IndependentCollisions
