import Submission.Maynard.PrimeInnerSum

/-!
# Quantitative off-slice estimate

The off-slice terms in the prime-coordinate change of variables require a
nontrivial quotient in some nonselected coordinate.  If the wheel contains
all primes through `D`, that quotient is larger than `D`.  The corresponding
reciprocal-totient-square tail gives a uniform `O_k((1+log R)/√D)` error.
This is a finite unconditional bound, not an evaluation of the main slice.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.PrimeOffSlice

open Maynard.CoefficientSupport Maynard.CoefficientBounds Maynard.IdealDiagonal
open Maynard.DualDiagonal Maynard.PrimeKernel Maynard.PrimeDiagonal
open Maynard.PrimeInversion Maynard.PrimeSlice Maynard.PrimeGWeights
open Maynard.PrimeCollisionExpansion Maynard.PrimeRawInversion Maynard.PrimeInnerBounds
open Maynard.PrimeInnerSum Maynard.CollisionBudget Maynard.CollisionBound Maynard.TotientWeights
open GPY.DivisorHarmonic GPY.DivisorSquareTail GPY.ScaleBounds

/-- Number of nonselected quotient coordinates above the wheel cutoff. -/
noncomputable def offLargeCount {k : ℕ} (D : ℕ) (i : Fin k)
    (q : Fin k → ℕ) : ℝ := by
  classical
  exact ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, if D < q j then 1 else 0

theorem offLargeCount_nonneg {k : ℕ} (D : ℕ) (i : Fin k) (q : Fin k → ℕ) :
    0 ≤ offLargeCount D i q := by
  unfold offLargeCount
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> norm_num

theorem one_le_offLargeCount {k : ℕ} {D : ℕ} (i : Fin k) (q : Fin k → ℕ)
    (h : ∃ j, j ≠ i ∧ D < q j) : 1 ≤ offLargeCount D i q := by
  classical
  obtain ⟨j, hji, hj⟩ := h
  unfold offLargeCount
  have hjmem : j ∈ (Finset.univ : Finset (Fin k)).erase i := by simp [hji]
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)).erase i)
    (f := fun a : Fin k => if D < q a then (1 : ℝ) else 0)
    (fun a ha => by split_ifs <;> norm_num) hjmem
  simpa [hj] using h

/-- A retained off-slice multiple has a large nonselected quotient. -/
theorem exists_large_off_quotient {k R W D : ℕ}
    {u r : Fin k → ℕ} (hu : u ∈ validVectors k R W)
    (hr : r ∈ validVectors k R W) (hur : VectorDvd u r)
    (hW : ContainsSmallPrimes W D) (i : Fin k)
    (hoff : ¬ SameOffCoordinate i u r) :
    ∃ j, j ≠ i ∧ D < quotientVector u r j := by
  classical
  have hex : ∃ j, j ≠ i ∧ r j ≠ u j := by
    simpa [SameOffCoordinate] using hoff
  obtain ⟨j, hji, hne⟩ := hex
  have hq := quotient_properties hu hr hur j
  have hqne : r j / u j ≠ 1 := by
    intro h
    apply hne
    have hmul := Nat.mul_div_cancel' (hur j)
    simpa [h] using hmul.symm
  refine ⟨j, hji, ?_⟩
  exact cutoff_lt_of_coprime_nonunit hW (Nat.pos_of_ne_zero hq.1.ne_zero) hqne hq.2.1

/-- The quotient box with one specified nonselected large coordinate. -/
theorem sum_quotientWeight_one_large {k W D R : ℕ} (i j : Fin k) (hji : j ≠ i) :
    (∑ q ∈ boxTuples k R, quotientWeight W i q * (if D < q j then (1 : ℝ) else 0)) =
      harmonicSum W R * edgeTail W D R * edgeSum W R ^ (k - 2) := by
  classical
  let f : Fin k → ℕ → ℝ := fun a n =>
    if a = i then harmonicWeight W n
    else if a = j then (if D < n then edgeWeight W n else 0)
    else edgeWeight W n
  have hpoint (q : Fin k → ℕ) :
      quotientWeight W i q * (if D < q j then (1 : ℝ) else 0) = ∏ a : Fin k, f a (q a) := by
    by_cases h : D < q j
    · simp only [h, if_true, mul_one]
      unfold quotientWeight
      apply Finset.prod_congr rfl
      intro a ha
      dsimp [f]
      by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all
    · simp only [h, if_false, mul_zero]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [f, hji, h]
  calc
    _ = ∑ q ∈ boxTuples k R, ∏ a : Fin k, f a (q a) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hpoint q
    _ = ∏ a : Fin k, ∑ n ∈ Finset.Icc 1 R, f a n := by
      unfold boxTuples
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R) f
    _ = harmonicSum W R * edgeTail W D R * edgeSum W R ^ (k - 2) := by
      let S := (Finset.univ : Finset (Fin k)).erase i
      have hjS : j ∈ S := by simp [S, hji]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
        (fun a => ∑ n ∈ Finset.Icc 1 R, f a n) (Finset.mem_univ i)]
      have hi : (∑ n ∈ Finset.Icc 1 R, f i n) = harmonicSum W R := by simp [f, harmonicSum]
      rw [hi]
      change harmonicSum W R * (∏ a ∈ S, ∑ n ∈ Finset.Icc 1 R, f a n) = _
      rw [← Finset.mul_prod_erase S (fun a => ∑ n ∈ Finset.Icc 1 R, f a n) hjS]
      have hj : (∑ n ∈ Finset.Icc 1 R, f j n) = edgeTail W D R := by simp [f, hji, edgeTail]
      rw [hj]
      have hp : (∏ a ∈ S.erase j, ∑ n ∈ Finset.Icc 1 R, f a n) =
          edgeSum W R ^ (k - 2) := by
        calc
          _ = ∏ _a ∈ S.erase j, edgeSum W R := by
            apply Finset.prod_congr rfl
            intro a ha
            have haj : a ≠ j := (Finset.mem_erase.mp ha).1
            have hai : a ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            simp [f, hai, haj, edgeSum]
          _ = _ := by
            simp only [Finset.prod_const, Finset.card_erase_of_mem hjS, S,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            congr 1
      rw [hp]
      ring

/-- Summing over all nonselected choices of a large quotient. -/
theorem sum_quotientWeight_large_count {k W D R : ℕ} (i : Fin k) :
    (∑ q ∈ boxTuples k R, quotientWeight W i q * offLargeCount D i q) =
      ((k - 1 : ℕ) : ℝ) * harmonicSum W R * edgeTail W D R *
        edgeSum W R ^ (k - 2) := by
  unfold offLargeCount
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs : (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i,
      ∑ q ∈ boxTuples k R, quotientWeight W i q * (if D < q j then (1 : ℝ) else 0)) =
      ∑ _j ∈ (Finset.univ : Finset (Fin k)).erase i,
        harmonicSum W R * edgeTail W D R * edgeSum W R ^ (k - 2) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact sum_quotientWeight_one_large i j (Finset.mem_erase.mp hj).1
  rw [hs]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

#print axioms exists_large_off_quotient
#print axioms sum_quotientWeight_one_large
#print axioms sum_quotientWeight_large_count

end Maynard.PrimeOffSlice
