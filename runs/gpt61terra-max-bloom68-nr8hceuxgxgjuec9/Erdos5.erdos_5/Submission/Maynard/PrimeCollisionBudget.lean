import Submission.Maynard.PrimeCollisionBound

/-!
# Finite prime collision budget

Summing the pointwise prime collision majorant gives a product of one
`B(n)=n/φ(n)²` harmonic sum for each nonselected ordinary coordinate,
one large-edge squared-`B` tail, and unrestricted squared-`B` edge sums.
This compares the true separated prime form with its exact ideal prime
diagonal for arbitrary bounded `y` data.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeCollisionBudget

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.SeparatedForms
open Maynard.PrimeDiagonal Maynard.PrimeCollisionExpansion Maynard.PrimeCollisionBound
open Maynard.PrimeBWeights Maynard.CollisionKernel Maynard.CollisionCoordinates
open Maynard.CollisionBudget GPY.DivisorHarmonic

/-- Summing the ordinary selected weight costs only `k-1` `B` sums. -/
theorem sum_selectedBWeight {k W R : ℕ} (hR : 1 ≤ R) (i : Fin k) :
    (∑ u ∈ boxTuples k R, selectedBWeight W i u) = BSum W R ^ (k - 1) := by
  classical
  let f : Fin k → ℕ → ℝ := fun j n =>
    if j = i then (if n = 1 then 1 else 0) else BWeight W n
  have hpoint (u : Fin k → ℕ) : selectedBWeight W i u = ∏ j : Fin k, f j (u j) := by
    by_cases hui : u i = 1
    · unfold selectedBWeight
      rw [if_pos hui]
      apply Finset.prod_congr rfl
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [f, hui, BWeight_one]
      · simp [f, hji]
    · unfold selectedBWeight
      rw [if_neg hui]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [f, hui]
  have heq : (∑ u ∈ boxTuples k R, selectedBWeight W i u) =
      ∏ j : Fin k, ∑ n ∈ Finset.Icc 1 R, f j n := by
    calc
      _ = ∑ u ∈ boxTuples k R, ∏ j : Fin k, f j (u j) := by
        apply Finset.sum_congr rfl
        intro u hu
        exact hpoint u
      _ = _ := by unfold boxTuples; exact Finset.sum_prod_piFinset (Finset.Icc 1 R) f
  rw [heq, ← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (fun j => ∑ n ∈ Finset.Icc 1 R, f j n) (Finset.mem_univ i)]
  have hi : (∑ n ∈ Finset.Icc 1 R, f i n) = 1 := by
    have h1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
    calc
      _ = f i 1 := by
        apply Finset.sum_eq_single_of_mem 1 h1
        intro n hn hn1
        simp [f, hn1]
      _ = 1 := by simp [f]
  rw [hi, one_mul]
  calc
    _ = ∏ _j ∈ (Finset.univ : Finset (Fin k)).erase i, BSum W R := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [f, hji, BSum]
    _ = _ := by simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]

/-- Factorization of the edge box with one specified large coordinate. -/
theorem sum_edgesBSquare_one_large {k W D R : ℕ} (a : Edge k) :
    (∑ s ∈ edgeBox k R, edgesBSquareWeight W s * (if D < s a then (1 : ℝ) else 0)) =
      BSquareTail W D R * BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by
  classical
  let f : Edge k → ℕ → ℝ := fun b t =>
    if b = a then (if D < t then BSquareWeight W t else 0) else BSquareWeight W t
  have hpoint (s : Edge k → ℕ) :
      edgesBSquareWeight W s * (if D < s a then (1 : ℝ) else 0) = ∏ b : Edge k, f b (s b) := by
    by_cases h : D < s a
    · simp only [h, if_true, mul_one]
      unfold edgesBSquareWeight
      apply Finset.prod_congr rfl
      intro b hb
      dsimp [f]
      by_cases hba : b = a
      · subst b
        simp [h]
      · simp [hba]
    · simp only [h, if_false, mul_zero]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      simp [f, h]
  calc
    _ = ∑ s ∈ edgeBox k R, ∏ b : Edge k, f b (s b) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact hpoint s
    _ = ∏ b : Edge k, ∑ t ∈ Finset.Icc 1 R, f b t := by
      unfold edgeBox
      exact Finset.sum_prod_piFinset (Finset.Icc 1 R) f
    _ = BSquareTail W D R * BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Edge k))
        (fun b => ∑ t ∈ Finset.Icc 1 R, f b t) (Finset.mem_univ a)]
      have ha : (∑ t ∈ Finset.Icc 1 R, f a t) = BSquareTail W D R := by
        simp [f, BSquareTail]
      rw [ha]
      congr 1
      calc
        _ = ∏ _b ∈ (Finset.univ : Finset (Edge k)).erase a, BSquareSum W R := by
          apply Finset.prod_congr rfl
          intro b hb
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          simp [f, hba, BSquareSum]
        _ = _ := by simp [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a)]

theorem sum_edgesBSquare_large_count (k W D R : ℕ) :
    (∑ s ∈ edgeBox k R, edgesBSquareWeight W s * largeEdgeCount D s) =
      (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
        BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by
  unfold largeEdgeCount
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_edgesBSquare_one_large]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- Finite unconditional prime collision-tail budget. -/
theorem abs_primeEdgeTail_le_budget {k R W D : ℕ} (hR : 1 ≤ R)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) :
    |primeEdgeTail (R := R) (validVectors k R W) (coefficient Y y) i| ≤
      (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2 * BSum W R ^ (k - 1) *
        (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
          BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by
  classical
  let A : ℝ := (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2
  unfold primeEdgeTail
  calc
    _ ≤ ∑ u ∈ boxTuples k R,
        |∑ s ∈ (edgeBox k R).erase trivialEdges,
          primeEdgeTerm (validVectors k R W) (coefficient Y y) i u s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ boxTuples k R,
        ∑ s ∈ (edgeBox k R).erase trivialEdges,
          |primeEdgeTerm (validVectors k R W) (coefficient Y y) i u s| := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ boxTuples k R,
        ∑ s ∈ (edgeBox k R).erase trivialEdges,
          A * selectedBWeight W i u * edgesBSquareWeight W s * largeEdgeCount D s := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro s hs
      exact abs_primeEdgeTerm_le_large_count Y y hY hy hW i u s (Finset.mem_erase.mp hs).1
    _ ≤ ∑ u ∈ boxTuples k R, ∑ s ∈ edgeBox k R,
          A * selectedBWeight W i u * edgesBSquareWeight W s * largeEdgeCount D s := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      intro s hs hnot
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (selectedBWeight_nonneg W i u))
        (edgesBSquareWeight_nonneg W s)) (largeEdgeCount_nonneg D s)
    _ = ∑ u ∈ boxTuples k R, (A * selectedBWeight W i u) *
        (∑ s ∈ edgeBox k R, edgesBSquareWeight W s * largeEdgeCount D s) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    _ = (∑ u ∈ boxTuples k R, A * selectedBWeight W i u) *
        (∑ s ∈ edgeBox k R, edgesBSquareWeight W s * largeEdgeCount D s) := by rw [Finset.sum_mul]
    _ = A * (∑ u ∈ boxTuples k R, selectedBWeight W i u) *
        (∑ s ∈ edgeBox k R, edgesBSquareWeight W s * largeEdgeCount D s) := by
      congr 1
      rw [Finset.mul_sum]
    _ = _ := by rw [sum_selectedBWeight hR i, sum_edgesBSquare_large_count]; ring

/-- The true prime form differs from its ideal form by the finite budget. -/
theorem abs_primeForm_sub_ideal_le_budget {k R W D : ℕ} (hR : 1 ≤ R)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) :
    |primeForm (validVectors k R W) (coefficient Y y) i -
      idealPrimeForm (validVectors k R W) (coefficient Y y) i| ≤
      (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2 * BSum W R ^ (k - 1) *
        (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
          BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by
  let D' := validVectors k R W
  have hp : ∀ d ∈ D', ∀ j, 0 < d j := fun d hd => (mem_validVectors_iff.mp hd).1
  have hb : ∀ d ∈ D', ∀ j, d j ≤ R := by
    intro d hd j
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 j)).2
  have hs : ∀ d ∈ D', Squarefree (∏ j, d j) := fun d hd => (mem_validVectors_iff.mp hd).2.2.1
  rw [primeForm_eq_ideal_add_tail hR D' (coefficient Y y) i hp hb hs]
  simpa only [D', add_sub_cancel_left] using abs_primeEdgeTail_le_budget hR Y y hY hy hW i

/-- The same comparison with the exact `g`-diagonal of the ideal form. -/
theorem abs_primeForm_sub_yDiagonal_le_budget {k R W D : ℕ} (hR : 1 ≤ R)
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) :
    |primeForm (validVectors k R W) (coefficient Y y) i -
      ∑ u ∈ boxTuples k R,
        (primeDualY (validVectors k R W) (coefficient Y y) i u) ^ 2 /
          Maynard.PrimeKernel.vectorG u| ≤
      (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2 * BSum W R ^ (k - 1) *
        (Fintype.card (Edge k) : ℝ) * BSquareTail W D R *
          BSquareSum W R ^ (Fintype.card (Edge k) - 1) := by
  let D' := validVectors k R W
  have hp : ∀ d ∈ D', ∀ j, 0 < d j := fun d hd => (mem_validVectors_iff.mp hd).1
  have hb : ∀ d ∈ D', ∀ j, d j ≤ R := by
    intro d hd j
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 j)).2
  have hs : ∀ d ∈ D', Squarefree (∏ j, d j) := fun d hd => (mem_validVectors_iff.mp hd).2.2.1
  rw [← idealPrimeForm_eq_y_diagonal D' (coefficient Y y) i hp hb hs]
  exact abs_primeForm_sub_ideal_le_budget hR Y y hY hy hW i

#print axioms sum_selectedBWeight
#print axioms sum_edgesBSquare_one_large
#print axioms sum_edgesBSquare_large_count
#print axioms abs_primeEdgeTail_le_budget
#print axioms abs_primeForm_sub_ideal_le_budget
#print axioms abs_primeForm_sub_yDiagonal_le_budget

end Maynard.PrimeCollisionBudget
