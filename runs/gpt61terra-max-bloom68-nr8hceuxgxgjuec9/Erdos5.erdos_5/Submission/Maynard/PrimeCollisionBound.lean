import Submission.Maynard.PrimeCollisionFactor
import Submission.Maynard.PrimeBWeights

/-!
# Pointwise prime collision bound

A nonzero collision term has valid required divisor vectors, a selected
ordinary coordinate equal to one, and squarefree wheel-coprime edge divisors.
For arbitrary bounded `y` data it is controlled by the square of the prime
transform budget, a `B(n)=n/φ(n)²` weight for each ordinary coordinate,
and a squared `B` weight for each directed edge.  A nontrivial collision
also contains an edge divisor larger than the wheel cutoff.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeCollisionBound

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.PrimeKernel
open Maynard.PrimeDiagonal Maynard.PrimeGWeights Maynard.PrimeInnerBounds Maynard.PrimeInnerSum
open Maynard.PrimeCollisionExpansion Maynard.PrimeCollisionFactor Maynard.PrimeBWeights
open Maynard.CollisionKernel Maynard.CollisionCoordinates Maynard.CollisionCoprime
open Maynard.CollisionBound Maynard.CollisionBudget

/-- Pointwise estimate in the local products, before inserting wheel
restrictions and the selected-coordinate condition. -/
theorem abs_primeEdgeTerm_le {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (i : Fin k) (u : Fin k → ℕ) (s : Edge k → ℕ) :
    |primeEdgeTerm (validVectors k R W) (coefficient Y y) i u s| ≤
      (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2 * vectorB u * edgeB s ^ 2 := by
  classical
  let A : ℝ := harmonicSum W R * edgeSum W R ^ (k - 1)
  have hA : 0 ≤ A := mul_nonneg (harmonicSum_nonneg W R) (pow_nonneg (edgeSum_nonneg W R) _)
  by_cases hn : primeEdgeTerm (validVectors k R W) (coefficient Y y) i u s = 0
  · rw [hn, abs_zero]
    exact mul_nonneg (mul_nonneg (sq_nonneg A) (vectorB_nonneg u)) (sq_nonneg _)
  · have hv := validRequired_of_primeEdgeTerm_ne_zero (coefficient Y y) i u s hn
    have hu := diagonal_valid_of_required hv
    have hfactor := required_vectorB_factor hv
    have hl := abs_primeInner_coefficient_le Y y hY hy i hv.1
    have hr := abs_primeInner_coefficient_le Y y hY hy i hv.2
    change |primeInner (validVectors k R W) (coefficient Y y) i (leftRequired u s)| ≤
      vectorB (leftRequired u s) * A at hl
    change |primeInner (validVectors k R W) (coefficient Y y) i (rightRequired u s)| ≤
      vectorB (rightRequired u s) * A at hr
    rw [hfactor.1] at hl
    rw [hfactor.2] at hr
    have hlocal : vectorG u * vectorB u ≤ 1 := vectorG_mul_vectorB_le_one hu
    have hmajor0 : 0 ≤ vectorB u * edgeB s * A :=
      mul_nonneg (mul_nonneg (vectorB_nonneg u) (edgeB_nonneg s)) hA
    calc
      |primeEdgeTerm (validVectors k R W) (coefficient Y y) i u s| =
          vectorG u * |edgeMu s| *
            |primeInner (validVectors k R W) (coefficient Y y) i (leftRequired u s)| *
            |primeInner (validVectors k R W) (coefficient Y y) i (rightRequired u s)| := by
        unfold primeEdgeTerm
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (vectorG_nonneg u)]
      _ ≤ vectorG u * 1 * (vectorB u * edgeB s * A) * (vectorB u * edgeB s * A) := by
        gcongr
        · exact mul_nonneg (by simpa using vectorG_nonneg u) hmajor0
        · simpa using vectorG_nonneg u
        · exact vectorG_nonneg u
        · exact abs_edgeMu_le_one s
      _ = (vectorG u * vectorB u) * (A ^ 2 * vectorB u * edgeB s ^ 2) := by ring
      _ ≤ 1 * (A ^ 2 * vectorB u * edgeB s ^ 2) := by
        apply mul_le_mul_of_nonneg_right hlocal
        exact mul_nonneg (mul_nonneg (sq_nonneg A) (vectorB_nonneg u)) (sq_nonneg _)
      _ = _ := by ring

/-- Ordinary coordinate weight, zero unless the selected entry is one. -/
noncomputable def selectedBWeight {k : ℕ} (W : ℕ) (i : Fin k) (u : Fin k → ℕ) : ℝ := by
  classical
  exact if u i = 1 then ∏ j, BWeight W (u j) else 0

/-- Product of wheel-restricted squared `B` edge weights. -/
noncomputable def edgesBSquareWeight {k : ℕ} (W : ℕ) (s : Edge k → ℕ) : ℝ :=
  ∏ a, BSquareWeight W (s a)

theorem selectedBWeight_nonneg {k : ℕ} (W : ℕ) (i : Fin k) (u : Fin k → ℕ) :
    0 ≤ selectedBWeight W i u := by
  unfold selectedBWeight
  split_ifs
  · exact Finset.prod_nonneg (fun j hj => BWeight_nonneg W _)
  · norm_num

theorem edgesBSquareWeight_nonneg {k : ℕ} (W : ℕ) (s : Edge k → ℕ) :
    0 ≤ edgesBSquareWeight W s :=
  Finset.prod_nonneg (fun a ha => BSquareWeight_nonneg W _)

/-- For a valid vector with selected coordinate one the restricted ordinary
weight is precisely the vector `B` factor. -/
theorem selectedBWeight_of_valid {k R W : ℕ} (i : Fin k) {u : Fin k → ℕ}
    (hu : u ∈ validVectors k R W) (hui : u i = 1) :
    selectedBWeight W i u = vectorB u := by
  classical
  have hv := mem_validVectors_iff.mp hu
  unfold selectedBWeight vectorB
  rw [if_pos hui]
  apply Finset.prod_congr rfl
  intro j hj
  have hd := Finset.dvd_prod_of_mem u (Finset.mem_univ j)
  have hs := Squarefree.squarefree_of_dvd hd hv.2.2.1
  have hc := Nat.Coprime.of_dvd_right hd hv.2.2.2
  change (if Squarefree (u j) ∧ Nat.Coprime W (u j) then B (u j) else 0) = B (u j)
  rw [if_pos ⟨hs, hc⟩]

/-- For a nonzero prime edge term the restricted edge product is exactly
the square of the unrestricted edge `B` product. -/
theorem edgesBSquareWeight_of_nonzero {k R W : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hn : primeEdgeTerm (validVectors k R W) coeff i u s ≠ 0) :
    edgesBSquareWeight W s = edgeB s ^ 2 := by
  unfold edgesBSquareWeight edgeB
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro a ha
  have h := edge_squarefree_coprime_of_primeEdgeTerm_ne_zero coeff i u s hn a
  change (if Squarefree (s a) ∧ Nat.Coprime W (s a) then B (s a) ^ 2 else 0) = _
  rw [if_pos h]

/-- A nonzero nontrivial prime collision has a directed edge above the
small-prime cutoff. -/
theorem exists_large_edge_of_prime_nonzero {k R W D : ℕ}
    (coeff : (Fin k → ℕ) → ℝ) (hW : ContainsSmallPrimes W D)
    (i : Fin k) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hs : s ≠ trivialEdges)
    (hn : primeEdgeTerm (validVectors k R W) coeff i u s ≠ 0) :
    ∃ a : Edge k, D < s a := by
  obtain ⟨a, ha⟩ := exists_nontrivial_edge hs
  obtain ⟨hsq, hcop⟩ := edge_squarefree_coprime_of_primeEdgeTerm_ne_zero coeff i u s hn a
  exact ⟨a, cutoff_lt_of_coprime_nonunit hW (Nat.pos_of_ne_zero hsq.ne_zero) ha hcop⟩

/-- Pointwise wheel-restricted collision majorant, with one large-edge
count enforcing the cutoff. -/
theorem abs_primeEdgeTerm_le_large_count {k R W D : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (hy : ∀ r ∈ Y, |y r| ≤ 1)
    (hW : ContainsSmallPrimes W D) (i : Fin k) (u : Fin k → ℕ) (s : Edge k → ℕ)
    (hs : s ≠ trivialEdges) :
    |primeEdgeTerm (validVectors k R W) (coefficient Y y) i u s| ≤
      (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2 *
        selectedBWeight W i u * edgesBSquareWeight W s * largeEdgeCount D s := by
  by_cases hn : primeEdgeTerm (validVectors k R W) (coefficient Y y) i u s = 0
  · rw [hn, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (selectedBWeight_nonneg W i u))
      (edgesBSquareWeight_nonneg W s)) (largeEdgeCount_nonneg D s)
  · have hv := validRequired_of_primeEdgeTerm_ne_zero (coefficient Y y) i u s hn
    have hu := diagonal_valid_of_required hv
    have hui := selected_eq_one_of_primeEdgeTerm_ne_zero (coefficient Y y) i u s hn
    have hbase := abs_primeEdgeTerm_le Y y hY hy i u s
    rw [← selectedBWeight_of_valid i hu hui,
      ← edgesBSquareWeight_of_nonzero (coefficient Y y) i u s hn] at hbase
    have hcount := one_le_largeEdgeCount
      (exists_large_edge_of_prime_nonzero (coefficient Y y) hW i u s hs hn)
    have hnonneg : 0 ≤ (harmonicSum W R * edgeSum W R ^ (k - 1)) ^ 2 *
        selectedBWeight W i u * edgesBSquareWeight W s :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (selectedBWeight_nonneg W i u))
        (edgesBSquareWeight_nonneg W s)
    have hmul := mul_le_mul_of_nonneg_left hcount hnonneg
    nlinarith

#print axioms abs_primeEdgeTerm_le
#print axioms selectedBWeight_of_valid
#print axioms edgesBSquareWeight_of_nonzero
#print axioms exists_large_edge_of_prime_nonzero
#print axioms abs_primeEdgeTerm_le_large_count

end Maynard.PrimeCollisionBound
