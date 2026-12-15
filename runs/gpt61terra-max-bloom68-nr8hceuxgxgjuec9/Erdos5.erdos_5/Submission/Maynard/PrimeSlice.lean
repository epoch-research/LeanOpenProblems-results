import Submission.Maynard.PrimeInversion

/-!
# The diagonal slice in the prime dual transformation

The exact prime-coordinate divisor kernel vanishes unless the selected dual
coordinate is one and the dual vector divides the mass vector.  On that
support it is a product over the other coordinates.  Isolating the vectors
that agree with the dual vector off the selected coordinate gives the main
one-dimensional slice, plus an explicitly defined off-slice remainder.
No estimate of the remainder or passage to an integral is claimed.
-/

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Maynard.PrimeSlice

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.PrimeKernel Maynard.PrimeDiagonal Maynard.WeightedMobius
open Maynard.PrimeInversion

/-- Simplified support and product formula for the prime interval kernel. -/
theorem primeIntervalKernel_eq {k : ℕ} (i : Fin k) (u r : Fin k → ℕ) :
    primeIntervalKernel i u r =
      if u i = 1 ∧ VectorDvd u r then
        ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
          ((μ (r j) : ℤ) : ℝ) * (u j : ℝ) / ((r j).totient : ℝ)
      else 0 := by
  classical
  unfold primeIntervalKernel
  by_cases hui : u i = 1
  · by_cases hur : VectorDvd u r
    · rw [if_pos ⟨hui, hur⟩]
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
        (fun j => if j = i then (if u j = 1 then (1 : ℝ) else 0)
          else if u j ∣ r j then ((μ (r j) : ℤ) : ℝ) * (u j : ℝ) /
            ((r j).totient : ℝ) else 0) (Finset.mem_univ i)]
      simp only [hui, if_true, one_mul]
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [hji, hur j]
    · rw [if_neg (fun h => hur h.2)]
      have hbad : ∃ j : Fin k, ¬ u j ∣ r j := by
        simpa [VectorDvd] using hur
      obtain ⟨j, hj⟩ := hbad
      have hji : j ≠ i := by
        intro h
        subst j
        exact hj (by simpa [hui])
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hji, hj]
  · rw [if_neg (fun h => hui h.1)]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hui]

/-- The slice in which all nonselected coordinates agree. -/
def SameOffCoordinate {k : ℕ} (i : Fin k) (u r : Fin k → ℕ) : Prop :=
  ∀ j, j ≠ i → r j = u j

instance sameOffCoordinateDecidable {k : ℕ} (i : Fin k) (u r : Fin k → ℕ) :
    Decidable (SameOffCoordinate i u r) := by
  unfold SameOffCoordinate
  infer_instance

/-- The finite `y` slice, retaining the chosen support. -/
noncomputable def sliceSum {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) : ℝ := by
  classical
  exact ∑ r ∈ Y, if SameOffCoordinate i u r then y r / ((r i).totient : ℝ) else 0

/-- The off-slice contribution in the exact transformed prime variable. -/
noncomputable def offSliceRemainder {k : ℕ} (Y : Finset (Fin k → ℕ))
    (y : (Fin k → ℕ) → ℝ) (i : Fin k) (u : Fin k → ℕ) : ℝ := by
  classical
  exact vectorMu u * vectorG u *
    ∑ r ∈ Y, if SameOffCoordinate i u r then 0 else
      (y r / vectorPhi r) * primeIntervalKernel i u r

/-- The arithmetic factor multiplying the main one-dimensional slice. -/
noncomputable def sliceFactor {k : ℕ} (i : Fin k) (u : Fin k → ℕ) : ℝ :=
  ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i,
    primeG (u j) * (u j : ℝ) / (((u j).totient : ℝ) ^ 2)

/-- A slice vector agrees with the dual vector in all coordinates except
possibly the selected one, and is divisible by it when that dual entry is one. -/
theorem vectorDvd_of_sameOff {k : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (hui : u i = 1) (hoff : SameOffCoordinate i u r) : VectorDvd u r := by
  intro j
  by_cases hji : j = i
  · subst j
    simp [hui]
  · rw [hoff j hji]

/-- The `μ·g` multiplier times the interval kernel on the main slice has
the conventional `∏ g(uⱼ)uⱼ/φ(uⱼ)²` form. -/
theorem slice_multiplier {k R W : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (hu : u ∈ validVectors k R W) (hui : u i = 1)
    (hoff : SameOffCoordinate i u r) :
    vectorMu u * vectorG u * primeIntervalKernel i u r =
      sliceFactor i u *
        ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((u j).totient : ℝ) := by
  classical
  let S := (Finset.univ : Finset (Fin k)).erase i
  have hu' := mem_validVectors_iff.mp hu
  have hmu : vectorMu u = ∏ j ∈ S, ((μ (u j) : ℤ) : ℝ) := by
    unfold vectorMu
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun j => ((μ (u j) : ℤ) : ℝ)) (Finset.mem_univ i)]
    simp [hui, S]
  have hg : vectorG u = ∏ j ∈ S, primeG (u j) := by
    unfold vectorG
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
      (fun j => primeG (u j)) (Finset.mem_univ i)]
    simp [hui, primeG_multiplicative.map_one, S]
  have hk : primeIntervalKernel i u r =
      ∏ j ∈ S, ((μ (u j) : ℤ) : ℝ) * (u j : ℝ) / ((u j).totient : ℝ) := by
    rw [primeIntervalKernel_eq, if_pos ⟨hui, vectorDvd_of_sameOff i u r hui hoff⟩]
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [hoff j hji]
  rw [hmu, hg, hk]
  unfold sliceFactor
  change (∏ j ∈ S, ((μ (u j) : ℤ) : ℝ)) * (∏ j ∈ S, primeG (u j)) *
      (∏ j ∈ S, ((μ (u j) : ℤ) : ℝ) * (u j : ℝ) / ((u j).totient : ℝ)) =
    (∏ j ∈ S, primeG (u j) * (u j : ℝ) / (((u j).totient : ℝ) ^ 2)) *
      ∏ j ∈ S, ((u j).totient : ℝ)
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hsf : Squarefree (u j) := Squarefree.squarefree_of_dvd
    (Finset.dvd_prod_of_mem u (Finset.mem_univ j)) hu'.2.2.1
  have hmu2 : (((μ (u j) : ℤ) : ℝ) ^ 2) = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
  have hphi : ((u j).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (hu'.1 j)).ne'
  field_simp
  rw [hmu2]
  ring

/-- The totient product of a slice vector separates its selected coordinate. -/
theorem vectorPhi_of_sameOff {k : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (hoff : SameOffCoordinate i u r) :
    vectorPhi r = ((r i).totient : ℝ) *
      ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((u j).totient : ℝ) := by
  unfold vectorPhi
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (fun j => ((r j).totient : ℝ)) (Finset.mem_univ i)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [hoff j (Finset.mem_erase.mp hj).1]

/-- On the main slice, each transformed summand is exactly the conventional
slice factor times `yᵣ/φ(rᵢ)`. -/
theorem prime_summand_on_slice {k R W : ℕ} (i : Fin k) (u r : Fin k → ℕ)
    (hu : u ∈ validVectors k R W) (hr : r ∈ validVectors k R W)
    (hui : u i = 1) (hoff : SameOffCoordinate i u r) (y : ℝ) :
    vectorMu u * vectorG u * ((y / vectorPhi r) * primeIntervalKernel i u r) =
      sliceFactor i u * (y / ((r i).totient : ℝ)) := by
  let P : ℝ := ∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, ((u j).totient : ℝ)
  have hP : P ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro j hj
    exact_mod_cast (Nat.totient_pos.mpr ((mem_validVectors_iff.mp hu).1 j))
  have hri : ((r i).totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr ((mem_validVectors_iff.mp hr).1 i)).ne'
  have hmult := slice_multiplier i u r hu hui hoff
  have hphi := vectorPhi_of_sameOff i u r hoff
  change vectorPhi r = ((r i).totient : ℝ) * P at hphi
  change vectorMu u * vectorG u * primeIntervalKernel i u r = sliceFactor i u * P at hmult
  rw [hphi]
  field_simp
  calc
    _ = (vectorMu u * vectorG u * primeIntervalKernel i u r) * y := by ring
    _ = (sliceFactor i u * P) * y := by rw [hmult]
    _ = _ := by ring

/-- Exact decomposition into the main coordinate slice and an explicitly
retained off-slice remainder. -/
theorem primeDualY_eq_slice_add_remainder {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) (i : Fin k) (u : Fin k → ℕ)
    (hu : u ∈ validVectors k R W) (hui : u i = 1) :
    primeDualY (validVectors k R W) (coefficient Y y) i u =
      sliceFactor i u * sliceSum Y y i u + offSliceRemainder Y y i u := by
  classical
  rw [primeDualY_coefficient_expansion Y y hY i u]
  unfold sliceSum offSliceRemainder
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hoff : SameOffCoordinate i u r
  · simp only [hoff, if_true, mul_zero, add_zero]
    exact prime_summand_on_slice i u r hu (hY hr) hui hoff (y r)
  · simp [hoff]

#print axioms vectorDvd_of_sameOff
#print axioms slice_multiplier
#print axioms vectorPhi_of_sameOff
#print axioms prime_summand_on_slice
#print axioms primeDualY_eq_slice_add_remainder
#print axioms primeIntervalKernel_eq

end Maynard.PrimeSlice
