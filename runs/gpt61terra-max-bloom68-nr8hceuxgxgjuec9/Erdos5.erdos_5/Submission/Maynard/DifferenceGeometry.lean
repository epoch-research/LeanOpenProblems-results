import Submission.Maynard.GridGeometry
import Submission.Maynard.FullGapObstruction

/-!
# Global finite-difference consequences

The verified moving-tuple theorem applies to arbitrary fixed logarithmic
widths for differences of *two primes*, without requiring them to be
consecutive.  Its local finite-difference property therefore extends to
all real positions and forces arbitrarily large finite prime-difference
limits.  This module does not assert these global properties for the set of
consecutive prime-gap limits.
-/

open Filter Finset Set
open scoped Topology

namespace Maynard.DifferenceGeometry

open Maynard.LimitGeometry Maynard.FullGapObstruction Maynard.GridGeometry
open Maynard.PrimeDifferenceLimits

/-- Local difference properties on all widths imply the corresponding
translation-invariant global property. -/
theorem global_of_all_local {S : Set ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hlocal : ∀ a : ℝ, LocalDifferenceProperty S a k) :
    GlobalDifferenceProperty S k := by
  classical
  intro T hcard
  have hT : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  let u := T.min' hT
  let v := T.max' hT
  let f : ℝ → ℝ := fun x => x - u
  let U := T.image f
  have hinj : Function.Injective f := by
    dsimp [f]
    exact sub_left_injective
  have hcardU : U.card = k := by
    dsimp [U]
    rw [Finset.card_image_of_injective _ hinj, hcard]
  have hbound : ∀ x ∈ U, 0 ≤ x ∧ x ≤ v - u := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hlo : u ≤ y := Finset.min'_le T y hy
    have hhi : y ≤ v := Finset.le_max' T y hy
    dsimp [f]
    constructor <;> linarith
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := hlocal (v - u) U hcardU hbound
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  have hxy' : x₀ < y₀ := by dsimp [f] at hxy; linarith
  have hdiff' : y₀ - x₀ ∈ S := by
    have heq : y₀ - x₀ = f y₀ - f x₀ := by dsimp [f]; ring
    rwa [heq]
  exact ⟨x₀, hx₀, y₀, hy₀, hxy', hdiff'⟩

/-- Applying the local property to an arithmetic progression shows that
some one of the first `k-1` positive multiples of every `r > 0` lies in
`S`. -/
theorem some_small_multiple_mem_of_all_local {S : Set ℝ} {k : ℕ} (_hk : 2 ≤ k)
    (hlocal : ∀ a : ℝ, LocalDifferenceProperty S a k)
    (r : ℝ) (hr : 0 < r) :
    ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ (j : ℝ) * r ∈ S := by
  classical
  let f : ℕ → ℝ := fun n => (n : ℝ) * r
  let T := (Finset.range k).image f
  have hinj : Function.Injective f := by
    intro a b hab
    have heq : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ (ne_of_gt hr) hab
    exact_mod_cast heq
  have hcard : T.card = k := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hbound : ∀ x ∈ T, 0 ≤ x ∧ x ≤ (k : ℝ) * r := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hik : i ≤ k := (Finset.mem_range.mp hi).le
    have hikR : (i : ℝ) ≤ k := by exact_mod_cast hik
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hr.le,
      mul_le_mul_of_nonneg_right hikR hr.le⟩
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := hlocal ((k : ℝ) * r) T hcard hbound
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hijR : (i : ℝ) < j := (mul_lt_mul_iff_of_pos_right hr).mp hxy
  have hij : i < j := by exact_mod_cast hijR
  have hjk : j < k := Finset.mem_range.mp hj
  refine ⟨j - i, by omega, by omega, ?_⟩
  have heq : ((j - i : ℕ) : ℝ) * r = f j - f i := by
    dsimp [f]
    rw [Nat.cast_sub hij.le]
    ring
  rwa [heq]

/-- In particular, such a set has arbitrarily large finite points. -/
theorem unbounded_of_all_local {S : Set ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hlocal : ∀ a : ℝ, LocalDifferenceProperty S a k) :
    ∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ x ∈ S := by
  intro R
  let r : ℝ := max (R + 1) 1
  have hr : 0 < r := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_right _ _)
  obtain ⟨j, hj, hjk, hmem⟩ := some_small_multiple_mem_of_all_local hk hlocal r hr
  refine ⟨(j : ℝ) * r, ?_, hmem⟩
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hR : R + 1 ≤ r := le_max_left _ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hjR) hr.le]

/-- The global finite-difference property for normalized differences of
arbitrary primes.  The primes need not be consecutive. -/
theorem primeDifference_global_differences :
    GlobalDifferenceProperty primeDifferenceLimitSet 10000 :=
  global_of_all_local (by norm_num) primeDifference_local_differences

/-- For every `r > 0`, one of `r, 2r, …, 9999r` is a finite limit of a
normalized difference of two primes, not necessarily consecutive. -/
theorem some_small_multiple_mem_primeDifferenceLimitSet (r : ℝ) (hr : 0 < r) :
    ∃ j : ℕ, 1 ≤ j ∧ j < 10000 ∧ (j : ℝ) * r ∈ primeDifferenceLimitSet :=
  some_small_multiple_mem_of_all_local (by norm_num) primeDifference_local_differences r hr

/-- There are arbitrarily large finite limits of normalized differences of
two primes, without a consecutiveness claim. -/
theorem primeDifferenceLimitSet_unbounded :
    ∀ R : ℝ, ∃ x : ℝ, R ≤ x ∧ x ∈ primeDifferenceLimitSet :=
  unbounded_of_all_local (by norm_num) primeDifference_local_differences

#print axioms global_of_all_local
#print axioms some_small_multiple_mem_of_all_local
#print axioms primeDifference_global_differences
#print axioms primeDifferenceLimitSet_unbounded

end Maynard.DifferenceGeometry
