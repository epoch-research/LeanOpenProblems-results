import Submission.GPY.BVQuantitative
import Submission.GPY.MassRemainder

/-!
# Aggregating the prime-weighted GPY local errors

We change the finite order of summation and prove uniform absolute-error
bounds for the inside- and outside-shift moments.  The input is a pointwise
bound for each tuple and shift; no distribution theorem is assumed here.
-/

open Finset
open scoped BigOperators

namespace GPY.PrimeAggregation

open GPY.Detector GPY.MomentComponents GPY.MassRemainder GPY.BVQuantitative

/-- Aggregate reduced-root local main terms, for shifts in the tuple. -/
noncomputable def localInside (X H R k ell : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    ∑ h ∈ S, primeLocalMain X R ell h S

/-- Aggregate reduced-root local main terms, for shifts outside the tuple. -/
noncomputable def localOutside (X H R k ell : ℕ) : ℝ :=
  ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
    ∑ h ∈ Finset.Icc 1 H \ S, primeLocalMain X R ell h S

/-- Reorder the finite sums in the inside moment. -/
theorem inside_eq_sum_primeMoments (X H R k ell : ℕ) :
    inside X H R k ell =
      ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        ∑ h ∈ S, primeMoment X R ell h S := by
  classical
  unfold inside primeMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Reorder the finite sums in the outside moment. -/
theorem outside_eq_sum_primeMoments (X H R k ell : ℕ) :
    outside X H R k ell =
      ∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        ∑ h ∈ Finset.Icc 1 H \ S, primeMoment X R ell h S := by
  classical
  unfold outside primeMoment
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

/-- A uniform pointwise bound accumulates over at most `H^k` tuples and at
most `H` shifts for each tuple.  The set of shifts may depend on the tuple. -/
theorem sum_tuple_shift_errors_le (X H R k ell : ℕ) (T : Finset ℕ → Finset ℕ)
    (D : ℝ) (hD : 0 ≤ D)
    (hT : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, T S ⊆ Finset.Icc 1 H)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ T S,
      |primeMoment X R ell h S - primeLocalMain X R ell h S| ≤ D) :
    |∑ S ∈ (Finset.Icc 1 H).powersetCard k,
        ∑ h ∈ T S, (primeMoment X R ell h S - primeLocalMain X R ell h S)| ≤
      (H : ℝ) ^ k * (H : ℝ) * D := by
  classical
  let P := (Finset.Icc 1 H).powersetCard k
  have hP : (P.card : ℝ) ≤ (H : ℝ) ^ k := by
    exact_mod_cast card_window_subsets_le H k
  have hcard (S : Finset ℕ) (hS : S ∈ P) : ((T S).card : ℝ) ≤ H := by
    have hc := Finset.card_le_card (hT S hS)
    have hc' : (T S).card ≤ H := by simpa [Nat.card_Icc] using hc
    exact_mod_cast hc'
  have hsum (S : Finset ℕ) (hS : S ∈ P) :
      (∑ h ∈ T S, |primeMoment X R ell h S - primeLocalMain X R ell h S|) ≤
        (H : ℝ) * D := by
    calc
      _ ≤ ∑ _h ∈ T S, D := Finset.sum_le_sum (herr S hS)
      _ = ((T S).card : ℝ) * D := by simp
      _ ≤ (H : ℝ) * D := mul_le_mul_of_nonneg_right (hcard S hS) hD
  change |∑ S ∈ P, ∑ h ∈ T S,
      (primeMoment X R ell h S - primeLocalMain X R ell h S)| ≤ (H : ℝ) ^ k * H * D
  calc
    _ ≤ ∑ S ∈ P, |∑ h ∈ T S,
        (primeMoment X R ell h S - primeLocalMain X R ell h S)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ P, ∑ h ∈ T S,
        |primeMoment X R ell h S - primeLocalMain X R ell h S| := by
      exact Finset.sum_le_sum (fun S hS => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _S ∈ P, (H : ℝ) * D := Finset.sum_le_sum hsum
    _ = (P.card : ℝ) * ((H : ℝ) * D) := by simp
    _ ≤ (H : ℝ) ^ k * ((H : ℝ) * D) :=
      mul_le_mul_of_nonneg_right hP (mul_nonneg (Nat.cast_nonneg H) hD)
    _ = _ := by ring

/-- Uniform pointwise prime errors control the aggregated inside moment. -/
theorem inside_local_error_le (X H R k ell : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ Finset.Icc 1 H,
      |primeMoment X R ell h S - primeLocalMain X R ell h S| ≤ D) :
    |inside X H R k ell - localInside X H R k ell| ≤ (H : ℝ) ^ k * H * D := by
  classical
  rw [inside_eq_sum_primeMoments, localInside, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply sum_tuple_shift_errors_le X H R k ell (fun S => S) D hD
  · intro S hS
    exact (Finset.mem_powersetCard.mp hS).1
  · intro S hS h hh
    exact herr S hS h ((Finset.mem_powersetCard.mp hS).1 hh)

/-- Uniform pointwise prime errors control the aggregated outside moment. -/
theorem outside_local_error_le (X H R k ell : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (herr : ∀ S ∈ (Finset.Icc 1 H).powersetCard k, ∀ h ∈ Finset.Icc 1 H,
      |primeMoment X R ell h S - primeLocalMain X R ell h S| ≤ D) :
    |outside X H R k ell - localOutside X H R k ell| ≤ (H : ℝ) ^ k * H * D := by
  classical
  rw [outside_eq_sum_primeMoments, localOutside, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  apply sum_tuple_shift_errors_le X H R k ell (fun S => Finset.Icc 1 H \ S) D hD
  · intro S hS
    exact Finset.sdiff_subset
  · intro S hS h hh
    exact herr S hS h (Finset.sdiff_subset hh)

#print axioms inside_eq_sum_primeMoments
#print axioms outside_eq_sum_primeMoments
#print axioms sum_tuple_shift_errors_le
#print axioms inside_local_error_le
#print axioms outside_local_error_le

end GPY.PrimeAggregation
