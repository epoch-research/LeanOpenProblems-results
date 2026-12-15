import Mathlib

/-!
A finite sparse-observation identity for nonnegative real weights.  This
extends the integer-count identity in `Erdos975CutoffSmoothing` to smooth
weights.  It is not a number-field estimate or a proof of Erdős 975.
-/

namespace Erdos975SparseWeight975

open scoped BigOperators

variable {ι : Type*}

/-- Exact correction when comparing two nonnegative real observations. -/
theorem abs_sub_eq_add_sub_two_min (a b : ℝ) :
    |a - b| = a + b - 2 * min a b := by
  by_cases h : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · have h' : b ≤ a := le_of_not_ge h
    rw [abs_of_nonneg (sub_nonneg.mpr h'), min_eq_right h']
    ring

/-- The finite weighted identity, with no sparsity assumptions. -/
theorem sum_abs_sub_eq (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, |a i - b i|) =
      (∑ i ∈ s, a i) + (∑ i ∈ s, b i) -
        2 * ∑ i ∈ s, min (a i) (b i) := by
  calc
    _ = ∑ i ∈ s, (a i + b i - 2 * min (a i) (b i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact abs_sub_eq_add_sub_two_min (a i) (b i)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

/-- If a nonnegative weighted observation can be nonzero only when the
corresponding integer count is positive, and each expected weight is at
most `eps`, then the correction is at most `eps` times the total count. -/
theorem sparse_weight_correction_le (s : Finset ι) (a b : ι → ℝ) (N : ι → ℕ)
    (eps : ℝ) (heps : 0 ≤ eps)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ eps)
    (hzero : ∀ i ∈ s, N i = 0 → a i = 0) :
    (∑ i ∈ s, min (a i) (b i)) ≤ eps * ∑ i ∈ s, (N i : ℝ) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hn : N i = 0
  · rw [hzero i hi hn, min_eq_left (hb i hi).1, hn]
    simp
  · have hn1 : (1 : ℝ) ≤ (N i : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hmul : eps ≤ eps * (N i : ℝ) := by nlinarith
    exact (min_le_right _ _).trans ((hb i hi).2.trans hmul)

/-- Weighted sparse absolute discrepancy is close to the sum of its
nonnegative observed and expected masses.  No signed cancellation is
claimed. -/
theorem sparse_weighted_discrepancy_bounds (s : Finset ι)
    (a b : ι → ℝ) (N : ι → ℕ) (eps : ℝ) (heps : 0 ≤ eps)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ eps)
    (hzero : ∀ i ∈ s, N i = 0 → a i = 0) :
    ((∑ i ∈ s, a i) + (∑ i ∈ s, b i) -
        2 * eps * (∑ i ∈ s, (N i : ℝ))) ≤ (∑ i ∈ s, |a i - b i|) ∧
    (∑ i ∈ s, |a i - b i|) ≤ ((∑ i ∈ s, a i) + (∑ i ∈ s, b i)) := by
  have hsum := sum_abs_sub_eq s a b
  have hcorr := sparse_weight_correction_le s a b N eps heps hb hzero
  have hnonneg : 0 ≤ ∑ i ∈ s, min (a i) (b i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact le_min (ha i hi) (hb i hi).1
  constructor <;> linarith

#print axioms abs_sub_eq_add_sub_two_min
#print axioms sum_abs_sub_eq
#print axioms sparse_weight_correction_le
#print axioms sparse_weighted_discrepancy_bounds

end Erdos975SparseWeight975
