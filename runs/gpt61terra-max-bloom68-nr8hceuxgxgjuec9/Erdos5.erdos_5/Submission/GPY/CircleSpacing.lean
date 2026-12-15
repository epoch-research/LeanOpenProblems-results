import Submission.GPY.SeparatedHarmonic

/-!
# Harmonic row sums for circularly separated frequencies

A finite set of points in `[0,1)` with circular separation at least `1/D`
has reciprocal-distance row sums at most `4D(1+log D)`.  The proof partitions
points into four orientation/near-or-far classes; within each class the
circular distances themselves are separated, so the separated harmonic
estimate applies.  The constant is intentionally nonoptimal.
-/

open Finset
open scoped BigOperators

namespace GPY.CircleSpacing

open GPY.ExponentialKernel GPY.SeparatedHarmonic

/-- On the same side of an anchor, taking absolute differences from the
anchor preserves mutual distances. -/
theorem abs_abs_sub_abs_of_same_side (a b c : ℝ)
    (hside : (b ≤ a ∧ c ≤ a) ∨ (a ≤ b ∧ a ≤ c)) :
    abs (abs (a - b) - abs (a - c)) = abs (b - c) := by
  rcases hside with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (sub_nonneg.mpr hc)]
    have h : a - b - (a - c) = -(b - c) := by ring
    rw [h, abs_neg]
  · rw [abs_of_nonpos (sub_nonpos.mpr hb), abs_of_nonpos (sub_nonpos.mpr hc)]
    have h : -(a - b) - -(a - c) = b - c := by ring
    rw [h]

/-- Points on the same side of the anchor and in the same near/far half have
circular distances from the anchor separated by their ordinary distance. -/
theorem abs_circleDistance_sub_of_same_quadrant (a b c : ℝ)
    (hside : (b ≤ a ∧ c ≤ a) ∨ (a ≤ b ∧ a ≤ c))
    (hhalf : (|a - b| ≤ 1 / 2 ∧ |a - c| ≤ 1 / 2) ∨
      (1 / 2 ≤ |a - b| ∧ 1 / 2 ≤ |a - c|)) :
    |circleDistance (a - b) - circleDistance (a - c)| = |b - c| := by
  have hside' := abs_abs_sub_abs_of_same_side a b c hside
  rcases hhalf with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · have hb' : circleDistance (a - b) = |a - b| := by
      unfold circleDistance
      exact min_eq_left (by linarith)
    have hc' : circleDistance (a - c) = |a - c| := by
      unfold circleDistance
      exact min_eq_left (by linarith)
    simpa only [hb', hc'] using hside'
  · have hb' : circleDistance (a - b) = 1 - |a - b| := by
      unfold circleDistance
      exact min_eq_right (by linarith)
    have hc' : circleDistance (a - c) = 1 - |a - c| := by
      unfold circleDistance
      exact min_eq_right (by linarith)
    rw [hb', hc']
    have heq : (1 - |a - b|) - (1 - |a - c|) = -(|a - b| - |a - c|) := by ring
    rw [heq, abs_neg]
    exact hside'

/-- Differences of two points in `[0,1)` have absolute value at most one. -/
theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a < 1) (hb : 0 ≤ b ∧ b < 1) :
    |a - b| ≤ 1 := by
  apply abs_le.mpr
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

/-- A uniform reciprocal circular-distance bound for each row. -/
theorem circular_reciprocal_row_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ)
    (D : ℕ) (hD : 0 < D)
    (hrange : ∀ i ∈ s, 0 ≤ α i ∧ α i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      1 ≤ (D : ℝ) * circleDistance (α i - α j))
    (i : ι) (hi : i ∈ s) :
    (∑ j ∈ s.erase i, 1 / circleDistance (α i - α j)) ≤
      4 * (D : ℝ) * (1 + Real.log D) := by
  classical
  let d : ι → ℝ := fun j => circleDistance (α i - α j)
  let color : ι → Bool × Bool := fun j =>
    (decide (α j ≤ α i), decide (|α i - α j| ≤ 1 / 2))
  let f : ι → ℝ := fun j => 1 / d j
  have hDnonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hgroup (c : Bool × Bool) :
      (∑ j ∈ (s.erase i).filter (fun j => color j = c), f j) ≤
        (D : ℝ) * (1 + Real.log D) := by
    let T := (s.erase i).filter (fun j => color j = c)
    have hsub : T ⊆ s.erase i := Finset.filter_subset _ _
    have hsepT : ∀ j ∈ T, ∀ k ∈ T, j ≠ k → 1 ≤ (D : ℝ) * |d j - d k| := by
      intro j hj k hk hjk
      have hj' := Finset.mem_erase.mp (hsub hj)
      have hk' := Finset.mem_erase.mp (hsub hk)
      have hcj : color j = c := (Finset.mem_filter.mp hj).2
      have hck : color k = c := (Finset.mem_filter.mp hk).2
      have hcjk : color j = color k := hcj.trans hck.symm
      have hsideiff : (α j ≤ α i ↔ α k ≤ α i) := by
        apply decide_eq_decide.mp
        exact congrArg Prod.fst hcjk
      have hhalfiff : (|α i - α j| ≤ 1 / 2 ↔ |α i - α k| ≤ 1 / 2) := by
        apply decide_eq_decide.mp
        exact congrArg Prod.snd hcjk
      have hside : (α j ≤ α i ∧ α k ≤ α i) ∨ (α i ≤ α j ∧ α i ≤ α k) := by
        by_cases h : α j ≤ α i
        · exact Or.inl ⟨h, hsideiff.mp h⟩
        · exact Or.inr ⟨le_of_not_ge h, le_of_not_ge (fun h' => h (hsideiff.mpr h'))⟩
      have hhalf : (|α i - α j| ≤ 1 / 2 ∧ |α i - α k| ≤ 1 / 2) ∨
          (1 / 2 ≤ |α i - α j| ∧ 1 / 2 ≤ |α i - α k|) := by
        by_cases h : |α i - α j| ≤ 1 / 2
        · exact Or.inl ⟨h, hhalfiff.mp h⟩
        · exact Or.inr ⟨le_of_not_ge h, le_of_not_ge (fun h' => h (hhalfiff.mpr h'))⟩
      have heq : |d j - d k| = |α j - α k| :=
        abs_circleDistance_sub_of_same_quadrant (α i) (α j) (α k) hside hhalf
      have hle : circleDistance (α j - α k) ≤ |α j - α k| := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_left hle hDnonneg
      rw [heq]
      exact (hsep j hj'.2 k hk'.2 hjk).trans hmul
    have hminT : ∀ j ∈ T, 1 ≤ (D : ℝ) * d j := by
      intro j hj
      have hj' := Finset.mem_erase.mp (hsub hj)
      exact hsep i hi j hj'.2 (Ne.symm hj'.1)
    have hmaxT : ∀ j ∈ T, d j ≤ 1 := by
      intro j hj
      have hj' := Finset.mem_erase.mp (hsub hj)
      exact (min_le_left _ _).trans (abs_sub_le_one (hrange i hi) (hrange j hj'.2))
    exact reciprocal_sum_le T d D hD hminT hmaxT hsepT
  calc
    _ = ∑ c : Bool × Bool, ∑ j ∈ (s.erase i).filter (fun j => color j = c), f j := by
      symm
      exact Finset.sum_fiberwise _ color f
    _ ≤ ∑ _c : Bool × Bool, (D : ℝ) * (1 + Real.log D) := by
      apply Finset.sum_le_sum
      intro c hc
      exact hgroup c
    _ = 4 * (D : ℝ) * (1 + Real.log D) := by
      simp [Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
      ring

#print axioms abs_circleDistance_sub_of_same_quadrant
#print axioms circular_reciprocal_row_le

end GPY.CircleSpacing
