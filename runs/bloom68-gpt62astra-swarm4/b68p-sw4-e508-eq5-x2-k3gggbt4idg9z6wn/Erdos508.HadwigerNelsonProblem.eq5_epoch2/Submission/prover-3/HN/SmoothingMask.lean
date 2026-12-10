import Submission.HN.Circle
import Submission.HN.Transition

/-! # Energy under cut weights and finite clipped-sum masks

The two clippings are contractions on the real line. The only losses are
`δ⁻²` from the affine rescaling and at most two factors of the number of inks.
-/

namespace HN.Smoothing
open Transition MeasureTheory Finset Set
open scoped ENNReal

private lemma cut_increment_sq (q : Ink → Plane → ℝ) (δ : ℝ) (i : Ink) (z y : Plane) :
    (cutWeight q δ i z - cutWeight q δ i y)^2 ≤ (q i z - q i y)^2 / δ^2 := by
  have hl := abs_max_sub_max_le_abs (1 - q i z / δ) (1 - q i y / δ) 0
  rw [show (1 - q i z / δ) - (1 - q i y / δ) = -((q i z - q i y) / δ) by ring,
    abs_neg] at hl
  have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
  simpa only [cutWeight, max_comm (0:ℝ), sq_abs, div_pow] using hs

private lemma mask_increment_sq (q : Ink → Plane → ℝ) (δ : ℝ) (A : Finset Ink)
    (z y : Plane) : (sumMask (cutWeight q δ) A z - sumMask (cutWeight q δ) A y)^2 ≤
      (5 / δ^2) * ∑ i : Ink, (q i z - q i y)^2 := by
  let w := cutWeight q δ
  have hs : (sumMask w A z - sumMask w A y)^2 ≤ (∑ i ∈ A, (w i z - w i y))^2 := by
    have hl := abs_min_sub_min_le_max (1:ℝ) (∑ i ∈ A, w i z) 1 (∑ i ∈ A, w i y)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (_ : ℝ))] at hl
    simpa only [sumMask, sum_sub_distrib, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hcard : (A.card : ℝ) ≤ 5 := by exact_mod_cast card_le_univ A
  calc
    _ ≤ (∑ i ∈ A, (w i z - w i y))^2 := hs
    _ ≤ (A.card : ℝ) * ∑ i ∈ A, (w i z - w i y)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ 5 * ∑ i ∈ A, ((q i z - q i y)^2 / δ^2) := by
      gcongr with i hi
      exact cut_increment_sq q δ i z y
    _ ≤ 5 * ∑ i : Ink, ((q i z - q i y)^2 / δ^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg (subset_univ A)
      intros; positivity
    _ = _ := by rw [← sum_div]; ring

private lemma kernel_nonneg (g : Plane → ℝ) (p : Plane × Plane) : 0 ≤ kernel g p := by
  unfold kernel; positivity

private lemma kernel_mask_le (q : Ink → Plane → ℝ) (δ : ℝ) (A : Finset Ink)
    (p : Plane × Plane) : kernel (sumMask (cutWeight q δ) A) p ≤
      (5 / δ^2) * ∑ i : Ink, kernel (q i) p := by
  unfold kernel
  apply (div_le_div_of_nonneg_right (mask_increment_sq q δ A p.1 p.2) (by positivity)).trans_eq
  rw [← sum_div]; ring

/-- A useful transfer statement independent of circular averaging. -/
theorem energy_mask_le (q : Ink → Plane → ℝ) (hm : ∀ i, Measurable (q i)) (δ : ℝ)
    (A : Finset Ink) : energy (sumMask (cutWeight q δ) A) ≤
      ENNReal.ofReal (5 / δ^2) * ∑ i : Ink, energy (q i) := by
  have hm' (i : Ink) : Measurable fun p ↦ ENNReal.ofReal (kernel (q i) p) := by fun_prop [kernel]
  calc
    _ ≤ ∫⁻ p in pairs, ENNReal.ofReal (5 / δ^2) * ∑ i : Ink, ENNReal.ofReal (kernel (q i) p) ∂vol₂ := by
      apply lintegral_mono
      intro p
      dsimp only
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ kernel_nonneg (q i) p),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (kernel_mask_le q δ A p)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun i _ ↦ hm' i]
      rfl

end HN.Smoothing
