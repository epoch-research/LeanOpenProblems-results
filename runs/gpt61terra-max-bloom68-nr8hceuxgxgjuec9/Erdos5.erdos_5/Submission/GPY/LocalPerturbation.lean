import Submission.GPY.LocalAnalytic

/-!
# Perturbed normalized GPY Euler factors

A density differing from the generic residue count by `O(ρ)` changes the
normalized factor by `O_k(ρ²)`.  This elementary estimate is used for the
prime-conditioned density, whose prime denominator is `p-1` rather than `p`.
-/

open Complex Real
namespace GPY.LocalAnalytic

/-- Numerator with an arbitrary (possibly complex) local occupancy. -/
noncomputable def perturbedNumerator (k : ℕ) (v a b c : ℂ) : ℂ :=
  (1 - v * (a + b - c)) * (1 - c) ^ k

/-- Explicit coefficient controlling the effect of the occupancy perturbation. -/
noncomputable def perturbBound (k : ℕ) : ℝ :=
  3 * (2 : ℝ) ^ k / (1 / 2 : ℝ) ^ (2 * k)

theorem perturbBound_nonneg (k : ℕ) : 0 ≤ perturbBound k := by
  unfold perturbBound
  positivity

/-- A first-order perturbation of occupancy yields only a quadratic change. -/
theorem perturbed_factor_difference_le (k : ℕ) (v a b c : ℂ) (ρ D : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) (hD : 0 ≤ D)
    (ha : ‖a‖ ≤ ρ) (hb : ‖b‖ ≤ ρ) (hc : ‖c‖ ≤ ρ)
    (hv : ‖v - (k : ℂ)‖ ≤ D * ρ) :
    ‖perturbedNumerator k v a b c / denominator k a b -
      numerator k a b c / denominator k a b‖ ≤ perturbBound k * D * ρ ^ 2 := by
  have hden := denominator_norm_lower k a b (ha.trans hρ1) (hb.trans hρ1)
  have hden' : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) := by positivity
  have hsum : ‖a + b - c‖ ≤ 3 * ρ := by
    have h1 := norm_add_le a b
    have h2 := norm_sub_le (a + b) c
    linarith
  have hpow : ‖(1 - c) ^ k‖ ≤ (2 : ℝ) ^ k := by
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := norm_sub_le (1 : ℂ) c
    simp only [norm_one] at h
    linarith
  have hv' : ‖(k : ℂ) - v‖ ≤ D * ρ := by simpa only [norm_sub_rev] using hv
  have hnum : ‖((k : ℂ) - v) * (a + b - c) * (1 - c) ^ k‖ ≤
      (D * ρ) * (3 * ρ) * (2 : ℝ) ^ k := by
    simp only [norm_mul]
    gcongr
  have hupper : 0 ≤ (D * ρ) * (3 * ρ) * (2 : ℝ) ^ k := by positivity
  have hdiv := div_le_div₀ hupper hnum hden' hden
  have heq : perturbedNumerator k v a b c / denominator k a b -
      numerator k a b c / denominator k a b =
      (((k : ℂ) - v) * (a + b - c) * (1 - c) ^ k) / denominator k a b := by
    rw [← sub_div]
    unfold numerator perturbedNumerator
    congr 1
    ring
  rw [heq, norm_div]
  calc
    _ ≤ ((D * ρ) * (3 * ρ) * (2 : ℝ) ^ k) / (1 / 2 : ℝ) ^ (2 * k) := hdiv
    _ = perturbBound k * D * ρ ^ 2 := by unfold perturbBound; ring

#print axioms perturbed_factor_difference_le
end GPY.LocalAnalytic
