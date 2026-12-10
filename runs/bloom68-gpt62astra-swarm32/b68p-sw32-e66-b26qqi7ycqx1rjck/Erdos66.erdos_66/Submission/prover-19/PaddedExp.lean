import FormalConjecturesUtil

/-!
# Exponential bounds for sparse finite sums

Jensen's inequality allows us to average over just the nonzero terms, putting the
unused weight at zero. Neither the tilt nor the summands need to be nonnegative.
-/

namespace Erdos66.PaddedExp

open scoped BigOperators

/-- Padded Jensen bound when at most `m` summands on `s` are nonzero. -/
theorem exp_sum_le_padded_finset {α : Type*} (s : Finset α) (w : α → ℝ) (t : ℝ) {m : ℕ}
    (hm : 0 < m) (hcard : (s.filter (fun i ↦ w i ≠ 0)).card ≤ m) :
    Real.exp (t * ∑ i ∈ s, w i) ≤
      1 + (∑ i ∈ s, (Real.exp ((m : ℝ) * t * w i) - 1)) / (m : ℝ) := by
  classical
  let S := s.filter (fun i ↦ w i ≠ 0)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcard' : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcard
  have hsum : (∑ i ∈ S, w i) = ∑ i ∈ s, w i := Finset.sum_filter_ne_zero s
  have hsum_exp : (∑ i ∈ S, (Real.exp ((m : ℝ) * t * w i) - 1)) =
      ∑ i ∈ s, (Real.exp ((m : ℝ) * t * w i) - 1) :=
    Finset.sum_filter_of_ne fun i _ h hi ↦ h (by simp [hi])
  -- The single extra point `0` carries the mass of all `m - S.card` padding terms.
  have hJ := convexOn_exp.map_add_sum_le (t := S) (w := fun _ ↦ (m : ℝ)⁻¹)
    (v := 1 - (S.card : ℝ) / m) (p := fun i ↦ (m : ℝ) * t * w i) (q := 0)
    (fun _ _ ↦ inv_nonneg.mpr hm'.le) (by simp [div_eq_mul_inv, nsmul_eq_mul])
    (fun _ _ ↦ Set.mem_univ _) (sub_nonneg.mpr ((div_le_one hm').mpr hcard')) (Set.mem_univ _)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hJ
  have harg : (∑ i ∈ S, (m : ℝ)⁻¹ * ((m : ℝ) * t * w i)) = t * ∑ i ∈ s, w i := by
    rw [← hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [← mul_assoc, hm'.ne']
  rw [harg] at hJ
  calc
    _ ≤ _ := hJ
    _ = _ := by
      rw [← hsum_exp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_mul_inv]
      ring

/-- Padded Jensen bound with both sums taken over the whole finite type. -/
theorem exp_sum_le_padded {α : Type*} [Fintype α] (w : α → ℝ) (t : ℝ) {m : ℕ}
    (hm : 0 < m) (hcard : (Finset.univ.filter (fun i ↦ w i ≠ 0)).card ≤ m) :
    Real.exp (t * ∑ i, w i) ≤ 1 + (∑ i, (Real.exp ((m : ℝ) * t * w i) - 1)) / (m : ℝ) :=
  exp_sum_le_padded_finset Finset.univ w t hm hcard

/-- On `[-δ, δ]`, the centered exponential remainder is at most `(exp δ - 1) * |z|`.
The hypothesis on `|z|` already implies `0 ≤ δ`. -/
theorem exp_le_centered_envelope {z δ : ℝ} (hz : |z| ≤ δ) :
    Real.exp z ≤ 1 + z + (Real.exp δ - 1) * |z| := by
  have hdiff : |Real.exp z - 1| ≤ Real.exp δ - 1 := by
    apply abs_le.mpr
    constructor
    · linarith [Real.add_one_le_exp z, Real.add_one_le_exp δ, (abs_le.mp hz).1]
    · linarith [Real.exp_le_exp.mpr (abs_le.mp hz).2]
  have htan := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_nonneg z)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htan
  calc
    Real.exp z ≤ 1 + z + (Real.exp z - 1) * z := by linarith only [htan]
    _ ≤ 1 + z + |Real.exp z - 1| * |z| := add_le_add le_rfl (by
      simpa only [abs_mul] using le_abs_self ((Real.exp z - 1) * z))
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiff (abs_nonneg z))

end Erdos66.PaddedExp
