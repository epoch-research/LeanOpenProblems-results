import Submission.CorePoly
import Submission.LocalBounds

/-!
# Coordinatewise estimates for the bar equations

Each equation uses only the horizontal and vertical slots of its two endpoints.
The second vertical slot is reflected and the vertical slot at the axis is fixed to
zero. Summing the four sparse Jacobian contributions individually preserves repeated
indices; there is no assumption that the four chosen coordinates are distinct.
-/

namespace E97Core

noncomputable section

private theorem bar_dpos : 0 < (D : ℝ) := by exact_mod_cast D_pos
private theorem bar_kpos : 0 < (K : ℝ) := by exact_mod_cast K_pos
private theorem bar_rpos : 0 < (R : ℝ) := by exact_mod_cast R_pos

private def edgeSlots (p : Row → ℝ) (e : Row) : QuadSlots :=
  ⟨p (ix (ei e)), height p (ei e), p (ix (ej e)), (es e : ℝ) * height p (ej e)⟩

private theorem es_abs_one (e : Row) : |(es e : ℝ)| = 1 := by
  rcases es_cases e with h | h <;> rw [h] <;> norm_num

private theorem height_near {p q : Row → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |p i - q i| ≤ r) (v : Vertex) : |height p v - height q v| ≤ r := by
  by_cases hv : v = 0
  · simpa only [height, if_pos hv, sub_self, abs_zero] using hr
  · simpa only [height, if_neg hv] using h (iy v)

private theorem edgeSlots_near {p q : Row → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |p i - q i| ≤ r) (e : Row) : quadNear (edgeSlots p e) (edgeSlots q e) r := by
  dsimp only [quadNear, edgeSlots]
  refine ⟨h (ix (ei e)), height_near hr h (ei e), h (ix (ej e)), ?_⟩
  rw [← mul_sub, abs_mul, es_abs_one, one_mul]
  exact height_near hr h _

private theorem x0_ix (v : Vertex) : x0 (ix v) = (X v : ℝ) / (K : ℝ) := rfl

private theorem height_x0_eq (v : Vertex) : height x0 v = (Y v : ℝ) / (K : ℝ) := by
  by_cases hv : v = 0 <;> simp [height, Y, x0, hv]

private theorem edgeSlots_unit (hX : ∀ v : Vertex, |(X v : ℝ) / (K : ℝ)| ≤ 1)
    (hY : ∀ v : Vertex, |(Y v : ℝ) / (K : ℝ)| ≤ 1) (e : Row) : quadUnit (edgeSlots x0 e) := by
  dsimp only [quadUnit, edgeSlots]
  simp only [x0_ix, height_x0_eq, abs_mul, es_abs_one, one_mul]
  exact ⟨hX _, hY _, hX _, hY _⟩

private theorem rot_re_eq (k : ℤ) : (rot k).re = Real.cos ((k : ℝ) * angle) := by
  simp only [rot, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem rot_im_eq (k : ℤ) : (rot k).im = Real.sin ((k : ℝ) * angle) := by
  simp only [rot, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem rot_normSq_one (k : ℤ) : Complex.normSq (rot k) = 1 := by
  simp only [rot, ← Complex.ofReal_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    one_pow]

private theorem barF_localQ (p : Row → ℝ) (e : Row) : barF p e =
    localQ (rot (-ek e)).re (rot (-ek e)).im (edgeSlots p e) := by
  rw [barF, Complex.normSq_add, Complex.normSq_mul, rot_normSq_one]
  simp only [one_mul, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, localQ, edgeSlots, site, symm]
  ring

private theorem coefficients_near
    (hcos : |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ))
    (hsin : |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ)) (e : Row) :
    |(rot (-ek e)).re - (cI e : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) ∧
    |(rot (-ek e)).im - (sI e : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) := by
  rw [rot_re_eq, rot_im_eq]
  rcases ek_cases e with h | h | h <;>
    simp [cI, sI, h, bar_dpos.ne', neg_div]
  all_goals first
    | exact ⟨hcos, hsin⟩
    | exact div_nonneg (by norm_num) bar_dpos.le
    | refine ⟨hcos, ?_⟩; rwa [add_comm, ← sub_eq_add_neg, abs_sub_comm]

private theorem fmid_localQ (e : Row) : fmid e =
    localQ ((cI e : ℝ) / D) ((sI e : ℝ) / D) (edgeSlots x0 e) := by
  simp only [fmid, fI, huI, hvI, localQ, edgeSlots, x0_ix, height_x0_eq]
  push_cast
  rcases es_cases e with h | h <;> rw [h] <;> push_cast <;>
    field_simp [bar_kpos.ne', bar_dpos.ne']

private theorem sum_coord (i : Row) (w : ℝ) (p q : Row → ℝ) :
    (∑ a, (if a = i then w else 0) * (p a - q a)) = w * (p i - q i) := by
  simp [ite_mul]

private theorem sum_height_coord (i : Vertex) (w : ℝ) (p q : Row → ℝ) :
    (∑ a, (if i ≠ 0 ∧ a = iy i then w else 0) * (p a - q a)) =
      w * (height p i - height q i) := by
  by_cases hi : i = 0 <;> simp [hi, height, ite_mul]

private theorem jmid_localQJ (p q : Row → ℝ) (e : Row) :
    (∑ a, jmid e a * (p a - q a)) =
    localQJ ((cI e : ℝ) / D) ((sI e : ℝ) / D) (edgeSlots x0 e) (edgeSlots p e) (edgeSlots q e) := by
  simp only [jmid, jI, Int.cast_add, Int.cast_ite, Int.cast_zero,
    add_div, ite_div, zero_div, add_mul, Finset.sum_add_distrib, sum_coord, sum_height_coord]
  simp only [huI, hvI, localQJ, edgeSlots, x0_ix, height_x0_eq]
  push_cast
  field_simp [bar_kpos.ne', bar_dpos.ne']
  ring

/-- The integer center certificate supplies both real slot bounds used below. -/
theorem bar_slot_bounds (hcenter : ∀ a : Row, |centerI a| < K) :
    (∀ v : Vertex, |(X v : ℝ) / (K : ℝ)| ≤ 1) ∧
    (∀ v : Vertex, |(Y v : ℝ) / (K : ℝ)| ≤ 1) := by
  have bound (a : Row) : |(centerI a : ℝ) / (K : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos bar_kpos, div_le_one bar_kpos]
    exact_mod_cast (hcenter a).le
  refine ⟨fun v ↦ bound (ix v), fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [Y, hv]
  · simpa only [Y, if_neg hv] using bound (iy v)

section Bounds

variable (hcos : |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ))
    (hsin : |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ))
    (hX : ∀ v : Vertex, |(X v : ℝ) / (K : ℝ)| ≤ 1)
    (hY : ∀ v : Vertex, |(Y v : ℝ) / (K : ℝ)| ≤ 1)
include hcos hsin hX hY

/-- Error when evaluating the integer-numerator bar equation at the box center. -/
theorem bar_err_center (e : Row) : |barF x0 e - fmid e| ≤ 256 / (D : ℝ) := by
  rw [barF_localQ, fmid_localQ]
  obtain ⟨hc, hs⟩ := coefficients_near hcos hsin e
  exact (localQ_coeff_bound bar_dpos (edgeSlots_unit hX hY e) hc hs).trans
    (div_le_div_of_nonneg_right (by norm_num) bar_dpos.le)

/-- Uniform two-point remainder relative to the sparse center Jacobian. -/
theorem bar_err_diff {p q : Row → ℝ}
    (hp : ∀ i, |p i - x0 i| ≤ 1 / (R : ℝ)) (hq : ∀ i, |q i - x0 i| ≤ 1 / (R : ℝ))
    (e : Row) : |(barF p e - barF q e) - ∑ a, jmid e a * (p a - q a)| ≤
      (256 / (D : ℝ) + 256 / (R : ℝ)) * ‖p - q‖ := by
  rw [barF_localQ, barF_localQ, jmid_localQJ]
  obtain ⟨hc, hs⟩ := coefficients_near hcos hsin e
  have hc1 : |(rot (-ek e)).re| ≤ 1 := by rw [rot_re_eq]; exact Real.abs_cos_le_one _
  have hs1 : |(rot (-ek e)).im| ≤ 1 := by rw [rot_im_eq]; exact Real.abs_sin_le_one _
  have hr := one_div_nonneg.mpr bar_rpos.le
  have hn : ∀ i : Row, |p i - q i| ≤ ‖p - q‖ := fun i ↦ by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (p - q) i
  exact (localQ_twopoint_bound bar_dpos bar_rpos (norm_nonneg _) (edgeSlots_unit hX hY e)
    hc1 hs1 hc hs (edgeSlots_near hr hp e) (edgeSlots_near hr hq e)
    (edgeSlots_near (norm_nonneg _) hn e)).trans
    (mul_le_mul_of_nonneg_right (add_le_add
      (div_le_div_of_nonneg_right (by norm_num) bar_dpos.le)
      (div_le_div_of_nonneg_right (by norm_num) bar_rpos.le)) (norm_nonneg _))

end Bounds

end

end E97Core
