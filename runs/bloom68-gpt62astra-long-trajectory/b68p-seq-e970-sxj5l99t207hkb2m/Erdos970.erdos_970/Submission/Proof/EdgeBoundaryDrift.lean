import Submission.Proof.EdgeBoundaryPrime

/-! # First-moment drift of the forward benchmark

The mean log displacement of the normalized spline is `3h/2`. Bracketing
`1/(L+u)` between its tangent at zero and its chord on `[0,3h]` retains
that mean. In particular the `h/L` displacement of a forward kernel is
not just a pessimistic absolute-value estimate. The arithmetic error
remains `C/h` in relative leading units, not a secondary-scale theorem.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real MeasureTheory Parity
noncomputable section

private theorem max_neg (u : ℝ) : max 0 (-u) = max 0 u - u := by
  rcases le_total 0 u with hu | hu <;> simp [*]

theorem tent_reflect (h x : ℝ) : tent h (2*h-x) = tent h x := by
  unfold tent
  rw [show 2*h-x-2*h = -x by ring, show 2*h-x-h = -(x-h) by ring,
    show 2*h-x = -(x-2*h) by ring, max_neg, max_neg, max_neg]
  ring

theorem integral_tent_first {h : ℝ} (hh : 0 ≤ h) : (∫ x in 0..2*h, tent h x * x) = h^3 := by
  have hs := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*h)
    (fun x : ℝ => tent h x * x) (2*h)
  have hc := (continuous_tent h).intervalIntegrable (μ := volume) 0 (2*h)
  have hi : IntervalIntegrable (fun x => tent h x * x) volume 0 (2*h) :=
    ((continuous_tent h).mul continuous_id).intervalIntegrable ..
  simp only [tent_reflect, sub_self, sub_zero, mul_sub, intervalIntegral.integral_sub (hc.mul_const _) hi,
    intervalIntegral.integral_mul_const, integral_tent_mass hh] at hs
  linarith only [hs]

/-- Tangent and chord for the log-prime density. -/
private theorem inverse_brackets {L H u : ℝ} (hL : 0 < L) (hu : 0 ≤ u) (huH : u ≤ H) :
    1/L - u/(L*L) ≤ (L+u)⁻¹ ∧ (L+u)⁻¹ ≤ 1/L - u/(L*(L+H)) := by
  have hLu := add_pos_of_pos_of_nonneg hL hu
  have hLH := add_pos_of_pos_of_nonneg hL (hu.trans huH)
  have hrep : (L+u)⁻¹ = 1/L - u/(L*(L+u)) := by field_simp; ring
  rw [hrep]; constructor <;> apply sub_le_sub_left
  · apply div_le_div_of_nonneg_left hu (mul_pos hL hL)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hu) hL.le
  · apply div_le_div_of_nonneg_left hu (mul_pos hL hLu)
    exact mul_le_mul_of_nonneg_left (add_le_add_right huH L) hL.le

private def bandLine (L D a b : ℝ) := (b-a)/L - (b^2-a^2)/(2*D)

private theorem integral_line (L D a b : ℝ) :
    (∫ u in a..b, 1/L - u/D) = bandLine L D a b := by
  have hd : IntervalIntegrable (fun u : ℝ => u/D) volume a b :=
    (continuous_id.intervalIntegrable ..).div_const D
  rw [intervalIntegral.integral_sub intervalIntegrable_const hd,
    intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
  unfold bandLine; ring

/-- Partial summation error charged once on a band; both affine comparison
integrals keep the band's actual mean displacement. -/
private theorem band_lines {L H a b : ℝ} (hcut : 2 ≤ exp L) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ H) :
    bandLine L (L*L) a b - primeReciprocalConst/L ≤ recipBand (exp (L+a)) (exp (L+b)) ∧
    recipBand (exp (L+a)) (exp (L+b)) ≤ bandLine L (L*(L+H)) a b + primeReciprocalConst/L := by
  have hL := one_lt_exp_iff.mp (one_lt_two.trans_le hcut)
  have hc : ContinuousOn (fun u : ℝ => (L+u)⁻¹) (Set.Icc a b) := by
    intro u hu
    have hLu := add_pos_of_pos_of_nonneg hL (ha.trans hu.1)
    fun_prop (disch := positivity)
  have hlin (D : ℝ) : IntervalIntegrable (fun u : ℝ => 1/L - u/D) volume a b :=
    (continuous_const.sub (continuous_id.div_const D)).intervalIntegrable ..
  have lo := intervalIntegral.integral_mono_on hab (hlin (L*L)) (hc.intervalIntegrable_of_Icc hab)
    (fun u hu => (inverse_brackets hL (ha.trans hu.1) (hu.2.trans hb)).1)
  have hi := intervalIntegral.integral_mono_on hab (hc.intervalIntegrable_of_Icc hab) (hlin (L*(L+H)))
    (fun u hu => (inverse_brackets hL (ha.trans hu.1) (hu.2.trans hb)).2)
  have he := abs_le.mp (prime_reciprocal_interval_bound
    (hcut.trans (exp_le_exp.mpr (le_add_of_nonneg_right ha))) (exp_le_exp.mpr (add_le_add_right hab L)))
  simp only [log_exp] at he
  rw [intervalIntegral.integral_comp_add_left (fun v : ℝ => v⁻¹), integral_inv_of_pos
    (add_pos_of_pos_of_nonneg hL ha) (add_pos_of_pos_of_nonneg hL (ha.trans hab)), integral_line] at lo hi
  have hC := div_le_div_of_nonneg_left primeReciprocalConst_pos.le hL (le_add_of_nonneg_right ha)
  unfold recipBand primeBand
  exact ⟨by linarith only [he.1,lo,hC], by linarith only [he.2,hi,hC]⟩

private theorem integral_affine_tent {h : ℝ} (hh : 0 ≤ h) (A B : ℝ) :
    (∫ x in 0..2*h, tent h x * (A+B*x)) = A*h^2 + B*h^3 := by
  have hc := (continuous_tent h).intervalIntegrable (μ := volume) 0 (2*h)
  have hi : IntervalIntegrable (fun x => tent h x * x) volume 0 (2*h) :=
    ((continuous_tent h).mul continuous_id).intervalIntegrable ..
  simp_rw [mul_add, show ∀ x : ℝ, tent h x * (B*x) = tent h x * x * B by intro; ring]
  rw [intervalIntegral.integral_add (hc.mul_const _) (hi.mul_const _), intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, integral_tent_mass hh, integral_tent_first hh]; ring

private theorem integral_band_line {h : ℝ} (hh : 0 ≤ h) (L D E : ℝ) :
    (∫ x in 0..2*h, tent h x * (bandLine L D (2*h-x) (3*h-x) + E)) =
      h^3/L - 3*h^4/(2*D) + h^2*E := by
  have he (x : ℝ) : bandLine L D (2*h-x) (3*h-x) + E = (h/L - 5*h^2/(2*D) + E) + (h/D)*x := by
    unfold bandLine; ring
  simp_rw [he]
  rw [integral_affine_tent hh]; ring

/-- A forward shift has mean `3h/2`, never zero. Up to the arithmetic
`C/h` error, the actual odd prime mass has precisely this negative first
variation, with relative Taylor remainder `O((h/log t)^2)`. -/
theorem odd_prime_drift {h t : ℝ} (hh : 0 < h) (ht : 2 ≤ t) :
    2*t/log t * (1 - 3*h/(2*log t) - primeReciprocalConst/h) ≤
      (∑ q ∈ windowPrimes h t, parityWeight (-1) h t q) ∧
    (∑ q ∈ windowPrimes h t, parityWeight (-1) h t q) ≤
      2*t/log t * (1 - 3*h/(2*(log t+3*h)) + primeReciprocalConst/h) := by
  let L := log t
  let C := primeReciprocalConst
  have ht₀ := (by norm_num : (0 : ℝ) < 2).trans_le ht
  have hL : 0 < L := log_pos (one_lt_two.trans_le ht)
  have hL' : 0 < L+3*h := by positivity
  have hcut : 2 ≤ exp L := by simpa [L, exp_log ht₀] using ht
  have hpt (x : ℝ) (hx : x ∈ Set.Icc 0 (2*h)) := band_lines (H := 3*h) (a := 2*h-x) (b := 3*h-x) hcut
    (by linarith only [hx.2]) (by linarith only [hh]) (by linarith only [hx.1])
  have hk (D E : ℝ) : IntervalIntegrable (fun x => tent h x * (bandLine L D (2*h-x) (3*h-x) + E))
      volume 0 (2*h) := by unfold bandLine; apply Continuous.intervalIntegrable; exact (continuous_tent h).mul (by fun_prop)
  have compare (x : ℝ) (hx : x ∈ Set.Icc 0 (2*h)) :
      tent h x * (bandLine L (L*L) (2*h-x) (3*h-x) + -(C/L)) ≤ primeSlice h t x ∧
      primeSlice h t x ≤ tent h x * (bandLine L (L*(L+3*h)) (2*h-x) (3*h-x) + C/L) := by
    rw [primeSlice_eq ht₀ hx]
    simpa only [L, C, ← add_sub_assoc, ← sub_eq_add_neg] using
      And.intro (mul_le_mul_of_nonneg_left (hpt x hx).1 (tent_nonneg hh.le _))
        (mul_le_mul_of_nonneg_left (hpt x hx).2 (tent_nonneg hh.le _))
  have lo := intervalIntegral.integral_mono_on (by positivity) (hk (L*L) (-(C/L)))
    (primeSlice_intervalIntegrable h t) fun x hx => (compare x hx).1
  have hi := intervalIntegral.integral_mono_on (by positivity) (primeSlice_intervalIntegrable h t)
    (hk (L*(L+3*h)) (C/L)) fun x hx => (compare x hx).2
  rw [integral_band_line hh.le] at lo hi
  rw [odd_prime_sum_eq, ← integral_primeSlice hh.le]
  have hscale : 0 ≤ 2*t/h^3 := by positivity
  change 2*t/L * (1-3*h/(2*L)-C/h) ≤ _ ∧ _ ≤ 2*t/L * (1-3*h/(2*(L+3*h))+C/h)
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo hscale)
    field_simp; ring
  · refine (mul_le_mul_of_nonneg_left hi hscale).trans_eq ?_
    field_simp

end
end Erdos970.Research.Brun.Edge.Boundary
