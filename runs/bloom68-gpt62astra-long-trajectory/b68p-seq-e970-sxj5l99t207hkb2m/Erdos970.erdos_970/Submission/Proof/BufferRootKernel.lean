import Submission.Proof.BufferDefs

/-! # Testing a finite measure with centered boxes

`layer k` is the k-fold primitive of the inclusive prefix of a finite
weighted set of log heights. A quadratic prefix `t²/2` has box density
exactly the box center. A uniform prefix error `E` costs `2E/h` in the
first difference, and no more in any of the subsequent positive averages.
-/
namespace Erdos970.Research.Brun.Edge.Buffer.Root
open Finset Real MeasureTheory Function Parity Tower
open scoped fwdDiff
noncomputable section

variable {ι : Type*}

/-- Clipped divided-power moments, with all atoms retained in a fixed finite set. -/
def layer (S : Finset ι) (x w : ι → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ S, w i * ramp k (t - x i)

theorem layer_zero (S : Finset ι) (x w : ι → ℝ) (t : ℝ) :
    layer S x w 0 t = ∑ i ∈ S with x i ≤ t, w i := by
  rw [layer, sum_filter]
  exact sum_congr rfl fun i _ => by by_cases hi : x i ≤ t <;> simp [ramp, sub_nonneg, hi]

theorem layer_eq_zero (S : Finset ι) (x w : ι → ℝ) (k : ℕ) {t : ℝ}
    (ht : ∀ i ∈ S, t < x i) : layer S x w k t = 0 :=
  sum_eq_zero fun i hi => by simp [ramp, sub_nonneg, (ht i hi).not_ge]

private theorem ramp_int (k : ℕ) (a b : ℝ) : IntervalIntegrable (ramp k) volume a b := by
  change IntervalIntegrable ((Set.Ici 0).indicator (basis k)) volume a b
  exact intervalIntegrable_iff.mpr (((continuous_basis k).intervalIntegrable a b).def'.indicator measurableSet_Ici)

private theorem ramp_primitive (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ v in a..b, ramp k v) = ramp (k+1) b - ramp (k+1) a := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  change (∫ v in Set.Icc a b, (Set.Ici 0).indicator (basis k) v) = _
  rw [setIntegral_indicator measurableSet_Ici,
    show Set.Icc a b ∩ Set.Ici 0 = Set.Icc (max a 0) b by ext v; simp [Set.mem_Icc]; tauto]
  by_cases hb : 0 ≤ b
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (max_le hab hb),
      ← intervalIntegral.integral_interval_sub_left ((continuous_basis k).intervalIntegrable 0 b)
        ((continuous_basis k).intervalIntegrable 0 (max a 0)), integral_basis, integral_basis]
    by_cases ha : 0 ≤ a
    · simp [ramp, hb, ha]
    · simp [ramp, hb, ha, max_eq_right (le_of_not_ge ha), basis]
  · rw [Set.Icc_eq_empty_of_lt ((lt_of_not_ge hb).trans_le (le_max_right ..))]
    simp [ramp, hb, show ¬0 ≤ a from fun ha => hb (ha.trans hab)]

private theorem term_int (k : ℕ) (d a b : ℝ) : IntervalIntegrable (fun v => ramp k (v-d)) volume a b := by
  simp only [sub_eq_add_neg]
  exact (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr (ramp_int ..)

theorem layer_int (S : Finset ι) (x w : ι → ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (layer S x w k) volume a b := by
  have he : layer S x w k = ∑ i ∈ S, fun v => w i * ramp k (v-x i) := by
    funext v; rw [Finset.sum_apply]; rfl
  rw [he]; exact IntervalIntegrable.sum _ fun i _ => (term_int ..).const_mul (w i)

theorem integral_layer (S : Finset ι) (x w : ι → ℝ) (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    (∫ v in a..b, layer S x w k v) = layer S x w (k+1) b - layer S x w (k+1) a := by
  unfold layer
  rw [intervalIntegral.integral_finsetSum (fun i _ => (term_int k (x i) a b).const_mul (w i)),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, ← mul_sub]
  congr 1
  simp only [sub_eq_add_neg, intervalIntegral.integral_comp_add_right]
  exact ramp_primitive k (add_le_add_left hab _)

/-- Normalized spline test, parameterized by its *left knot* `u`. -/
def box (S : Finset ι) (x w : ι → ℝ) (k : ℕ) (h u : ℝ) : ℝ :=
  diff (k+1) h (layer S x w k) u / h^(k+1)

theorem box_eq (S : Finset ι) (x w : ι → ℝ) (k : ℕ) (h u : ℝ) :
    box S x w k h u = ∑ i ∈ S, w i * spline k h (x i - (u + radius k h)) := by
  unfold box diff layer
  simp only [mul_sum]; rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [spline, diff, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [show -radius k h - (x i - (u + radius k h)) + m*h = u+m*h-x i by ring]; ring

private theorem step_diff (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    diff (k+1) h f u = diff k h f (u+h) - diff k h f u := by
  have hd (m : ℕ) (v : ℝ) : diff m h f v = ((fwdDiff h)^[m] f) v := by
    simp [diff, signCoeff, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, nsmul_eq_mul]
  simp only [hd, Function.iterate_succ_apply', fwdDiff]

private theorem shifted_int (S : Finset ι) (x w : ι → ℝ) (k : ℕ) (a b d : ℝ) :
    IntervalIntegrable (fun v => layer S x w k (v+d)) volume a b :=
  (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr (layer_int ..)

private theorem box_int (S : Finset ι) (x w : ι → ℝ) (k : ℕ) (h a b : ℝ) :
    IntervalIntegrable (box S x w k h) volume a b := by
  apply IntervalIntegrable.div_const
  have he : diff (k+1) h (layer S x w k) = ∑ i ∈ range (k+2),
      fun v => signCoeff (k+1) i * layer S x w k (v+i*h) := by funext v; rw [Finset.sum_apply]; rfl
  rw [he]; exact IntervalIntegrable.sum _ fun i _ => (shifted_int ..).const_mul (signCoeff (k+1) i)

/-- Every subsequent difference is an actual positive average of the preceding test. -/
private theorem box_succ (S : Finset ι) (x w : ι → ℝ) (k : ℕ) {h : ℝ} (hh : 0 ≤ h) (u : ℝ) :
    box S x w (k+1) h u = (∫ v in u..u+h, box S x w k h v) / h := by
  have hint (i : ℕ) := (shifted_int S x w k u (u+h) (i*h)).const_mul (signCoeff (k+1) i)
  have prim (i : ℕ) := integral_layer S x w k (add_le_add_left (le_add_of_nonneg_right (a := u) hh) (i*h))
  rw [box, step_diff]
  simp only [box, diff, intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun i _ => hint i),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
    prim, mul_sub, sum_sub_distrib,
    div_div, pow_succ]

/-- Testing a quadratic prefix. The entire knot interval must lie in `[0,U]`;
there is no uniformity assumption on the prefix outside that interval. -/
theorem box_estimate (S : Finset ι) (x w : ι → ℝ) {U E h : ℝ} (hh : 0 < h)
    (he : ∀ t, 0 ≤ t → t ≤ U → |layer S x w 0 t - t^2/2| ≤ E) (k : ℕ) :
    ∀ {u : ℝ}, 0 ≤ u → u + ((k+1:ℕ):ℝ)*h ≤ U →
      |box S x w k h u - (u+radius k h)| ≤ 2*E/h := by
  induction k with
  | zero =>
    intro u hu htop
    simp only [Nat.zero_add, Nat.cast_one, one_mul] at htop
    have h₁ := abs_le.mp (he u hu (by linarith))
    have h₂ := abs_le.mp (he (u+h) (by positivity) htop)
    have hbox : box S x w 0 h u = (layer S x w 0 (u+h) - layer S x w 0 u)/h := by
      rw [box, step_diff]; simp [diff, signCoeff]
    rw [hbox, div_sub' hh.ne', abs_div, abs_of_pos hh]
    apply div_le_div_of_nonneg_right _ hh.le
    simp only [radius, Nat.zero_add, Nat.cast_one, one_mul]
    exact abs_le.mpr ⟨by linarith only [h₁.2,h₂.1], by linarith only [h₁.1,h₂.2]⟩
  | succ k ih =>
    intro u hu htop
    have ha : u ≤ u+h := le_add_of_nonneg_right hh.le
    let f := fun v : ℝ => v + radius k h
    have hf : Continuous f := continuous_id.add continuous_const
    have havg : (∫ v in u..u+h, f v) / h = u + radius (k+1) h := by
      simp only [f, intervalIntegral.integral_add (f := fun v : ℝ => v) (g := fun _ => radius k h)
        (continuous_id.intervalIntegrable ..) intervalIntegrable_const, integral_id,
        intervalIntegral.integral_const, smul_eq_mul]
      simp only [radius, Nat.cast_add, Nat.cast_one]
      field_simp; ring
    have e := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u+h)
      (f := fun v => box S x w k h v - f v) (C := 2*E/h) (fun v hv => by
        rw [Set.uIoc_of_le ha] at hv
        apply ih (hu.trans hv.1.le)
        simp only [Nat.cast_add, Nat.cast_one] at htop ⊢
        linarith only [htop,hv.2])
    rw [intervalIntegral.integral_sub (box_int ..) (hf.intervalIntegrable ..), Real.norm_eq_abs,
      add_sub_cancel_left, abs_of_pos hh] at e
    rw [box_succ S x w k hh.le, ← havg, ← sub_div, abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr e

end
end Erdos970.Research.Brun.Edge.Buffer.Root
