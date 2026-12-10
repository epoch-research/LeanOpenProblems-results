import Submission.Proof.BufferDefs

/-! # The centered first log moment of a full Mangoldt window

The `k`th difference of the `k`th primitive, normalized by `h^k`,
averages the sharp prefix over `k` boxes. Thus a bounded discrepancy for
that prefix remains bounded, and the affine main term is evaluated at the
center. A finite-difference product rule then controls the first centered
log moment. None of these estimates is for a clipped spline.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real MeasureTheory Function Parity Tower
open scoped ArithmeticFunction fwdDiff
noncomputable section

private theorem step_diff (k : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    diff (k+1) h f u = diff k h f (u+h) - diff k h f u := by
  have hd (m : ℕ) (x : ℝ) : diff m h f x = ((fwdDiff h)^[m] f) x := by
    simp [diff, signCoeff, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul, nsmul_eq_mul]
  simp only [hd, Function.iterate_succ_apply', fwdDiff]

/-- Normalized `k`th difference of the `k`th primitive of a log prefix. -/
private def boxMean (a : ℕ → ℝ) (k : ℕ) (h u : ℝ) : ℝ :=
  diff k h (moment a k) u / h^k

private theorem shifted_int (a : ℕ → ℝ) (k : ℕ) {u v w : ℝ} (hu : 0 ≤ u+w) (hv : 0 ≤ v+w) :
    IntervalIntegrable (fun x => moment a k (x+w)) volume u v :=
  (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr
    ((moment_intervalIntegrable a k hu).symm.trans (moment_intervalIntegrable a k hv))

private theorem boxMean_int (a : ℕ → ℝ) (k : ℕ) {h u v : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    IntervalIntegrable (boxMean a k h) volume u v := by
  apply IntervalIntegrable.div_const
  change IntervalIntegrable (fun x => ∑ i ∈ range (k+1), signCoeff k i * moment a k (x+i*h)) volume u v
  have he : (fun x : ℝ => ∑ i ∈ range (k+1), signCoeff k i * moment a k (x+i*h)) =
      ∑ i ∈ range (k+1), fun x : ℝ => signCoeff k i * moment a k (x+i*h) := by
    funext x; rw [Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum _ fun i _ => (shifted_int a k (u := u) (v := v)
    (w := i*h) (by positivity) (by positivity)).const_mul _

private theorem boxMean_succ (a : ℕ → ℝ) (k : ℕ) {h u : ℝ} (hh : 0 ≤ h) (hu : 0 ≤ u) :
    boxMean a (k+1) h u = (∫ v in u..u+h, boxMean a k h v) / h := by
  have hint (i : ℕ) : IntervalIntegrable (fun x => moment a k (x+i*h)) volume u (u+h) :=
    shifted_int a k (by positivity) (by positivity)
  have prim (i : ℕ) : (∫ v in u+i*h..u+h+i*h, moment a k v) =
      moment a (k+1) (u+h+i*h) - moment a (k+1) (u+i*h) := by
    rw [← integral_moment a k (by positivity : 0 ≤ u+h+i*h),
      ← integral_moment a k (by positivity : 0 ≤ u+i*h), intervalIntegral.integral_interval_sub_left
        (moment_intervalIntegrable a k (by positivity)) (moment_intervalIntegrable a k (by positivity))]
  rw [boxMean, step_diff]
  simp only [boxMean, diff, intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum (fun i _ => (hint i).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right, prim,
    mul_sub, sum_sub_distrib, div_div, pow_succ]

/-- Bounded log-prefix discrepancy survives any number of box averages,
with the *same* bound and the exact center of the translated affine function. -/
private theorem boxMean_estimate (a : ℕ → ℝ) {B : ℝ}
    (hB : ∀ u, 0 ≤ u → |moment a 0 u - u| ≤ B) (k : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ {u : ℝ}, 0 ≤ u → |boxMean a k h u - (u + k*h/2)| ≤ B := by
  induction k with
  | zero => intro u hu; simpa [boxMean, diff, signCoeff] using hB u hu
  | succ k ih =>
    intro u hu
    have ha := le_add_of_nonneg_right (a := u) hh.le
    let f := fun v : ℝ => v + k*h/2
    have hf : Continuous f := continuous_id.add continuous_const
    have havg : (∫ v in u..u+h, f v) / h = u + (k+1:ℕ)*h/2 := by
      simp only [f, intervalIntegral.integral_add (f := fun v : ℝ => v) (g := fun _ => k*h/2)
        (continuous_id.intervalIntegrable ..) intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp; ring
    have he := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u+h)
      (f := fun v => boxMean a k h v - f v) (C := B) (fun v hv => by
        rw [Set.uIoc_of_le ha] at hv
        exact ih (hu.trans hv.1.le))
    rw [intervalIntegral.integral_sub (g := f) (boxMean_int a k hh.le hu (by positivity))
        (hf.intervalIntegrable ..), Real.norm_eq_abs,
      add_sub_cancel_left, abs_of_pos hh] at he
    rw [boxMean_succ a k hh.le hu, ← havg, ← sub_div, abs_div, abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr he

/-- Product rule for the affine factor at the knots. -/
private theorem diff_coord (j : ℕ) (h : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    diff (j+1) h (fun x => x*f x) u = u * diff (j+1) h f u +
      ((j:ℝ)+1)*h * diff j h f (u+h) := by
  have hc (i : ℕ) : signCoeff (j+1) (i+1) * ((i:ℝ)+1) = ((j:ℝ)+1) * signCoeff j i := by
    have he : ((j:ℝ)+1) * j.choose i = ((j+1).choose (i+1):ℝ) * ((i:ℝ)+1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq j i
    simp only [signCoeff, Nat.add_sub_add_right, mul_assoc, ← he]; ring
  simp only [diff, show ∀ (b v z : ℝ), b * ((u+v)*z) = u*(b*z) + (b*v)*z by intros; ring,
    sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  refine sum_congr rfl fun i _ => ?_
  rw [show u + ((i:ℝ)+1)*h = u+h+i*h by ring, ← mul_assoc, hc]; ring

private theorem moment_log_mul (a : ℕ → ℝ) (j : ℕ) (u : ℝ) :
    moment (fun n => log n * a n) j u = u*moment a j u - ((j:ℝ)+1)*moment a (j+1) u := by
  simp only [moment, mul_sum, ← sum_sub_distrib, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  refine sum_congr rfl fun n hn => ?_
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  have hf : (j.factorial:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mem_upTo.mp hn).1.ne'
  field_simp; ring

private theorem centered_identity (a : ℕ → ℝ) (j : ℕ) {h : ℝ} (hh : 0 < h) (c : ℝ) :
    sample (fun n => log n * a n) j h c - c*sample a j h c =
      -radius j h * sample a j h c + ((j:ℝ)+1) *
        (boxMean a j h (c-radius j h+h) - boxMean a (j+1) h (c-radius j h)) := by
  let u := c-radius j h
  have he : diff (j+1) h (moment (fun n => log n * a n) j) u =
      diff (j+1) h (fun x => x * moment a j x) u - ((j:ℝ)+1)*diff (j+1) h (moment a (j+1)) u := by
    simp only [diff, moment_log_mul, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [sample_eq _ _ hh.le, ← show u = c-radius j h from rfl, he, diff_coord, boxMean, pow_succ]
  dsimp only [u]; field_simp [hh.ne']; ring

/-- In a full window the arithmetic first **centered** log moment is bounded.
This loses no term proportional to `h`. Only the *lower* mass estimate is
needed in the endpoint term of the product rule. -/
theorem mangoldt_centered_log_le (j : ℕ) : ∃ B : ℝ, ∀ {h c : ℝ}, 1 ≤ h → radius j h ≤ c →
    sample (fun n => log n * Λ n) j h c - c*sample (fun n => Λ n) j h c ≤ B := by
  obtain ⟨A,hA⟩ := mangoldt_sample j
  let K := log 4 + 6
  let r : ℝ := (j:ℝ)+1
  refine ⟨r*(2*K + |A|/2), fun {h c} hh hc => ?_⟩
  have hpos := zero_lt_one.trans_le hh
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrad : radius j h = r*h/2 := by simp [radius,r]
  have ha := (abs_le.mp (hA h c hpos hc)).1
  have hc1 := (abs_le.mp (boxMean_estimate _ (fun _ hu => mangoldt_base hu) j hpos
    (u := c-radius j h+h) (by linarith))).2
  have hc2 := (abs_le.mp (boxMean_estimate _ (fun _ hu => mangoldt_base hu) (j+1) hpos
    (u := c-radius j h) (sub_nonneg.mpr hc))).1
  have hb : boxMean (fun n => Λ n) j h (c-radius j h+h) - boxMean (fun n => Λ n) (j+1) h (c-radius j h) ≤
      h/2 + 2*K := by simp only [Nat.cast_add, Nat.cast_one] at hc2; dsimp [K]; linarith only [hc1,hc2]
  have hcost : h * (A/h^(j+1)) ≤ |A| := by
    rw [pow_succ, mul_div_assoc', mul_comm h A, mul_div_mul_right _ _ hpos.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) (pow_pos hpos _).le).trans
      (div_le_self (abs_nonneg _) (one_le_pow₀ hh))
  have hsmall := mul_le_mul_of_nonneg_left ha hpos.le
  rw [hrad] at hb
  rw [centered_identity _ _ hpos, hrad]
  change -(r*h/2)*_ + r*_ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hb hr, mul_le_mul_of_nonneg_left hsmall hr,
    mul_le_mul_of_nonneg_left hcost hr]

end
end Erdos970.Research.Brun.Edge.Buffer
