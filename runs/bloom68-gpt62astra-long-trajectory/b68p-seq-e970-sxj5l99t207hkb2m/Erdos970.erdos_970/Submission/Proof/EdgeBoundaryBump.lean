import Submission.Proof.EdgeParity

/-! # A positive interval mixture for the parity spline

In the displacement variable `log (n/t)` the quadratic spline is a mixture of
intervals of width `h`. The mixing tent has integral **exactly** `h²`.
Using a fixed inscribed rectangle instead would lose part of the main term.
-/

namespace Erdos970.Research.Brun.Edge.Boundary
open Finset Real MeasureTheory Parity
noncomputable section

/-- The convolution of two boxes of width `h`, in truncated-power notation. -/
def tent (h x : ℝ) : ℝ := max 0 x - 2 * max 0 (x-h) + max 0 (x-2*h)

theorem continuous_tent (h : ℝ) : Continuous (tent h) := by unfold tent; fun_prop

theorem tent_zero_left {h x : ℝ} (hh : 0 ≤ h) (hx : x ≤ 0) : tent h x = 0 := by
  simp [tent, max_eq_left hx, max_eq_left (by linarith : x-h ≤ 0),
    max_eq_left (by linarith : x-2*h ≤ 0)]

theorem tent_zero_right {h x : ℝ} (hh : 0 ≤ h) (hx : 2*h ≤ x) : tent h x = 0 := by
  rw [tent, max_eq_right (by linarith : 0 ≤ x), max_eq_right (by linarith : 0 ≤ x-h),
    max_eq_right (by linarith : 0 ≤ x-2*h)]
  ring

theorem tent_nonneg {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : 0 ≤ tent h x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [tent_zero_left hh hx]
  rcases le_or_gt x h with h₁ | h₁
  · simp [tent, max_eq_left (by linarith : x-h ≤ 0),
      max_eq_left (by linarith : x-2*h ≤ 0), hx.le]
  rcases le_or_gt (2*h) x with h₂ | h₂
  · rw [tent_zero_right hh h₂]
  rw [tent, max_eq_right hx.le, max_eq_right (by linarith : 0 ≤ x-h),
    max_eq_left (by linarith : x-2*h ≤ 0)]
  linarith

private theorem integral_ramp_zero (b : ℝ) : (∫ x in 0..b, max 0 x) = (max 0 b)^2 / 2 := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_right hb, intervalIntegral.integral_congr (g := fun x : ℝ => x) ?_, integral_id]
    · ring
    rw [Set.uIcc_of_le hb]
    exact fun x hx => max_eq_right hx.1
  · rw [max_eq_left hb, intervalIntegral.integral_congr (g := fun _ => 0) ?_]
    · simp
    rw [Set.uIcc_of_ge hb]
    exact fun x hx => max_eq_left hx.2

private theorem integral_ramp (a b d : ℝ) : (∫ x in a..b, max 0 (x-d)) =
    ((max 0 (b-d))^2 - (max 0 (a-d))^2) / 2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ => max 0 x)]
  have hc : Continuous (fun x : ℝ => max 0 x) := by fun_prop
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (a-d)) (hc.intervalIntegrable (a-d) (b-d))
  simp only [integral_ramp_zero] at hi
  linarith only [hi]

/-- Primitive of the mixing tent. -/
def tentPrim (h x : ℝ) := ((max 0 x)^2 - 2*(max 0 (x-h))^2 + (max 0 (x-2*h))^2)/2

theorem integral_tent (h a b : ℝ) : (∫ x in a..b, tent h x) = tentPrim h b - tentPrim h a := by
  have hi (d : ℝ) : IntervalIntegrable (fun x : ℝ => max 0 (x-d)) volume a b := by
    apply Continuous.intervalIntegrable; fun_prop
  have hi₀ : IntervalIntegrable (fun x : ℝ => max 0 x) volume a b := by simpa using hi 0
  unfold tent tentPrim
  rw [intervalIntegral.integral_add (hi₀.sub ((hi h).const_mul 2)) (hi (2*h)),
    intervalIntegral.integral_sub hi₀ ((hi h).const_mul 2), intervalIntegral.integral_const_mul,
    integral_ramp, integral_ramp]
  have hi' := integral_ramp a b 0
  simp only [sub_zero] at hi'
  rw [hi']; ring

theorem integral_tent_mass {h : ℝ} (hh : 0 ≤ h) : (∫ x in 0..2*h, tent h x) = h^2 := by
  rw [integral_tent]
  simp only [tentPrim, max_self, sub_self, zero_sub, max_eq_left (neg_nonpos.mpr hh),
    max_eq_left (by linarith : -(2*h) ≤ 0), max_eq_right (by linarith : 0 ≤ 2*h),
    max_eq_right (by linarith : 0 ≤ 2*h-h)]
  ring

/-- A single atom is hit by precisely the shifts in this half-open interval. -/
def sliced (h u : ℝ) : ℝ → ℝ := (Set.Ioc (u+2*h) (u+3*h)).indicator (tent h)

theorem sliced_intervalIntegrable (h u a b : ℝ) : IntervalIntegrable (sliced h u) volume a b :=
  intervalIntegrable_iff.mpr (((continuous_tent h).intervalIntegrable a b).def'.indicator
    measurableSet_Ioc)

/-- Exact box mixture, including atoms at the moving endpoints. -/
theorem bump_eq_integral_sliced {h : ℝ} (hh : 0 ≤ h) (u : ℝ) :
    bump h u = ∫ x in 0..2*h, sliced h u x := by
  have hsup : Function.support (sliced h u) ⊆ Set.Ioc 0 (2*h) := by
    intro x hx
    by_contra hn
    have hz : tent h x = 0 := by
      rcases lt_or_ge 0 x with h | h
      · exact tent_zero_right hh (le_of_not_ge fun h' => hn ⟨h, h'⟩)
      · exact tent_zero_left hh h
    exact hx (by simp [sliced, Set.indicator, hz])
  rw [intervalIntegral.integral_eq_integral_of_support_subset hsup, sliced,
    integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith : u+2*h ≤ u+3*h),
    integral_tent]
  simp only [bump, tentPrim, show u+3*h-h = u+2*h by ring, show u+3*h-2*h = u+h by ring,
    show u+2*h-h = u+h by ring, add_sub_cancel_right]
  ring

/-- A useful uniform envelope; no pointwise envelope is used for the *lower* bound. -/
theorem bump_le_sq {h : ℝ} (hh : 0 ≤ h) (u : ℝ) : bump h u ≤ h^2 := by
  rw [bump_eq_integral_sliced hh, ← integral_tent_mass hh]
  apply intervalIntegral.integral_mono_on (by linarith) (sliced_intervalIntegrable ..)
    ((continuous_tent h).intervalIntegrable ..)
  intro x _
  by_cases hx : x ∈ Set.Ioc (u+2*h) (u+3*h) <;> simp [sliced, hx, tent_nonneg hh]

end
end Erdos970.Research.Brun.Edge.Boundary
