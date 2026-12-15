import Submission.GPY.MellinLog
import Mathlib.Analysis.MellinInversion

/-!
# Mellin inversion for GPY logarithmic weights

For any positive real vertical line and positive integer exponent, the
inverse Mellin transform of `s^(-n-1)` is exactly the truncated logarithmic
weight.  The proof establishes absolute integrability on the vertical line
and invokes Mathlib's Mellin inversion theorem.  This is not the later
interchange and uniform asymptotic evaluation of GPY's two-variable sums.
-/

open Complex Filter Set MeasureTheory Asymptotics Real
open scoped Topology

namespace GPY.MellinLog

/-- The Cauchy kernel with arbitrary positive scale is integrable. -/
theorem integrable_scaled_cauchy (c : ℝ) (hc : 0 < c) :
    Integrable (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) := by
  have hh := (integrable_inv_one_add_sq.comp_mul_right' (inv_ne_zero hc.ne')).const_mul (c ^ 2)⁻¹
  have heq : (fun t : ℝ => (c ^ 2 + t ^ 2)⁻¹) =
      (fun t : ℝ => (c ^ 2)⁻¹ * (1 + (t * c⁻¹) ^ 2)⁻¹) := by
    funext t
    have hsum : 1 + (t * c⁻¹) ^ 2 ≠ 0 := by positivity
    have hsum' : c ^ 2 + t ^ 2 ≠ 0 := by positivity
    field_simp
  rw [heq]
  exact hh

/-- Every positive-order reciprocal power is integrable on a vertical line
of positive real part. -/
theorem verticalIntegrable_inv_pow (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable (fun s : ℂ => (s⁻¹) ^ (n + 1)) c := by
  have hline_ne : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := by
    intro t ht
    have := congrArg Complex.re ht
    simp at this
    linarith
  have hline : Continuous (fun t : ℝ => (c : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hcont : Continuous (fun t : ℝ => (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (n + 1)) := by
    exact (hline.inv₀ hline_ne).pow _
  have hbound : ∀ t : ℝ, ‖(((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (n + 1)‖ ≤
      (c⁻¹) ^ (n - 1) * (c ^ 2 + t ^ 2)⁻¹ := by
    intro t
    let q : ℝ := ‖(c : ℂ) + (t : ℂ) * Complex.I‖
    have hq : c ≤ q := by
      dsimp [q]
      rw [Complex.norm_add_mul_I]
      apply (Real.le_sqrt hc.le (by positivity)).2
      nlinarith [sq_nonneg t]
    have hqpos : 0 < q := hc.trans_le hq
    have hqinv : q⁻¹ ≤ c⁻¹ := inv_anti₀ hc hq
    have hinv0 : 0 ≤ q⁻¹ := by positivity
    have hpow := pow_le_pow_left₀ hinv0 hqinv (n - 1)
    have hsq : q⁻¹ ^ 2 = (c ^ 2 + t ^ 2)⁻¹ := by
      rw [inv_pow]
      dsimp [q]
      rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    have hne : n + 1 = 2 + (n - 1) := by omega
    calc
      _ = q⁻¹ ^ 2 * q⁻¹ ^ (n - 1) := by simp only [norm_pow, norm_inv, ← pow_add, hne, q]
      _ ≤ (c ^ 2 + t ^ 2)⁻¹ * (c⁻¹) ^ (n - 1) := by rw [← hsq]; gcongr
      _ = _ := by ring
  exact ((integrable_scaled_cauchy c hc).const_mul ((c⁻¹) ^ (n - 1))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- The actual Mellin transform of the cutoff log power is vertically
integrable, not merely equal to a formal reciprocal power. -/
theorem verticalIntegrable_mellin_smoothWeight (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c) :
    Complex.VerticalIntegrable (mellin (smoothWeight n)) c := by
  have heq : (fun t : ℝ => mellin (smoothWeight n) ((c : ℂ) + (t : ℂ) * Complex.I)) =
      (fun t : ℝ => (((c : ℂ) + (t : ℂ) * Complex.I)⁻¹) ^ (n + 1)) := by
    funext t
    apply (hasMellin_smoothWeight n _ ?_).2
    simpa using hc
  change Integrable (fun t : ℝ => mellin (smoothWeight n) ((c : ℂ) + (t : ℂ) * Complex.I))
  rw [heq]
  exact verticalIntegrable_inv_pow n hn c hc

/-- Mellin inversion of the positive-order reciprocal power gives the
normalized truncated logarithmic weight. -/
theorem mellinInv_inv_pow (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    mellinInv c (fun s : ℂ => s⁻¹ ^ (n + 1)) x = smoothWeight n x := by
  have hconv : MellinConvergent (smoothWeight n) (c : ℂ) :=
    (hasMellin_smoothWeight n (c : ℂ) (by simpa using hc)).1
  have hvertical := verticalIntegrable_mellin_smoothWeight n hn c hc
  have hinv := mellinInv_mellin_eq c (smoothWeight n) hx hconv hvertical
    (smoothWeight_continuousAt n hn hx)
  have heq : mellinInv c (mellin (smoothWeight n)) x =
      mellinInv c (fun s : ℂ => s⁻¹ ^ (n + 1)) x := by
    unfold mellinInv
    congr 1
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with t
    rw [(hasMellin_smoothWeight n ((c : ℂ) + (t : ℂ) * Complex.I) (by simpa using hc)).2]
  rw [heq] at hinv
  exact hinv

/-- Explicit value of the inverse Mellin kernel at a positive argument. -/
theorem mellinInv_inv_pow_eq (n : ℕ) (hn : 0 < n) (c : ℝ) (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    mellinInv c (fun s : ℂ => s⁻¹ ^ (n + 1)) x =
      if x ≤ 1 then (((-Real.log x) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  rw [mellinInv_inv_pow n hn c hc hx]
  split_ifs with h
  · exact smoothWeight_on_Ioc n ⟨hx, h⟩
  · exact smoothWeight_zero_above n (lt_of_not_ge h)

#print axioms integrable_scaled_cauchy
#print axioms verticalIntegrable_inv_pow
#print axioms verticalIntegrable_mellin_smoothWeight
#print axioms mellinInv_inv_pow
#print axioms mellinInv_inv_pow_eq

end GPY.MellinLog
