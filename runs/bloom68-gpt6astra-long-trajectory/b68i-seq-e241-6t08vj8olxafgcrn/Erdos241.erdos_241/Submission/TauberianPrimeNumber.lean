import Submission.TauberianPrime
import Submission.TauberianUnsmoothing

/-!
# The prime number theorem in Chebyshev's psi form

The analytic input is the continuous boundary of the von Mangoldt L-series
remainder in Mathlib. Chebyshev's bound supplies boundedness, and monotonicity
of psi supplies the slow-decrease condition. The bounded Tauberian theorem is
proved in `Submission.TauberianUnsmoothing`, not assumed.

No problem-specific specification, prime-density hypothesis, or conjectural
asymptotic is imported here.
-/

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology

namespace Tauberian

lemma normalizedPsi_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : normalizedPsi t = 0 := by
  rw [normalizedPsi, Chebyshev.psi_eq_zero_of_le_one (Real.exp_le_one_iff.mpr ht), mul_zero]

lemma normalizedPsi_slowDecrease (x y : ℝ) (hxy : x ≤ y) :
    normalizedPsi x ≤ Real.exp (y - x) * normalizedPsi y := by
  have hmono := Chebyshev.psi_mono (Real.exp_le_exp.mpr hxy)
  calc
    normalizedPsi x ≤ Real.exp (-x) * Chebyshev.psi (Real.exp y) :=
      mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
    _ = Real.exp (y - x) * normalizedPsi y := by
      rw [normalizedPsi, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- The normalized Chebyshev function tends to one in logarithmic coordinates. -/
theorem normalizedPsi_tendsto : Tendsto normalizedPsi atTop (𝓝 1) := by
  apply tendsto_one_of_laplace_boundary
    (C := Real.log 4 + 4) (F := psiBoundary)
  · have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  · exact measurable_normalizedPsi
  · exact normalizedPsi_nonneg
  · exact normalizedPsi_le
  · exact fun _ ht ↦ normalizedPsi_eq_zero_of_nonpos ht
  · exact normalizedPsi_slowDecrease
  · exact continuousOn_psiBoundary
  · exact fun _ hz ↦ laplace_psiRemainder hz

/-- **The prime number theorem, Chebyshev psi form.** All analytic and arithmetic
premises have been proved. In particular, this is not conditional on prime density. -/
theorem psi_ratio_tendsto :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  apply (normalizedPsi_tendsto.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [normalizedPsi, Real.exp_neg, Real.exp_log hx, div_eq_mul_inv, mul_comm]

/-- The strict-growth statement needed for vanishing relative prime-power gaps. -/
theorem eventually_psi_rescale_lt {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi (r * x) < Chebyshev.psi x := by
  have hscaled : Tendsto (fun x : ℝ ↦ Chebyshev.psi (r * x) / x) atTop (𝓝 r) := by
    have h := (psi_ratio_tendsto.comp (tendsto_id.const_mul_atTop hr)).const_mul r
    simp only [mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    field_simp
  filter_upwards [hscaled.eventually_lt psi_ratio_tendsto hr1,
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  exact (div_lt_div_iff_of_pos_right hx0).mp hx

end Tauberian
