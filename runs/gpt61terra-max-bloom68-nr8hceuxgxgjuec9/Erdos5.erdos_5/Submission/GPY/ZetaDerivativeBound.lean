import Submission.GPY.ZetaVerticalBound
import Mathlib.Analysis.Complex.Liouville

/-!
# Cauchy derivative estimate for zeta near the 1-line

The logarithmic vertical zeta bound, applied on a circle of reciprocal-logarithmic
radius, gives a quadratic-logarithmic bound for `ζ'` away from the pole.  This
is unconditional and does not assert nonvanishing to the left of the 1-line.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.ZetaDerivativeBound
open GPY.ZetaVerticalBound GPY.ScaleBounds

/-- A small disc around a point in the narrower strip remains inside the
larger strip and stays away from the real axis. -/
theorem closedBall_inside_zeta_box (M : ℕ) (s : ℂ)
    (hslo : 1 - 1 / (4 * logScale (M + 1)) ≤ s.re)
    (hshi : s.re ≤ 3 / 2) (htlo : 2 ≤ |s.im|)
    (hthi : |s.im| ≤ (M : ℝ) - 1) (w : ℂ)
    (hw : w ∈ Metric.closedBall s (1 / (4 * logScale (M + 1)))) :
    (1 - 1 / (2 * logScale (M + 1)) ≤ w.re) ∧ w.re ≤ 2 ∧
      1 ≤ |w.im| ∧ |w.im| ≤ (M : ℝ) := by
  let L := logScale (M + 1)
  let r := 1 / (4 * L)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hrq : r ≤ 1 / 4 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 4 * L)).2
    linarith
  have hR : 1 / (2 * L) = 2 * r := by dsimp [r]; ring
  change 1 - r ≤ s.re at hslo
  change w ∈ Metric.closedBall s r at hw
  have hdist : ‖w - s‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
  have hre := Complex.abs_re_le_norm (w - s)
  have him := Complex.abs_im_le_norm (w - s)
  simp only [sub_re] at hre
  simp only [sub_im] at him
  have hre' : |w.re - s.re| ≤ r := hre.trans hdist
  have him' : |w.im - s.im| ≤ r := him.trans hdist
  have hrel := abs_le.mp hre'
  have habs1 := abs_sub_abs_le_abs_sub s.im w.im
  have habs2 := abs_sub_abs_le_abs_sub w.im s.im
  have habsd : |s.im - w.im| ≤ r := by simpa only [abs_sub_comm] using him'
  change (1 - 1 / (2 * L) ≤ w.re) ∧ w.re ≤ 2 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ (M : ℝ)
  rw [hR]
  constructor
  · linarith [hrel.1]
  constructor
  · linarith [hrel.2]
  constructor
  · linarith
  · linarith

/-- Quantitative Cauchy bound for the derivative of zeta. -/
theorem norm_deriv_zeta_le_logScale_sq (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - 1 / (4 * logScale (M + 1)) ≤ s.re)
    (hshi : s.re ≤ 3 / 2) (htlo : 2 ≤ |s.im|)
    (hthi : |s.im| ≤ (M : ℝ) - 1) :
    ‖deriv riemannZeta s‖ ≤ 32 * Real.exp 1 * logScale (M + 1) ^ 2 := by
  let L := logScale (M + 1)
  let r := 1 / (4 * L)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hbox : ∀ w ∈ Metric.closedBall s r,
      (1 - 1 / (2 * L) ≤ w.re) ∧ w.re ≤ 2 ∧ 1 ≤ |w.im| ∧ |w.im| ≤ (M : ℝ) := by
    intro w hw
    exact closedBall_inside_zeta_box M s hslo hshi htlo hthi w hw
  have hd : DifferentiableOn ℂ riemannZeta (closure (Metric.ball s r)) := by
    intro w hw
    have hwbox := hbox w (Metric.closure_ball_subset_closedBall hw)
    have hwne : w ≠ 1 := by
      intro he
      subst w
      norm_num at hwbox
    exact (differentiableAt_riemannZeta hwne).differentiableWithinAt
  have hcircle : ∀ w ∈ Metric.sphere s r, ‖riemannZeta w‖ ≤ 8 * Real.exp 1 * L := by
    intro w hw
    have h := hbox w (Metric.sphere_subset_closedBall hw)
    exact norm_zeta_le_logScale M hM w h.1 h.2.1 h.2.2.1 h.2.2.2
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd.diffContOnCl hcircle
  calc
    _ ≤ (8 * Real.exp 1 * L) / r := h
    _ = _ := by dsimp [r, L]; field_simp; ring

#print axioms closedBall_inside_zeta_box
#print axioms norm_deriv_zeta_le_logScale_sq
end GPY.ZetaDerivativeBound
