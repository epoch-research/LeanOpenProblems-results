import Submission.HN.SmoothingFourier
import Submission.HN.Transition

/-! # Scale-uniform smoothing on disks

After dilating a disk to the unit disk, its radius-one averaging circles have
radius `R = 1/r`. Only the shell `R-1 ≤ ‖z‖ ≤ R+1` is sampled. Its area is
`4πR`, exactly compensating the `1/R` in the homogeneous smoothing estimate.
-/

namespace HN.Smoothing
open Transition MeasureTheory Real Metric Set
open scoped ENNReal

/-- Restricting the whole-plane seminorm to two points of the disk only
decreases it. The comparison only requires equality of the functions on the disk. -/
lemma energy_le_globalEnergy {v : Plane → ℝ} {g : Plane → ℂ} (hg : Measurable g)
    (h : ∀ z ∈ unitD, g z = (v z : ℂ)) : energy v ≤ globalEnergy g := by
  let K := fun p : Plane × Plane ↦ ENNReal.ofReal (‖g p.1 - g p.2‖^2 / dist p.1 p.2 ^ 3)
  have hK : Measurable K := by dsimp [K]; fun_prop
  calc
    _ = ∫⁻ p in pairs, K p ∂vol₂ := by
      apply setLIntegral_congr_fun (measurableSet_closedBall.prod measurableSet_closedBall)
      intro p hp
      simp only [K, kernel, h p.1 hp.1, h p.2 hp.2, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    _ ≤ ∫⁻ p, K p ∂vol₂ := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ x : Plane, ∫⁻ y : Plane, K (y, x) := lintegral_prod_symm' K hK
    _ = ∫⁻ x : Plane, ∫⁻ t : Plane, ENNReal.ofReal (‖g (x+t) - g x‖^2 / ‖t‖^3) := by
      apply lintegral_congr
      intro x
      rw [← lintegral_add_left_eq_self (fun y ↦ K (y,x)) x]
      simp only [K, dist_eq_norm, add_sub_cancel_left]
    _ = _ := by
      apply lintegral_lintegral_swap
      fun_prop [Function.uncurry]

/-- Closed annulus, retaining both boundary circles pointwise. -/
def shell (R : ℝ) : Set Plane := closedBall 0 (R+1) \ ball 0 (R-1)

lemma measurableSet_shell (R : ℝ) : MeasurableSet (shell R) :=
  measurableSet_closedBall.diff measurableSet_ball

private lemma shell_finite (R : ℝ) : volume (shell R) ≠ ∞ :=
  measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne

lemma volume_shell {R : ℝ} (hR : 1 ≤ R) : volume (shell R) = ENNReal.ofReal (4 * π * R) := by
  rw [← ofReal_measureReal (shell_finite R)]
  congr 1
  have hsub : ball (0 : Plane) (R-1) ⊆ closedBall 0 (R+1) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [shell, measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne]
  simp [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.mpr hR),
    ENNReal.toReal_ofReal (show 0 ≤ R+1 by linarith)]
  ring

/-- The integrable complex-valued data seen by the rescaled averaging circle. -/
noncomputable def shellInput (f : Plane → ℝ) (x : Plane) (r : ℝ) : Plane → ℂ :=
  (shell r⁻¹).indicator fun z ↦ (f (rescale x r z) : ℂ)

lemma measurable_shellInput {f : Plane → ℝ} (hm : Measurable f) (x : Plane) (r : ℝ) :
    Measurable (shellInput f x r) := by
  apply Measurable.indicator _ (measurableSet_shell _)
  fun_prop [rescale]

private lemma norm_rescale_cast_le {f : Plane → ℝ} (hf : ∀ z, f z ∈ Icc 0 1)
    (x : Plane) (r : ℝ) (z : Plane) : ‖(f (rescale x r z) : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _).1] using (hf (rescale x r z)).2

lemma norm_shellInput_le {f : Plane → ℝ} (hf : ∀ z, f z ∈ Icc 0 1)
    (x : Plane) (r : ℝ) (z : Plane) : ‖shellInput f x r z‖ ≤ 1 := by
  by_cases hz : z ∈ shell r⁻¹
  · simpa [shellInput, hz] using norm_rescale_cast_le hf x r z
  · simp [shellInput, hz]

lemma integrable_shellInput {f : Plane → ℝ} (hm : Measurable f) (hf : ∀ z, f z ∈ Icc 0 1)
    (x : Plane) (r : ℝ) : Integrable (shellInput f x r) := by
  rw [shellInput, integrable_indicator_iff (measurableSet_shell _)]
  have hmeas : Measurable (fun z ↦ (f (rescale x r z) : ℂ)) := by fun_prop [rescale]
  apply (integrableOn_const (C := (1:ℝ)) (shell_finite r⁻¹)).mono' hmeas.aestronglyMeasurable
  exact .of_forall (norm_rescale_cast_le hf x r)

lemma lintegral_shellInput_sq_le {f : Plane → ℝ} (hf : ∀ z, f z ∈ Icc 0 1)
    (x : Plane) (r : ℝ) : (∫⁻ z, ENNReal.ofReal (‖shellInput f x r z‖^2)) ≤ volume (shell r⁻¹) := by
  refine (le_trans ?_ (lintegral_indicator_one_le (shell r⁻¹)))
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ shell r⁻¹
  · rw [indicator_of_mem hz]
    apply ENNReal.ofReal_le_one.mpr
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_shellInput_le hf x r z) 2
  · simp [shellInput, hz]

private lemma add_circle_mem_shell {z : Plane} (hz : z ∈ unitD) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    z + circleMap 0 R t ∈ shell R := by
  have hz' : ‖z‖ ≤ 1 := by simpa [unitD] using hz
  have hn : ‖circleMap 0 R t‖ = R := by rw [norm_circleMap_zero, abs_of_nonneg hR]
  simp only [shell, mem_sdiff, mem_closedBall, dist_zero_right, mem_ball, not_lt]
  constructor
  · linarith [norm_add_le z (circleMap 0 R t)]
  · have hl := norm_sub_le (z + circleMap 0 R t) z
    rw [add_sub_cancel_left] at hl
    linarith

/-- Pointwise, not just almost everywhere: every sampled point belongs to the closed shell. -/
lemma circ_shellInput {f : Plane → ℝ} (x : Plane) {r : ℝ} (hr : 0 < r) {z : Plane} (hz : z ∈ unitD) :
    circ (shellInput f x r) r⁻¹ z = Complex.ofReal (circ f 1 (rescale x r z)) := by
  rw [circ_eq_angle, circ_eq_angle, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine .of_forall fun θ ↦ ?_
  dsimp only [shellInput]
  rw [indicator_of_mem (add_circle_mem_shell hz (inv_nonneg.mpr hr.le) θ)]
  congr 2
  simp [rescale, circleMap_zero, Complex.real_smul, hr.ne', add_assoc]

/-- A single uniform disk-energy estimate valid at every center and scale at most one. -/
theorem energy_circ_rescale_le {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ R : ℝ, 0 < R → ∀ ξ : Plane, R * ‖ξ‖ * ‖circleSymbol R ξ‖^2 ≤ C)
    {f : Plane → ℝ} (hm : Measurable f) (hf : ∀ z, f z ∈ Icc 0 1)
    (x : Plane) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    energy (circ f 1 ∘ rescale x r) ≤ ENNReal.ofReal (radialConstant * C * (4 * π)) := by
  have hR := inv_pos.mpr hr
  have hl := energy_le_globalEnergy (measurable_circ (measurable_shellInput hm x r) r⁻¹)
    (fun z hz ↦ circ_shellInput (f := f) x hr hz)
  refine hl.trans ((globalEnergy_circ_le hC hR (hb _ hR) (measurable_shellInput hm x r)
    (integrable_shellInput hm hf x r) (norm_shellInput_le hf x r)).trans ?_)
  calc
    _ ≤ ENNReal.ofReal (radialConstant * C / r⁻¹) * volume (shell r⁻¹) := by
      gcongr; exact lintegral_shellInput_sq_le hf x r
    _ = _ := by
      rw [volume_shell ((one_le_inv₀ hr).mpr hr'), ← ENNReal.ofReal_mul (div_nonneg
        (mul_nonneg radialConstant_pos.le hC) hR.le)]
      congr 1
      field_simp

end HN.Smoothing
