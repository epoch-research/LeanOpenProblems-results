import Submission.HN.ApproxFourier
import Submission.HN.ApproxKernel

/-! # Local strong compactness of unit circular means

Multiplying the difference by the indicator of `B̅(0,R+1)` preserves all
samples at centers in `B̅(0,R)`. Local weak convergence tests against the real
and imaginary parts of the Fourier characters on this enlarged disk. Thus the
high/low-frequency argument applies directly to the difference with `circ f`.
-/
namespace HN.Approx
open MeasureTheory Real FourierTransform Smoothing Filter Metric Set
open scoped FourierTransform ENNReal Topology RealInnerProductSpace

/-- Local real weak testing also tests against bounded complex Borel functions. -/
theorem WeakLocal.test_complex {u : ℕ → Plane → ℝ} {v : Plane → ℝ} (hw : WeakLocal u v)
    {R : ℝ} (hu : ∀ n, MemLp (u n) 2 (volume.restrict (disk R)))
    (hv : MemLp v 2 (volume.restrict (disk R))) {g : Plane → ℂ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) :
    Tendsto (fun n ↦ ∫ x in disk R, (u n x : ℂ) * g x) atTop (𝓝 (∫ x in disk R, (v x : ℂ) * g x)) := by
  let μ := volume.restrict (disk R)
  have hgr : MemLp (fun x ↦ (g x).re) 2 μ := disk_L2_of_bound (Complex.continuous_re.measurable.comp hg)
    (fun x ↦ (Complex.abs_re_le_norm _).trans (hb x)) R
  have hgi : MemLp (fun x ↦ (g x).im) 2 μ := disk_L2_of_bound (Complex.continuous_im.measurable.comp hg)
    (fun x ↦ (Complex.abs_im_le_norm _).trans (hb x)) R
  have hg₂ := disk_L2_of_bound hg hb R
  have e (a : Plane → ℝ) (ha : MemLp a 2 μ) :
      ((∫ x, a x * (g x).re ∂μ : ℝ) : ℂ) + ((∫ x, a x * (g x).im ∂μ : ℝ) : ℂ) * Complex.I =
        ∫ x, (a x : ℂ) * g x ∂μ := by
    have h : Integrable (fun x ↦ (a x : ℂ) * g x) μ := ha.ofReal.integrable_mul hg₂
    have hr : (∫ x, a x * (g x).re ∂μ) = (∫ x, (a x : ℂ) * g x ∂μ).re := by
      simpa only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using integral_re h
    have hi : (∫ x, a x * (g x).im ∂μ) = (∫ x, (a x : ℂ) * g x ∂μ).im := by
      simpa only [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using integral_im h
    rw [hr,hi,Complex.re_add_im]
  dsimp only [μ] at e
  simpa only [fun n ↦ e (u n) (hu n), e v hv] using
    (hw R _ hgr).ofReal.add ((hw R _ hgi).ofReal.mul_const Complex.I)

private noncomputable def cutoff (R : ℝ) (a : Plane → ℝ) : Plane → ℂ :=
  (disk R).indicator (fun x ↦ (a x : ℂ))

private lemma cutoff_fourier (R : ℝ) (a : Plane → ℝ) (ξ : Plane) :
    𝓕 (cutoff R a) ξ = ∫ x in disk R, (a x : ℂ) * (𝐞 (-⟪x,ξ⟫) : ℂ) := by
  rw [Real.fourier_eq, ← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by by_cases hx : x ∈ disk R <;> simp [cutoff, hx, Circle.smul_def, mul_comm]

/-- Strong local `L²` convergence, recorded as convergence of the squared `L²` distance. -/
def StrongLocalSq (u : ℕ → Plane → ℝ) (v : Plane → ℝ) : Prop :=
  ∀ R : ℝ, Tendsto (fun n ↦ ∫ x in disk R, (u n x - v x)^2) atTop (𝓝 0)

/-- Circle means of bounded Borel functions are locally compact: every weakly convergent
sequence as in `WeakLocal` converges **strongly after averaging**, to the average of its
weak limit, on the same subsequence. No H½, Rellich or kernel-compactness premise. -/
theorem WeakLocal.strongLocalSq_circ {u : ℕ → Plane → ℝ} {v : Plane → ℝ} (hw : WeakLocal u v)
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, u n x ∈ Icc 0 1)
    (hv : Measurable v) (hvb : ∀ x, v x ∈ Icc 0 1) :
    StrongLocalSq (fun n ↦ circ (u n) 1) (circ v 1) := by
  let a (n : ℕ) (x : Plane) := u n x - v x
  have ha n : Measurable (a n) := (hu n).sub hv
  have hab n x : ‖a n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]; dsimp [a]; constructor <;> linarith [(hub n x).1, (hub n x).2, (hvb x).1, (hvb x).2]
  have hwa : WeakLocal a (fun _ ↦ 0) := by
    intro R g hg
    have hi n : Integrable (fun x ↦ u n x * g x) (volume.restrict (disk R)) :=
      (disk_L2_of_bound (hu n) (fun x ↦ norm_le_one_of_unit (hub n x)) R).integrable_mul hg
    have hj : Integrable (fun x ↦ v x * g x) (volume.restrict (disk R)) :=
      (disk_L2_of_bound hv (fun x ↦ norm_le_one_of_unit (hvb x)) R).integrable_mul hg
    simpa [a, sub_mul, fun n ↦ integral_sub (hi n) hj] using
      (hw R g hg).sub_const (∫ x in disk R, v x * g x)
  intro R
  let L := R + 1
  let D := disk L
  let d n := cutoff L (a n)
  have hm n : Measurable (d n) := (Complex.continuous_ofReal.measurable.comp (ha n)).indicator measurableSet_closedBall
  have hd n x : ‖d n x‖ ≤ 1 := by
    change ‖D.indicator (fun y ↦ (a n y : ℂ)) x‖ ≤ 1
    by_cases hx : x ∈ D
    · simpa only [indicator_of_mem hx, Complex.norm_real] using hab n x
    · simp [hx]
  have h₁ n : Integrable (d n) := by
    rw [show d n = D.indicator (fun x ↦ (a n x : ℂ)) from rfl,
      integrable_indicator_iff measurableSet_closedBall]
    apply IntegrableOn.of_bound measure_closedBall_lt_top (Complex.continuous_ofReal.measurable.comp (ha n)).aestronglyMeasurable 1
    exact .of_forall fun x ↦ by simpa only [Function.comp_apply, Complex.norm_real] using hab n x
  have hB n : (∫ x, ‖d n x‖) ≤ volume.real D := by
    have he (x : Plane) : ‖d n x‖ = D.indicator (fun y ↦ ‖a n y‖) x := by
      change ‖D.indicator (fun y ↦ (a n y : ℂ)) x‖ = _
      by_cases hx : x ∈ D
      · rw [indicator_of_mem hx, indicator_of_mem hx, Complex.norm_real]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, norm_zero]
    calc
      _ = ∫ x, D.indicator (fun y ↦ ‖a n y‖) x := integral_congr_ae (.of_forall he)
      _ = ∫ x in D, ‖a n x‖ := integral_indicator measurableSet_closedBall
      _ ≤ ∫ _ in D, (1:ℝ) := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
        (integrableOn_const measure_closedBall_lt_top.ne) (.of_forall (hab n))
      _ = _ := by simp
  have hlim (ξ : Plane) : Tendsto (fun n ↦ 𝓕 (d n) ξ) atTop (𝓝 0) := by
    let g (x : Plane) : ℂ := (𝐞 (-⟪x,ξ⟫) : ℂ)
    have hg : Measurable g := by dsimp [g]; fun_prop [fourierChar_apply]
    have hg' (x : Plane) : ‖g x‖ ≤ 1 := by simp only [g, Circle.norm_coe, le_refl]
    have hzero : MemLp (fun _ : Plane ↦ (0:ℝ)) 2 (volume.restrict D) := MemLp.zero
    simpa only [d, cutoff_fourier, Complex.ofReal_zero, zero_mul, integral_zero] using
      hwa.test_complex (fun n ↦ disk_L2_of_bound (ha n) (hab n) L) hzero hg hg'
  have hglob := tendsto_circle_sq_of_fourier d hm h₁ hd hB hlim
  have heq n {x : Plane} (hx : x ∈ disk R) : circ (d n) 1 x = (↑(circ (u n) 1 x - circ v 1 x) : ℂ) := by
    simp only [circ_eq_angle]
    rw [← integral_sub (integrable_on_angle (hu n) (fun y ↦ norm_le_one_of_unit (hub n y)) x 1)
      (integrable_on_angle hv (fun y ↦ norm_le_one_of_unit (hvb y)) x 1), ← integral_complex_ofReal]
    apply integral_congr_ae
    refine .of_forall fun t ↦ ?_
    have hxt : x + circleMap 0 1 t ∈ D := by
      have hx' : ‖x‖ ≤ R := by simpa using hx
      change dist _ 0 ≤ R + 1
      rw [dist_zero_right]
      apply (norm_add_le x (circleMap 0 1 t)).trans
      rw [norm_circleMap_zero, abs_one]; linarith
    exact indicator_of_mem hxt _
  apply squeeze_zero (fun n ↦ integral_nonneg fun x ↦ sq_nonneg _) _ hglob
  intro n
  calc
    _ = ∫ x in disk R, ‖circ (d n) 1 x‖^2 := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro x hx
      change (circ (u n) 1 x - circ v 1 x)^2 = ‖circ (d n) 1 x‖^2
      rw [heq n hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ ≤ _ := setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm
        (integrable_circ (hm n) (h₁ n) 1).1).mp (memLp_two_of_integrable_bounded
          (integrable_circ (hm n) (h₁ n) 1) (norm_circ_le_one (hd n) 1))) (.of_forall fun _ ↦ sq_nonneg _)

/-- The exhaustion by origin-centered disks suffices for arbitrary bounded measurable windows.
Here the test need only belong to `L²` on the window itself. -/
theorem WeakLocal.on_window {u : ℕ → Plane → ℝ} {v : Plane → ℝ} (hw : WeakLocal u v)
    {s : Set Plane} (hs : MeasurableSet s) {R : ℝ} (hsub : s ⊆ disk R) {g : Plane → ℝ}
    (hg : MemLp g 2 (volume.restrict s)) :
    Tendsto (fun n ↦ ∫ x in s, u n x * g x) atTop (𝓝 (∫ x in s, v x * g x)) := by
  have hg' : MemLp (s.indicator g) 2 volume := (memLp_indicator_iff_restrict hs).mpr hg
  have he (a : Plane → ℝ) : (∫ x in disk R, a x * s.indicator g x) = ∫ x in s, a x * g x := by
    simp only [← indicator_mul_right, setIntegral_indicator hs, inter_eq_right.mpr hsub]
  simpa only [he] using hw R _ (hg'.restrict _)

/-- In particular the strong convergence holds on every bounded measurable window, not just
on the concentric exhaustion. For a closed ball centered at `z` use `R = r + dist z 0`. -/
theorem WeakLocal.strongSq_circ_on_window {u : ℕ → Plane → ℝ} {v : Plane → ℝ} (hw : WeakLocal u v)
    (hu : ∀ n, Measurable (u n)) (hub : ∀ n x, u n x ∈ Icc 0 1)
    (hv : Measurable v) (hvb : ∀ x, v x ∈ Icc 0 1) {s : Set Plane} {R : ℝ} (hsub : s ⊆ disk R) :
    Tendsto (fun n ↦ ∫ x in s, (circ (u n) 1 x - circ v 1 x)^2) atTop (𝓝 0) := by
  have hl := hw.strongLocalSq_circ hu hub hv hvb R
  apply squeeze_zero (fun n ↦ integral_nonneg fun x ↦ sq_nonneg _) _ hl
  intro n
  have a := disk_L2_of_bound (measurable_circ (hu n) 1) (fun x ↦ norm_le_one_of_unit (circ_unit_interval (hub n) 1 x)) R
  have b := disk_L2_of_bound (measurable_circ hv 1) (fun x ↦ norm_le_one_of_unit (circ_unit_interval hvb 1 x)) R
  have h : MemLp (fun x ↦ circ (u n) 1 x - circ v 1 x) 2 (volume.restrict (disk R)) := a.sub b
  exact setIntegral_mono_set ((memLp_two_iff_integrable_sq h.1).mp h)
    (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ hx ↦ hsub hx)

end HN.Approx
