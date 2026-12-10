import Submission.HN.P6Aux.CircleKernel

/-! Local `L¹` limit of the rescaled chord kernels, including the integrability of the limiting
inverse distance on a product of bounded planar disks. -/
noncomputable section
namespace HNCircleKernel
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

theorem scaled_κ_eq {ε : ℝ} (hε : 0 < ε) (d : ℂ) (hd : ε * ‖d‖ < 2) :
    ε * κ ((ε : ℂ) * d) = 4 / (‖d‖ * Real.sqrt (4 - (ε * ‖d‖)^2)) := by
  by_cases hd0 : d = 0
  · simp [hd0, κ]
  have hn : ‖(ε : ℂ) * d‖ = ε * ‖d‖ := by simp [abs_of_pos hε]
  rw [κ, hn, if_pos ⟨mul_pos hε (norm_pos_iff.mpr hd0), hd⟩]
  simp [field]

theorem tendsto_scaled_κ (d : ℂ) :
    Tendsto (fun ε : ℝ ↦ ε * κ ((ε : ℂ) * d)) (𝓝[>] 0) (𝓝 (2 / ‖d‖)) := by
  by_cases hd : d = 0
  · simp [hd, κ]
  have hε : Tendsto (fun ε : ℝ ↦ ε * ‖d‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (x := (0:ℝ)) (s := Ioi 0)).tendsto.mul_const ‖d‖
  have hform : (fun ε : ℝ ↦ ε * κ ((ε : ℂ) * d)) =ᶠ[𝓝[>] 0]
      fun ε ↦ 4 / (‖d‖ * Real.sqrt (4 - (ε * ‖d‖)^2)) := by
    filter_upwards [self_mem_nhdsWithin, hε.eventually_lt_const (by norm_num : (0:ℝ) < 2)]
      with ε hε₁ hε₂ using scaled_κ_eq hε₁ d hε₂
  rw [tendsto_congr' hform]
  have hc : ContinuousAt (fun ε : ℝ ↦ 4 / (‖d‖ * Real.sqrt (4 - (ε * ‖d‖)^2))) 0 := by
    fun_prop (disch := norm_num [hd])
  convert (hc.continuousWithinAt (s := Ioi 0)).tendsto using 1
  norm_num; ring

/-- Planar volume on the closed disk, again unnormalized. -/
def disk (R : ℝ) : Measure ℂ := volume.restrict (closedBall (0 : ℂ) R)

instance (R : ℝ) : IsFiniteMeasure (disk R) :=
  isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

theorem ae_norm_sub_le (R : ℝ) :
    ∀ᵐ p : ℂ × ℂ ∂(disk R).prod (disk R), ‖p.2 - p.1‖ ≤ 2 * R := by
  have h : ∀ᵐ z ∂disk R, ‖z‖ ≤ R :=
    (ae_restrict_mem measurableSet_closedBall).mono fun _ hz ↦ mem_closedBall_zero_iff.mp hz
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae h,
    Measure.quasiMeasurePreserving_snd.tendsto_ae h] with p hx hy
  exact (norm_sub_le p.2 p.1).trans (by change ‖p.2‖ ≤ R at hy; change ‖p.1‖ ≤ R at hx; linarith)

/-- A locally integrable test of the displacement is integrable on disk × disk. Only the
slightly larger displacement ball is needed. This uses the volume-preserving shear
`(x,y) ↦ (x,y-x)` rather than any singular integral bound. -/
theorem integrable_sub_disk {f : ℂ → ℝ} {R : ℝ}
    (hf : IntegrableOn f (ball 0 (2 * R + 1))) :
    Integrable (fun p : ℂ × ℂ ↦ f (p.2 - p.1)) ((disk R).prod (disk R)) := by
  have hi := (hf.integrable_indicator measurableSet_ball).comp_snd (disk R)
  have h := (measurePreserving_prod_sub (disk R) volume).integrable_comp_of_integrable hi
  apply (h.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).congr
  filter_upwards [ae_norm_sub_le R] with p hp
  exact Set.indicator_of_mem (mem_ball_zero_iff.mpr (by linarith : ‖p.2 - p.1‖ < 2 * R + 1)) f

theorem integrable_div_norm_sub (R C : ℝ) :
    Integrable (fun p : ℂ × ℂ ↦ C / ‖p.2 - p.1‖) ((disk R).prod (disk R)) := by
  apply integrable_sub_disk (f := fun d ↦ C / ‖d‖)
  refine integrableOn_ball_of_norm_le_rpow (by norm_num [Complex.finrank_real_complex])
    (α := 1) (C := |C|) (by norm_num [Complex.finrank_real_complex]) ?_
    (measurable_const.div measurable_norm).aestronglyMeasurable
  exact .of_forall fun d ↦ by simp [Real.rpow_neg_one, div_eq_mul_inv]

theorem scaled_κ_le {ε : ℝ} (hε : 0 < ε) (d : ℂ) (hd : ε * ‖d‖ ≤ 1) :
    ε * κ ((ε : ℂ) * d) ≤ 4 / ‖d‖ := by
  rw [scaled_κ_eq hε d (by linarith)]
  by_cases hd0 : d = 0
  · simp [hd0]
  have hpos := norm_pos_iff.mpr hd0
  have hs : 1 ≤ Real.sqrt (4 - (ε * ‖d‖)^2) := by
    apply Real.one_le_sqrt.mpr
    nlinarith [sq_nonneg (ε * ‖d‖ - 1), mul_self_le_mul_self (mul_pos hε hpos).le hd]
  exact div_le_div_of_nonneg_left (by norm_num) hpos (le_mul_of_one_le_right hpos.le hs)

/-- Strong `L¹` convergence for positive real scales tending to zero; valid on any fixed
disk. The value of the limiting inverse distance on the diagonal is the totalized zero. -/
theorem tendsto_integral_abs_scaled_κ_sub (R : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ p : ℂ × ℂ,
      |ε * κ ((ε : ℂ) * (p.2 - p.1)) - 2 / ‖p.2 - p.1‖| ∂(disk R).prod (disk R))
      (𝓝[>] 0) (𝓝 0) := by
  have hcut : Tendsto (fun ε : ℝ ↦ ε * (2 * R)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousWithinAt_id (x := (0:ℝ)) (s := Ioi 0)).tendsto.mul_const (2 * R)
  convert tendsto_integral_filter_of_dominated_convergence
    (μ := (disk R).prod (disk R)) (f := fun _ ↦ (0 : ℝ))
    (F := fun (ε : ℝ) (p : ℂ × ℂ) ↦ |ε * κ ((ε : ℂ) * (p.2 - p.1)) - 2 / ‖p.2 - p.1‖|)
    (l := 𝓝[>] 0) (fun p : ℂ × ℂ ↦ 6 / ‖p.2 - p.1‖) (.of_forall fun ε ↦ by fun_prop)
    ?_ (integrable_div_norm_sub R 6) ?_ using 1
  · simp
  · filter_upwards [self_mem_nhdsWithin, hcut.eventually_lt_const zero_lt_one] with ε hε hsmall
    filter_upwards [ae_norm_sub_le R] with p hp
    change 0 < ε at hε
    have hbound := scaled_κ_le hε (p.2 - p.1)
      ((mul_le_mul_of_nonneg_left hp hε.le).trans hsmall.le)
    have hnonneg := mul_nonneg hε.le (κ_nonneg ((ε : ℂ) * (p.2 - p.1)))
    rw [Real.norm_eq_abs, abs_abs]
    calc
      _ ≤ |ε * κ ((ε : ℂ) * (p.2 - p.1))| + |2 / ‖p.2 - p.1‖| := abs_sub ..
      _ ≤ 4 / ‖p.2 - p.1‖ + 2 / ‖p.2 - p.1‖ := by
        rw [abs_of_nonneg hnonneg, abs_of_nonneg (by positivity : 0 ≤ 2 / ‖p.2 - p.1‖)]
        linarith
      _ = _ := by ring
  · exact .of_forall fun p ↦ tendsto_iff_dist_tendsto_zero.mp (tendsto_scaled_κ (p.2 - p.1))

theorem integrable_scaled_κ_sub (R ε : ℝ) :
    Integrable (fun p : ℂ × ℂ ↦ ε * κ ((ε : ℂ) * (p.2 - p.1))) ((disk R).prod (disk R)) := by
  by_cases h : ε = 0
  · simp [h]
  have hi := ((integrable_comp_smul_iff volume κ h).2 integrable_κ).const_mul ε
  exact integrable_sub_disk (f := fun d ↦ ε * κ ((ε : ℂ) * d)) hi.integrableOn

end HNCircleKernel

