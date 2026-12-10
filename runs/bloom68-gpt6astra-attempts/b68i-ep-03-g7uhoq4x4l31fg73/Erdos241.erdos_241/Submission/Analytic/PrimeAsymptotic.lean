import Submission.Analytic.LaplaceSmoothing
import Submission.Analytic.BandLimitedKernel
import Submission.Analytic.PrimeLaplace

/-! The bounded Tauberian monotonicity squeeze for the Chebyshev psi function. -/

open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform

namespace Erdos241.Analytic

/-- Convolving the unit step with an integrable kernel recovers its mass at infinity. -/
theorem tendsto_step_convolution {K : ℝ → ℂ} (hK : Integrable K) :
    Tendsto (fun t : ℝ ↦ ∫ v : ℝ, (if 0 ≤ t - v then (1 : ℂ) else 0) * K v)
      atTop (𝓝 (∫ v : ℝ, K v)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖K v‖)
  · filter_upwards with t
    exact (Measurable.ite (measurableSet_le measurable_const
      (measurable_const.sub measurable_id)) measurable_const
      measurable_const).aestronglyMeasurable.mul hK.aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with v
    split_ifs <;> simp
  · exact hK.norm
  · filter_upwards with v
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop v] with t ht
    simp [sub_nonneg.mpr ht]

/-- Integrability of a bounded real normalized prime sum against a translated kernel. -/
theorem integrable_B_convolution {k : ℝ → ℝ} (hk : Integrable k) (t : ℝ) :
    Integrable (fun v ↦ B (t - v) * k v) := by
  exact hk.bdd_mul
    (measurable_B.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (B_nonneg _)] using B_le (t - v))

/-- Every normalized band-limited smoothing of B tends to one. -/
theorem tendsto_B_convolution {K φ : ℝ → ℂ}
    (hK : Integrable K) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hKφ : K = FourierTransform.fourierInv φ) (hMass : (∫ v, K v) = 1) :
    Tendsto (fun t : ℝ ↦ ∫ v : ℝ, B (t - v) * (K v).re) atTop (𝓝 1) := by
  have hbLim := tendsto_integral_mul_of_laplace_boundary aestronglyMeasurable_b
    b_bounded b_eq_zero_of_neg continuousOn_G G_eq_laplace hK hφ hφc hKφ
  have hbLim' : Tendsto (fun t : ℝ ↦ ∫ v : ℝ, b (t - v) * K v) atTop (𝓝 0) := by
    convert hbLim using 1
    ext t
    rw [← integral_sub_left_eq_self (fun u ↦ b u * K (t - u)) volume t]
    simp only [sub_sub_cancel]
  have hsLim := tendsto_step_convolution hK
  rw [hMass] at hsLim
  have hsum := hbLim'.add hsLim
  have hbc (t : ℝ) : Integrable (fun v ↦ b (t - v) * K v) :=
    hK.bdd_mul (measurable_b.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun v ↦ norm_b_le (t - v))
  have hsc (t : ℝ) : Integrable
      (fun v ↦ (if 0 ≤ t - v then (1 : ℂ) else 0) * K v) := by
    apply hK.bdd_mul
      (Measurable.ite (measurableSet_le measurable_const
        (measurable_const.sub measurable_id)) measurable_const
        measurable_const).aestronglyMeasurable
    exact Eventually.of_forall fun v ↦ show
      ‖(if 0 ≤ t - v then (1 : ℂ) else 0)‖ ≤ (1 : ℝ) by split_ifs <;> norm_num
  have hsum' : Tendsto (fun t : ℝ ↦ ∫ v : ℝ, (B (t - v) : ℂ) * K v)
      atTop (𝓝 1) := by
    convert hsum using 1
    · ext t
      rw [← integral_add (hbc t) (hsc t)]
      apply integral_congr_ae
      filter_upwards with v
      simp only [b]
      ring
    · simp
  have hi (t : ℝ) : Integrable (fun v ↦ (B (t - v) : ℂ) * K v) := by
    apply hK.bdd_mul (c := Real.log 4 + 4)
      (Complex.measurable_ofReal.comp
        (measurable_B.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    exact Eventually.of_forall fun v ↦ by
      change ‖(B (t - v) : ℂ)‖ ≤ Real.log 4 + 4
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (B_nonneg _)]
        using B_le (t - v)
  have hr := (Complex.continuous_re.tendsto (1 : ℂ)).comp hsum'
  convert hr using 1
  · ext t
    change _ = RCLike.re (∫ v : ℝ, (B (t - v) : ℂ) * K v)
    simpa using integral_re (hi t)
  · simp

/-- Monotonicity of psi in exponential coordinates. -/
theorem B_slow_decrease {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    Real.exp (-(u - t)) * B t ≤ B u := by
  rw [B, if_pos ht, B, if_pos (ht.trans htu)]
  calc
    Real.exp (-(u - t)) * (Real.exp (-t) * Chebyshev.psi (Real.exp t)) =
        Real.exp (-u) * Chebyshev.psi (Real.exp t) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-u) * Chebyshev.psi (Real.exp u) :=
      mul_le_mul_of_nonneg_left (Chebyshev.psi_mono (Real.exp_le_exp.mpr htu))
        (Real.exp_pos _).le

/-- The corresponding upper bound looking backwards. -/
theorem B_le_exp_mul {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    B u ≤ Real.exp (t - u) * B t := by
  have hh := mul_le_mul_of_nonneg_left (B_slow_decrease hu hut)
    (Real.exp_pos (t - u)).le
  simpa only [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] using hh

/-- A positive kernel with a small tail traps B between its two shifted smoothings.
The tail correction uses the global Chebyshev bound, so no division by central mass is needed. -/
theorem B_convolution_bounds {k : ℝ → ℝ} (hk : Integrable k)
    (hk0 : ∀ v, 0 ≤ k v) (hMass : (∫ v, k v) = 1)
    {h δ t : ℝ} (hh : 0 ≤ h) (ht : 2 * h ≤ t)
    (hTail : (∫ v in (Icc (-h) h)ᶜ, k v) ≤ δ) :
    Real.exp (-(2 * h)) * B t ≤
        (∫ v : ℝ, B (t + h - v) * k v) + (Real.log 4 + 4) * δ ∧
      (∫ v : ℝ, B (t - h - v) * k v) ≤
        Real.exp (2 * h) * B t + (Real.log 4 + 4) * δ := by
  let m := ∫ v in Icc (-h) h, k v
  let q := ∫ v in (Icc (-h) h)ᶜ, k v
  have hmq : m + q = 1 := (integral_add_compl measurableSet_Icc hk).trans hMass
  have hq0 : 0 ≤ q := integral_nonneg fun v ↦ hk0 v
  have hm1 : m ≤ 1 := by linarith
  have hC0 : 0 ≤ Real.log 4 + 4 := by positivity
  have ht0 : 0 ≤ t := by linarith
  have hlo : Real.exp (-(2 * h)) * B t * m ≤
      ∫ v in Icc (-h) h, B (t + h - v) * k v := by
    have hi := setIntegral_mono_on
      ((hk.const_mul (Real.exp (-(2 * h)) * B t)).integrableOn)
      ((integrable_B_convolution hk (t + h)).integrableOn)
      measurableSet_Icc (fun v (hv : v ∈ Icc (-h) h) ↦ ?_)
    · simpa only [integral_const_mul] using hi
    · apply mul_le_mul_of_nonneg_right _ (hk0 v)
      calc
        Real.exp (-(2 * h)) * B t ≤ Real.exp (-((t + h - v) - t)) * B t :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hv.1])) (B_nonneg t)
        _ ≤ B (t + h - v) := B_slow_decrease ht0 (by linarith [hv.2])
  have hlo' : Real.exp (-(2 * h)) * B t * m ≤
      ∫ v : ℝ, B (t + h - v) * k v :=
    hlo.trans (setIntegral_le_integral (integrable_B_convolution hk (t + h))
      (Eventually.of_forall fun v ↦ mul_nonneg (B_nonneg _) (hk0 v)))
  have hfac : Real.exp (-(2 * h)) * B t ≤ Real.log 4 + 4 := by
    calc
      _ ≤ 1 * B t := mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.mpr (by linarith)) (B_nonneg t)
      _ ≤ Real.log 4 + 4 := by simpa using B_le t
  have herr : (Real.exp (-(2 * h)) * B t) * q ≤ (Real.log 4 + 4) * δ :=
    (mul_le_mul_of_nonneg_right hfac hq0).trans
      (mul_le_mul_of_nonneg_left hTail hC0)
  constructor
  · calc
      Real.exp (-(2 * h)) * B t =
          (Real.exp (-(2 * h)) * B t) * m +
          (Real.exp (-(2 * h)) * B t) * q := by rw [← mul_add, hmq, mul_one]
      _ ≤ _ := add_le_add hlo' herr
  · have hhi : (∫ v in Icc (-h) h, B (t - h - v) * k v) ≤
        Real.exp (2 * h) * B t * m := by
      have hi := setIntegral_mono_on
        ((integrable_B_convolution hk (t - h)).integrableOn)
        ((hk.const_mul (Real.exp (2 * h) * B t)).integrableOn)
        measurableSet_Icc (fun v (hv : v ∈ Icc (-h) h) ↦ ?_)
      · simpa only [integral_const_mul] using hi
      · apply mul_le_mul_of_nonneg_right _ (hk0 v)
        calc
          B (t - h - v) ≤ Real.exp (t - (t - h - v)) * B t :=
            B_le_exp_mul (by linarith [hv.2]) (by linarith [hv.1])
          _ ≤ Real.exp (2 * h) * B t := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (by linarith [hv.2])) (B_nonneg t)
    have hout : (∫ v in (Icc (-h) h)ᶜ, B (t - h - v) * k v) ≤
        (Real.log 4 + 4) * δ := by
      calc
        _ ≤ ∫ v in (Icc (-h) h)ᶜ, (Real.log 4 + 4) * k v :=
          setIntegral_mono_on ((integrable_B_convolution hk (t - h)).integrableOn)
            ((hk.const_mul _).integrableOn) measurableSet_Icc.compl
            (fun v _ ↦ mul_le_mul_of_nonneg_right (B_le _) (hk0 v))
        _ = (Real.log 4 + 4) * q := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hTail hC0
    calc
      _ = (∫ v in Icc (-h) h, B (t - h - v) * k v) +
          (∫ v in (Icc (-h) h)ᶜ, B (t - h - v) * k v) :=
        (integral_add_compl measurableSet_Icc (integrable_B_convolution hk (t - h))).symm
      _ ≤ Real.exp (2 * h) * B t * m + (Real.log 4 + 4) * δ := add_le_add hhi hout
      _ ≤ _ := add_le_add
        (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hm1
          (mul_nonneg (Real.exp_pos (2 * h)).le (B_nonneg t)))) le_rfl

/-- The real mass outside the central interval is controlled by the supplied norm tail. -/
theorem real_kernel_tail_le {K : ℝ → ℂ} (hK : Integrable K) (h : ℝ) :
    (∫ v in (Icc (-h) h)ᶜ, (K v).re) ≤
      ∫ v in {v : ℝ | h ≤ |v|}, ‖K v‖ := by
  calc
    _ ≤ ∫ v in (Icc (-h) h)ᶜ, ‖K v‖ :=
      setIntegral_mono_on hK.re.integrableOn hK.norm.integrableOn
        measurableSet_Icc.compl (fun v _ ↦ Complex.re_le_norm _)
    _ ≤ _ := setIntegral_mono_set hK.norm.integrableOn
      (Eventually.of_forall fun v ↦ norm_nonneg _) (Eventually.of_forall fun v hv ↦ by
        change h ≤ |v|
        by_contra hn
        have ha := abs_lt.mp (lt_of_not_ge hn)
        exact hv ⟨ha.1.le, ha.2.le⟩)

/-- Quantitative eventual bounds, with both kernel width and tail tending to zero. -/
theorem eventually_B_bounds {h : ℝ} (hh : 0 < h) :
    ∀ᶠ t : ℝ in atTop,
      Real.exp (-(2 * h)) * (1 - h - (Real.log 4 + 4) * h) ≤ B t ∧
        B t ≤ Real.exp (2 * h) * (1 + h + (Real.log 4 + 4) * h) := by
  obtain ⟨K, φ, hK, hφ, hφc, hKφ, hpos, hMass, hTail⟩ :=
    exists_bandLimited_kernel hh hh
  have hm : (∫ v : ℝ, (K v).re) = 1 := by
    simpa [hMass] using integral_re hK
  have htail : (∫ v in (Icc (-h) h)ᶜ, (K v).re) ≤ h :=
    (real_kernel_tail_le hK h).trans hTail.le
  have hc := tendsto_B_convolution hK hφ hφc hKφ hMass
  have hcplus : Tendsto (fun t : ℝ ↦ ∫ v : ℝ, B (t + h - v) * (K v).re)
      atTop (𝓝 1) := hc.comp (tendsto_atTop_add_const_right atTop h tendsto_id)
  have hcminus : Tendsto (fun t : ℝ ↦ ∫ v : ℝ, B (t - h - v) * (K v).re)
      atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg, Function.comp_def, id_eq] using
      hc.comp (tendsto_atTop_add_const_right atTop (-h) tendsto_id)
  filter_upwards [eventually_ge_atTop (2 * h),
    hcplus.eventually_lt_const (show 1 < 1 + h by linarith),
    hcminus.eventually_const_lt (show 1 - h < 1 by linarith)] with t ht hp hn
  obtain ⟨hlo, hhi⟩ := B_convolution_bounds hK.re (fun v ↦ (hpos v).2) hm hh.le ht htail
  simp only [RCLike.re_to_complex] at hlo hhi
  constructor
  · have haux : 1 - h - (Real.log 4 + 4) * h ≤ Real.exp (2 * h) * B t := by
      linarith
    calc
      _ ≤ Real.exp (-(2 * h)) * (Real.exp (2 * h) * B t) :=
        mul_le_mul_of_nonneg_left haux (Real.exp_pos _).le
      _ = B t := by rw [← mul_assoc, ← Real.exp_add]; simp
  · have haux : Real.exp (-(2 * h)) * B t ≤ 1 + h + (Real.log 4 + 4) * h := by
      linarith
    calc
      B t = Real.exp (2 * h) * (Real.exp (-(2 * h)) * B t) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left haux (Real.exp_pos _).le

/-- The normalized summatory prime function tends to its residue. -/
theorem tendsto_B : Tendsto B atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hl : Tendsto
        (fun h : ℝ ↦ Real.exp (-(2 * h)) * (1 - h - (Real.log 4 + 4) * h))
        (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous
          (fun h : ℝ ↦ Real.exp (-(2 * h)) * (1 - h - (Real.log 4 + 4) * h)) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left
        (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    obtain ⟨h, hhval, hh⟩ :=
      ((hl.eventually_const_lt ha).and self_mem_nhdsWithin).exists
    filter_upwards [eventually_B_bounds hh] with t ht
    exact hhval.trans_le ht.1
  · intro a ha
    have hl : Tendsto
        (fun h : ℝ ↦ Real.exp (2 * h) * (1 + h + (Real.log 4 + 4) * h))
        (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous
          (fun h : ℝ ↦ Real.exp (2 * h) * (1 + h + (Real.log 4 + 4) * h)) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left
        (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    obtain ⟨h, hhval, hh⟩ :=
      ((hl.eventually_lt_const ha).and self_mem_nhdsWithin).exists
    filter_upwards [eventually_B_bounds hh] with t ht
    exact ht.2.trans_lt hhval

/-- The prime number theorem in terms of the Chebyshev psi function. -/
theorem tendsto_psi_div :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  have hlim := tendsto_B.comp Real.tendsto_log_atTop
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  change B (Real.log x) = Chebyshev.psi x / x
  rw [B_eq_div (Real.log_nonneg hx), Real.exp_log hx0]

end Erdos241.Analytic
