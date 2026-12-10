import Submission.HNMeas.CircleAC

noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Metric CircleAC
open scoped Topology ENNReal symmDiff

namespace CircleSmooth

lemma tendsto_ac_measure {X I : Type*} [MeasurableSpace X] {l : Filter I}
    {ν μ : Measure X} [IsFiniteMeasure ν] [SigmaFinite μ] (h : ν ≪ μ)
    {s : I → Set X} (hs : ∀ i, MeasurableSet (s i))
    (ht : Tendsto (fun i => μ (s i)) l (𝓝 0)) : Tendsto (fun i => ν (s i)) l (𝓝 0) := by
  have hi : (∫⁻ x, ν.rnDeriv μ x ∂μ) ≠ ⊤ := (lintegral_rnDeriv h).trans_ne (measure_ne_top _ _)
  have hh := tendsto_setLIntegral_zero hi ht
  convert! hh using 1
  funext i
  rw [← withDensity_apply _ (hs i), Measure.withDensity_rnDeriv_eq _ _ h]

/-- With any compactly concentrated absolutely continuous observation law, translates of
measurable sets of possibly infinite Lebesgue measure vary continuously in measure. -/
lemma translates_stable {ν : Measure ℂ} [IsFiniteMeasure ν] (hν : ν ≪ volume)
    {R : ℝ} (hR : ∀ᵐ z ∂ν, ‖z‖ ≤ R) {s : Set ℂ} (hs : MeasurableSet s) (x : ℂ) :
    Tendsto (fun y : ℂ => ν (((y+·) ⁻¹' s) ∆ ((x+·) ⁻¹' s))) (𝓝 x) (𝓝 0) := by
  let f (y : ℂ) : C(ℂ,ℂ) := ⟨(y+·), continuous_const.add continuous_id⟩
  have hc : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.add continuous_snd)
  have hmp (y : ℂ) : MeasurePreserving (f y) volume volume := measurePreserving_add_left volume y
  let b := s ∩ closedBall x (R+1)
  have hb : MeasurableSet b := hs.inter isClosed_closedBall.measurableSet
  have hfin : volume b ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne
    (measure_mono inter_subset_right)
  have ht := tendsto_measure_symmDiff_preimage_nhds_zero (hc.tendsto x) (.of_forall hmp)
    (hmp x) hb.nullMeasurableSet hfin
  have hsmall := tendsto_ac_measure hν
    (fun y => ((hmp y).measurable hb).symmDiff ((hmp x).measurable hb)) ht
  apply hsmall.congr'
  filter_upwards [ball_mem_nhds x zero_lt_one] with y hy
  apply measure_congr
  filter_upwards [hR] with z hz
  have hyz : f y z ∈ closedBall x (R+1) := by
    change dist (y+z) x ≤ R+1
    simpa using (dist_triangle (y+z) y x).trans
      (add_le_add (by simpa using hz) (le_of_lt hy))
  have hxz : f x z ∈ closedBall x (R+1) := by
    change dist (x+z) x ≤ R+1
    simp; linarith
  apply propext
  change z ∈ ((f y ⁻¹' b) ∆ (f x ⁻¹' b)) ↔ z ∈ ((f y ⁻¹' s) ∆ (f x ⁻¹' s))
  simp only [Set.mem_symmDiff, Set.mem_preimage, b, Set.mem_inter_iff, hyz, hxz, and_true]

/-- Averaging with the normalized unit-circle kernel. -/
def T (f : ℂ → ℝ) (x : ℂ) : ℝ := ∫ u, f (x+u) ∂σ

/-- Circle mass of the color set `s` seen from a center. -/
def n (s : Set ℂ) (x : ℂ) : ℝ := σ.real ((x+·) ⁻¹' s)

/-- The bounded functions stable in mean under small shifts when observed on every
unit circle. This is closed under multiplication and contains circle mass functions. -/
structure Stable (f : ℂ → ℝ) : Prop where
  meas : Measurable f
  bdd : ∀ x, |f x| ≤ 1
  conv : ∀ x, Tendsto (fun y => ∫ u, |f (y+u) - f (x+u)| ∂σ) (𝓝 x) (𝓝 0)

lemma continuous_T (f : ℂ → ℝ) (h : Stable f) : Continuous (T f) := by
  have hi (x : ℂ) : Integrable (fun u : ℂ => f (x+u)) σ := Integrable.of_bound
    (h.meas.comp (by fun_prop : Measurable fun u : ℂ => x+u)).aestronglyMeasurable 1
    (.of_forall fun u => h.bdd _)
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun y => norm_nonneg _) _ (h.conv x)
  intro y
  rw [Real.norm_eq_abs, T, T, ←integral_sub (hi y) (hi x)]
  exact abs_integral_le_integral_abs

lemma stable_of_continuous {m : ℂ → ℝ} (hm : Continuous m) (hb : ∀y, |m y| ≤ 1) : Stable m := by
  refine ⟨hm.measurable, hb, ?_⟩; intro x
  have F := continuousAt_of_dominated (μ:=σ) (x₀:=x) (F := fun y u => |m (y+u)-m (x+u)|)
    (bound := fun _ => 2) (.of_forall fun _ => (by fun_prop : Continuous _).aestronglyMeasurable)
    (.of_forall fun y => .of_forall fun u => by
      simpa [one_add_one_eq_two] using (abs_sub _ _).trans (add_le_add (hb (y+u)) (hb (x+u))))
    (integrable_const _) (.of_forall fun _ => by fun_prop)
  simpa using F.tendsto

lemma Stable.mul {f g : ℂ → ℝ} (hf : Stable f) (hg : Stable g) : Stable (fun x => f x*g x) := by
  have linbound (a b c d : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
      |a*b-c*d| ≤ |b-d|+|a-c| := by
    rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
    exact (abs_add_le ..).trans (by rw [abs_mul, abs_mul]; nlinarith [abs_nonneg (b-d), abs_nonneg (a-c)])
  refine ⟨hf.meas.mul hg.meas, fun x => ?_, ?_⟩
  · rw [abs_mul]; exact mul_le_one₀ (hf.bdd _) (abs_nonneg _) (hg.bdd _)
  intro x
  have hi {k : ℂ → ℝ} (hk : Stable k) (y : ℂ) :
      Integrable (fun u:ℂ => |k (y+u)-k (x+u)|) σ := by
    apply Integrable.of_bound ((hk.meas.comp (by fun_prop)).sub (hk.meas.comp (by fun_prop))).abs.aestronglyMeasurable 2
    exact .of_forall fun u => by simpa [one_add_one_eq_two] using (abs_sub _ _).trans (add_le_add (hk.bdd (y+u)) (hk.bdd (x+u)))
  have hfg {y : ℂ} : Integrable (fun u:ℂ => |f (y+u)*g (y+u)-f (x+u)*g (x+u)|) σ := by
    have meas := hf.meas.mul hg.meas
    apply Integrable.of_bound ((meas.comp (by fun_prop)).sub (meas.comp (by fun_prop))).abs.aestronglyMeasurable 4
    exact .of_forall fun u => by
      simp only [Real.norm_eq_abs, abs_abs]
      calc _ ≤ |g (y+u)-g (x+u)|+|f (y+u)-f (x+u)| := linbound _ _ _ _ (hf.bdd _) (hg.bdd _)
           _ ≤ _ := by linarith [(abs_sub (g (y+u)) (g (x+u))).trans (add_le_add (hg.bdd _) (hg.bdd _)), (abs_sub (f (y+u)) (f (x+u))).trans (add_le_add (hf.bdd _) (hf.bdd _))]
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (fun y => (integral_mono hfg ((hi hg y).add (hi hf y)) (fun u => linbound _ _ _ _ (hf.bdd _) (hg.bdd _))).trans_eq (integral_add (hi hg y) (hi hf y)))
  simpa using (hg.conv x).add (hf.conv x)

/-- Planar sum law of two independent unit-circle samples. -/
def sumLaw : Measure ℂ := (σ.prod σ).map (fun p : ℂ × ℂ => p.1+p.2)

instance : IsProbabilityMeasure sumLaw := isProbabilityMeasure_map (by fun_prop)

lemma ae_bounded_sumLaw : ∀ᵐ z ∂sumLaw, ‖z‖ ≤ 2 := by
  apply (ae_map_iff (by fun_prop : AEMeasurable (fun p : ℂ × ℂ => p.1+p.2) _) (isClosed_le continuous_norm continuous_const).measurableSet).2
  apply (ae_prod_iff_ae_ae (p := fun p : ℂ × ℂ => ‖p.1+p.2‖ ≤ 2) (isClosed_le (by fun_prop) continuous_const).measurableSet).2
  filter_upwards [ae_norm_circleLaw 1] with u hu
  filter_upwards [ae_norm_circleLaw 1] with v hv
  calc ‖u+v‖ ≤ ‖u‖+‖v‖ := norm_add_le ..
       _ = _ := by norm_num [hu, hv]

lemma measurable_n {s : Set ℂ} (hs : MeasurableSet s) : Measurable (n s) :=
  (measurable_measure_prodMk_left (ν := σ) (hs.preimage (by fun_prop : Measurable (fun p : ℂ × ℂ => p.1+p.2)))).ennreal_toReal

lemma abs_n_le_one (s : Set ℂ) (x : ℂ) : |n s x| ≤ 1 := by
  rw [n, abs_of_nonneg measureReal_nonneg]
  simpa [measureReal_def] using (measureReal_mono (μ := σ) (subset_univ ((x+·) ⁻¹' s)))

lemma integral_n {s : Set ℂ} (hs : MeasurableSet s) :
    (∫ u, n s u ∂σ) = sumLaw.real s := by
  rw [sumLaw, map_measureReal_apply (by fun_prop) hs, Measure.real_def,
    prod_apply (hs.preimage (by fun_prop))]
  apply integral_toReal
  · exact (measurable_measure_prodMk_left (hs.preimage (by fun_prop : Measurable (fun p : ℂ × ℂ => p.1+p.2)))).aemeasurable
  · exact .of_forall fun _ => measure_lt_top _ _

lemma n_eq_T_indicator {s : Set ℂ} (hs : MeasurableSet s) :
    n s = T (s.indicator (1 : ℂ → ℝ)) := by
  funext x
  rw [T, n, ← integral_indicator_one (hs.preimage (by fun_prop : Measurable fun u:ℂ => x+u))]
  apply integral_congr_ae (.of_forall ?_)
  intro u
  by_cases h : x+u ∈ s <;> simp [Set.indicator, h]

lemma stable_n {s : Set ℂ} (hs : MeasurableSet s) : Stable (n s) := by
  refine ⟨measurable_n hs, abs_n_le_one s, ?_⟩
  intro x
  let d (y : ℂ) := ((y+·) ⁻¹' s) ∆ ((x+·) ⁻¹' s)
  have hd (y : ℂ) : MeasurableSet (d y) :=
    (hs.preimage (by fun_prop)).symmDiff (hs.preimage (by fun_prop))
  have ht := translates_stable sigma_sum_ac ae_bounded_sumLaw hs x
  have ht' : Tendsto (fun y => sumLaw.real (d y)) (𝓝 x) (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff fun y => measure_ne_top sumLaw (d y)).2 ht
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ ht'
  intro y
  rw [←integral_n (hd y)]
  have hk (u : ℂ) : |n s (y+u)-n s (x+u)| ≤ n (d y) u := by
    have := abs_measureReal_sub_le_measureReal_symmDiff (μ := σ)
      (hs.preimage (by fun_prop : Measurable fun v : ℂ => (y+u)+v)).nullMeasurableSet
      (hs.preimage (by fun_prop : Measurable fun v : ℂ => (x+u)+v)).nullMeasurableSet
    simpa [n, d, preimage_symmDiff, Set.preimage_preimage, Function.comp_def, add_assoc] using this
  apply integral_mono _ _ hk
  · apply Integrable.of_bound (((measurable_n hs).comp (by fun_prop)).sub ((measurable_n hs).comp (by fun_prop))).abs.aestronglyMeasurable 1
    exact .of_forall fun u => by
      change ‖|n s (y+u)-n s (x+u)|‖ ≤ 1
      rw [Real.norm_eq_abs, abs_abs]
      exact (hk u).trans ((le_abs_self _).trans (abs_n_le_one _ _))
  · exact Integrable.of_bound (measurable_n (hd y)).aestronglyMeasurable 1 (.of_forall (abs_n_le_one _))

theorem continuous_mask_prod_circle_mass {ι : Type*} (t : Finset ι)
    {s : ι → Set ℂ} (hs : ∀i ∈ t, MeasurableSet (s i))
    {m : ℂ → ℝ} (hm : Continuous m) (hb : ∀x, |m x| ≤ 1) :
    Continuous (T (fun x => m x * ∏ i ∈ t, n (s i) x)) := by
  classical
  apply continuous_T
  apply (stable_of_continuous hm hb).mul
  induction t using Finset.induction_on with
  | empty => exact stable_of_continuous (by simpa using (continuous_const (X:=ℂ) (y:=(1:ℝ)))) (by simp)
  | insert a t ha ih =>
    simpa [Finset.prod_insert ha] using (stable_n (hs a (by simp))).mul
      (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)))

end CircleSmooth

