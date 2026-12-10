import FormalConjecturesUtil
/-!
# Comparing exact finite crossings with observations from a nearby site
-/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.SitePalm
abbrev Plane := ℝ × ℝ
section Laws
variable {I U E : Type*} [MeasurableSpace U] [MeasurableSpace E]
def pointLaw (s : Finset I) (a : ℝ≥0) (z : I → E) : FiniteMeasure E :=
  ⟨a • ∑ i ∈ s, Measure.dirac (z i), inferInstance⟩
def sampleLaw (s : Finset I) (a : ℝ≥0) (κ : Measure U) [IsFiniteMeasure κ]
    (q : I → U → E) : FiniteMeasure E :=
  ⟨a • ∑ i ∈ s, κ.map (q i), inferInstance⟩
@[simp] theorem pointLaw_mass (s : Finset I) (a : ℝ≥0) (z : I → E) :
    (pointLaw s a z).mass = a * s.card := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  simp [pointLaw, Measure.finsetSum_apply]
  rfl
theorem sampleLaw_mass (s : Finset I) (a : ℝ≥0) (κ : Measure U) [IsProbabilityMeasure κ]
    (q : I → U → E) (hq : ∀ i, Measurable (q i)) :
    (sampleLaw s a κ q).mass = a * s.card := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass]
  simp [sampleLaw, Measure.finsetSum_apply, Measure.map_apply, hq]
  rfl
theorem lintegral_pointLaw (s : Finset I) (a : ℝ≥0) (z : I → E)
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂(pointLaw s a z) = a * ∑ i ∈ s, f (z i) := by
  simp [pointLaw, lintegral_finsetSum_measure, lintegral_dirac' _ hf]
  rfl
theorem lintegral_sampleLaw (s : Finset I) (a : ℝ≥0) (κ : Measure U) [IsFiniteMeasure κ]
    (q : I → U → E) (hq : ∀ i, Measurable (q i)) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w ∂(sampleLaw s a κ q) = a * ∑ i ∈ s, ∫⁻ u, f (q i u) ∂κ := by
  simp [sampleLaw, lintegral_finsetSum_measure, lintegral_map hf, hq]
  rfl
theorem integral_pointLaw (s : Finset I) (a : ℝ≥0) (z : I → E)
    {f : E → ℝ} (hf : Measurable f) :
    ∫ w, f w ∂(pointLaw s a z) = a * ∑ i ∈ s, f (z i) := by
  simp only [pointLaw, FiniteMeasure.toMeasure_mk, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]
  rw [integral_finsetSum_measure]
  · simp only [integral_dirac' _ _ hf.stronglyMeasurable]
  · exact fun i _ ↦ integrable_dirac' hf.stronglyMeasurable enorm_lt_top
theorem integral_sampleLaw (s : Finset I) (a : ℝ≥0) (κ : Measure U) [IsFiniteMeasure κ]
    (q : I → U → E) (hq : ∀ i, Measurable (q i)) {f : E → ℝ} (hf : Measurable f)
    (hi : ∀ i ∈ s, Integrable (fun u ↦ f (q i u)) κ) :
    ∫ w, f w ∂(sampleLaw s a κ q) = a * ∑ i ∈ s, ∫ u, f (q i u) ∂κ := by
  simp only [sampleLaw, FiniteMeasure.toMeasure_mk, integral_smul_nnreal_measure,
    NNReal.smul_def, smul_eq_mul]
  rw [integral_finsetSum_measure]
  · simp only [integral_map_of_stronglyMeasurable (hq _) hf.stronglyMeasurable]
  · exact fun i his ↦ (integrable_map_measure hf.aestronglyMeasurable (hq i).aemeasurable).2 (hi i his)
theorem abs_sample_sub_point_le (s : Finset I) (a : ℝ≥0) (κ : Measure U) [IsProbabilityMeasure κ]
    (q : I → U → E) (hq : ∀ i, Measurable (q i)) (z : I → E) {f : E → ℝ} (hf : Measurable f)
    (b : I → ℝ) (hb : ∀ i ∈ s, ∀ᵐ u ∂κ, |f (q i u) - f (z i)| ≤ b i) :
    |(∫ w, f w ∂(sampleLaw s a κ q)) - ∫ w, f w ∂(pointLaw s a z)| ≤ a * ∑ i ∈ s, b i := by
  have hi (i) (his : i ∈ s) : Integrable (fun u ↦ f (q i u)) κ := by
    have hd : Integrable (fun u ↦ f (q i u) - f (z i)) κ :=
      Integrable.of_bound ((hf.comp (hq i)).sub measurable_const).aestronglyMeasurable (b i) (hb i his)
    exact (hd.add (integrable_const (f (z i)))).congr (ae_of_all _ fun _ ↦ sub_add_cancel _ _)
  rw [integral_sampleLaw s a κ q hq hf hi, integral_pointLaw s a z hf, ← mul_sub,
    abs_mul, ← Finset.sum_sub_distrib]
  simp only [abs_of_nonneg (NNReal.coe_nonneg a)]
  apply mul_le_mul_of_nonneg_left _ a.2
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i his ↦ ?_)
  have h := norm_integral_le_of_norm_le_const (μ := κ) (f := fun u ↦ f (q i u) - f (z i)) (hb i his)
  simpa [integral_sub (hi i his) (integrable_const (f (z i)))] using h
theorem good_bad_bound (s bad : Finset I) (hbad : bad ⊆ s) (a : ℝ≥0)
    (κ : Measure U) [IsProbabilityMeasure κ] (q : I → U → E) (hq : ∀ i, Measurable (q i))
    (z : I → E) {f : E → ℝ} (hf : Measurable f) {A e : ℝ} (he : 0 ≤ e)
    (hA : ∀ x y, |f x - f y| ≤ A)
    (hg : ∀ i ∈ s, i ∉ bad → ∀ᵐ u ∂κ, |f (q i u) - f (z i)| ≤ e) :
    |(∫ w, f w ∂(sampleLaw s a κ q)) - ∫ w, f w ∂(pointLaw s a z)| ≤
      ((a : ℝ) * s.card) * e + ((a : ℝ) * bad.card) * A := by
  classical
  have h := abs_sample_sub_point_le s a κ q hq z hf (fun i ↦ e + if i ∈ bad then A else 0) (by
    intro i his
    by_cases hib : i ∈ bad
    · simpa [hib] using ae_of_all κ (fun u ↦ (hA (q i u) (z i)).trans (le_add_of_nonneg_left he))
    · simpa [hib] using hg i his hib)
  simpa [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.inter_eq_right.mpr hbad, mul_add, mul_assoc] using h
end Laws
structure Crossings (I T : Type*) where
  ids : Finset I
  pos : I → Plane
  tag : I → T
def areaWeight (R : ℝ) : ℝ≥0 := ⟨(R ^ 2)⁻¹, by positivity⟩
def unitWindow : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
theorem measurableSet_unitWindow : MeasurableSet unitWindow := measurableSet_Icc.prod measurableSet_Icc
abbrev unitNoise : Measure Plane := volume.restrict unitWindow
instance : IsProbabilityMeasure unitNoise where
  measure_univ := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, unitWindow, Measure.volume_eq_prod,
      Measure.prod_prod]; simp
theorem ae_norm_le_unitNoise : ∀ᵐ u ∂unitNoise, ‖u‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_unitWindow] with u hu
  rcases hu with ⟨⟨hl, hr⟩, ⟨hl', hr'⟩⟩
  simpa [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg hl'] using And.intro hr hr'
namespace Crossings
variable {I T : Type*} (c : Crossings I T)
def point (R : ℝ) (i : I) : Plane × T := (R⁻¹ • c.pos i, c.tag i)
def site (R : ℝ) (i : I) (u : Plane) : Plane × T := (R⁻¹ • (c.pos i - u), c.tag i)
def inWindow (R : ℝ) (K : Set Plane) : Finset I := by
  classical exact c.ids.filter fun i ↦ (c.point R i).1 ∈ K
theorem site_dist (R : ℝ) (i : I) (u : Plane) :
    dist (c.site R i u).1 (c.point R i).1 = ‖u‖ / |R| := by
  simp [site, point, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, div_eq_inv_mul]
variable [MeasurableSpace T]
@[fun_prop] theorem measurable_site (R : ℝ) (i : I) : Measurable (c.site R i) := by
  unfold site; fun_prop
def exactLaw (R : ℝ) (a : ℝ≥0) : FiniteMeasure (Plane × T) :=
  pointLaw c.ids a (c.point R)
def observed (R : ℝ) (a : ℝ≥0) (κ : Measure Plane) [IsFiniteMeasure κ] : FiniteMeasure (Plane × T) :=
  sampleLaw c.ids a κ (c.site R)
def localSum {V : Type*} [AddCommMonoid V] (R : ℝ) (W : Set Plane) (f : Plane × T → V) (y : Plane) : V :=
  ∑ i ∈ c.ids, W.indicator (fun u ↦ f (R⁻¹ • (c.pos i - u), c.tag i)) (c.pos i - y)
omit [MeasurableSpace T] in
theorem localSum_eq {V : Type*} [AddCommMonoid V] (R : ℝ) (W : Set Plane) [DecidablePred (· ∈ W)]
    (f : Plane × T → V) (y : Plane) :
    c.localSum R W f y = ∑ i ∈ c.ids, if c.pos i - y ∈ W then f (R⁻¹ • y, c.tag i) else 0 := by
  simp [localSum, Set.indicator_apply]
def visible (W : Set Plane) (y : Plane) : Finset I := by
  classical exact c.ids.filter fun i ↦ c.pos i - y ∈ W
omit [MeasurableSpace T] in
theorem localSum_macro_eq {V : Type*} [AddCommMonoid V] {R : ℝ} (hR : R ≠ 0) (W : Set Plane)
    (f : Plane × T → V) (X : Plane) :
    c.localSum R W f (R • X) = ∑ i ∈ c.visible W (R • X), f (X, c.tag i) := by
  classical
  simp [c.localSum_eq, visible, Finset.sum_filter, inv_smul_smul₀ hR]
theorem measurable_localSum {V : Type*} [AddCommMonoid V] [MeasurableSpace V] [MeasurableAdd₂ V] (R : ℝ) {W : Set Plane} (hW : MeasurableSet W)
    {f : Plane × T → V} (hf : Measurable f) : Measurable (c.localSum R W f) := by
  unfold localSum
  apply Finset.measurable_fun_sum
  exact fun i _ ↦ ((hf.comp (c.measurable_site R i)).indicator hW).comp (measurable_const.sub measurable_id)
theorem lintegral_observed_sites (R : ℝ) (a : ℝ≥0) {W : Set Plane} (hW : MeasurableSet W)
    [IsFiniteMeasure (volume.restrict W)] {f : Plane × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(c.observed R a (volume.restrict W)) = a * ∫⁻ y, c.localSum R W f y := by
  rw [observed, lintegral_sampleLaw c.ids a _ _ (c.measurable_site R) hf]
  congr 1
  unfold localSum
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl; intro i _
    rw [← lintegral_indicator hW]
    exact (lintegral_sub_left_eq_self (μ := volume) (W.indicator (fun u ↦ f (c.site R i u))) (c.pos i)).symm
  · exact fun i _ ↦ ((hf.comp (c.measurable_site R i)).indicator hW).comp (measurable_const.sub measurable_id)
theorem lintegral_observed_macro {R : ℝ} (hR : R ≠ 0) {W : Set Plane} (hW : MeasurableSet W)
    [IsFiniteMeasure (volume.restrict W)] {f : Plane × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(c.observed R (areaWeight R) (volume.restrict W)) =
      ∫⁻ X : Plane, c.localSum R W f (R • X) := by
  rw [c.lintegral_observed_sites R _ hW hf, ← lintegral_map (c.measurable_localSum R hW hf)
    (measurable_const_smul R), Measure.map_addHaar_smul volume hR, lintegral_smul_measure]
  simp [areaWeight, Module.finrank_prod, Module.finrank_self, abs_of_nonneg (sq_nonneg R), smul_eq_mul,
    ENNReal.ofReal, Real.toNNReal_of_nonneg (inv_nonneg.mpr (sq_nonneg R))]
  rfl
theorem lintegral_visible {R : ℝ} (hR : R ≠ 0) {W : Set Plane} (hW : MeasurableSet W)
    [IsFiniteMeasure (volume.restrict W)] {f : Plane × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(c.observed R (areaWeight R) (volume.restrict W)) =
      ∫⁻ X : Plane, ∑ i ∈ c.visible W (R • X), f (X, c.tag i) := by
  simp_rw [c.lintegral_observed_macro hR hW hf, c.localSum_macro_eq hR]
theorem integral_visible {R : ℝ} (hR : R ≠ 0) {W : Set Plane} (hW : MeasurableSet W)
    [IsFiniteMeasure (volume.restrict W)] {f : Plane × T → ℝ} (hf : Measurable f)
    (hi : ∀ i ∈ c.ids, IntegrableOn (fun u ↦ f (c.site R i u)) W) :
    ∫ z, f z ∂(c.observed R (areaWeight R) (volume.restrict W)) =
      ∫ X : Plane, ∑ i ∈ c.visible W (R • X), f (X, c.tag i) := by
  have h1 (i) (his : i ∈ c.ids) := (integrable_indicator_iff hW).2 (hi i his)
  calc
    _ = (areaWeight R : ℝ) * ∫ y, c.localSum R W f y := by
      rw [observed, integral_sampleLaw _ _ _ _ (c.measurable_site R) hf hi]
      congr 1
      change _ = ∫ y, ∑ i ∈ c.ids, W.indicator (fun u ↦ f (c.site R i u)) (c.pos i - y)
      rw [integral_finsetSum _ (fun i his ↦ (h1 i his).comp_sub_left (c.pos i))]
      apply Finset.sum_congr rfl; intro i _
      rw [← integral_indicator hW]
      exact (integral_sub_left_eq_self (W.indicator (fun u ↦ f (c.site R i u))) volume _).symm
    _ = ∫ X : Plane, c.localSum R W f (R • X) := by
      rw [← integral_map_of_stronglyMeasurable (measurable_const_smul R) (c.measurable_localSum R hW hf).stronglyMeasurable,
        Measure.map_addHaar_smul volume hR, integral_smul_measure]
      simp [areaWeight, Module.finrank_prod, Module.finrank_self, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg R))]
      exact Or.inl rfl
    _ = _ := integral_congr_ae (.of_forall (c.localSum_macro_eq hR W f))
theorem local_modulus_bound (R : ℝ) (a : ℝ≥0) (κ : Measure Plane) [IsProbabilityMeasure κ]
    {K : Set Plane} {f : Plane × T → ℝ} (hf : Measurable f)
    (hsupp : ∀ x ∉ K, ∀ t, f (x,t) = 0) {d H e : ℝ} (hdH : d ≤ H)
    (hu : ∀ᵐ u ∂κ, ‖u‖ / |R| ≤ d)
    (hmod : ∀ x y t, dist x y ≤ d → |f (x,t) - f (y,t)| ≤ e) :
    |(∫ z, f z ∂(c.observed R a κ)) - ∫ z, f z ∂(c.exactLaw R a)| ≤
      ((a : ℝ) * (c.inWindow R (Metric.cthickening H K)).card) * e := by
  classical
  let P := fun i ↦ (c.point R i).1 ∈ Metric.cthickening H K
  have h := abs_sample_sub_point_le c.ids a κ (c.site R) (c.measurable_site R) (c.point R) hf
    (fun i ↦ if P i then e else 0) (by
      intro i _; filter_upwards [hu] with u hu'
      have hdist := (c.site_dist R i u).le.trans hu'
      by_cases hP : P i
      · simpa [hP, point, site] using hmod _ _ (c.tag i) hdist
      · have h1 : (c.point R i).1 ∉ K := fun hk ↦ hP (Metric.self_subset_cthickening K hk)
        have h2 : (c.site R i u).1 ∉ K := fun hk ↦ hP (Metric.mem_cthickening_of_dist_le _ _ H K hk
          ((dist_comm _ _).le.trans (hdist.trans hdH)))
        simp [hP, point, site] at h1 h2 ⊢
        rw [hsupp _ h2, hsupp _ h1]; simp)
  simpa [observed, exactLaw, inWindow, P, ← Finset.sum_filter, mul_assoc] using h
end Crossings
section LocalLimit
variable {J : Type*} {I : J → Type*} {T : Type*} {F : Filter J}
theorem tendsto_radius {R : J → ℝ} (D : ℝ) (hR : Tendsto R F atTop) :
    Tendsto (fun j ↦ D / |R j|) F (𝓝 0) := by
  have h : Tendsto (fun j ↦ (R j)⁻¹) F (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  simpa [div_eq_mul_inv, abs_inv] using (tendsto_const_nhds (x := D)).mul h.abs
theorem same_limit_iff {g f : J → ℝ} {l : ℝ} (h : Tendsto (fun j ↦ g j - f j) F (𝓝 0)) :
    Tendsto g F (𝓝 l) ↔ Tendsto f F (𝓝 l) := by
  exact ⟨fun hg ↦ by simpa using hg.sub h, fun hf ↦ by simpa using h.add hf⟩
end LocalLimit
section Perturbed
variable {J : Type*} {F : Filter J} {I : J → Type*} {E U : Type*}
  [MeasurableSpace E] [MeasurableSpace U]
theorem tendsto_good_bad_sub (s bad : ∀ j, Finset (I j)) (hb : ∀ j, bad j ⊆ s j)
    (a : J → ℝ≥0) (κ : J → Measure U) [∀ j, IsProbabilityMeasure (κ j)]
    (q : ∀ j, I j → U → E) (hq : ∀ j i, Measurable (q j i)) (z : ∀ j, I j → E)
    {M : ℝ} (hM : ∀ᶠ j in F, (a j : ℝ) * (s j).card ≤ M)
    (hbad : Tendsto (fun j ↦ (a j : ℝ) * (bad j).card) F (𝓝 0))
    {e : J → ℝ} (he : Tendsto e F (𝓝 0)) {f : E → ℝ} (hf : Measurable f) {A : ℝ}
    (hA : ∀ x y, |f x - f y| ≤ A)
    (hg : ∀ᶠ j in F, ∀ i ∈ s j, i ∉ bad j → ∀ᵐ u ∂κ j, |f (q j i u) - f (z j i)| ≤ e j) :
    Tendsto (fun j ↦ (∫ w, f w ∂(sampleLaw (s j) (a j) (κ j) (q j))) -
      ∫ w, f w ∂(pointLaw (s j) (a j) (z j))) F (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
    (g := fun j ↦ M * |e j| + ((a j : ℝ) * (bad j).card) * A)
  · filter_upwards [hM, hg] with j hj hgj
    rw [Real.dist_eq, sub_zero]
    apply (good_bad_bound (s j) (bad j) (hb j) (a j) (κ j) (q j) (hq j) (z j) hf
      (abs_nonneg (e j)) hA (fun i hi hnb ↦ (hgj i hi hnb).mono fun _ h ↦ h.trans (le_abs_self _))).trans
    gcongr
  · simpa using ((tendsto_const_nhds (x := M)).mul he.abs).add (hbad.mul_const A)
variable [PseudoMetricSpace E] [OpensMeasurableSpace E] [F.IsCountablyGenerated]
theorem finite_tendsto_of_mass_of_BL {ν : J → FiniteMeasure E} {μ : FiniteMeasure E}
    (hm : Tendsto (fun j ↦ (ν j).mass) F (𝓝 μ.mass))
    (ht : ∀ f : E →ᵇ ℝ, (∃ L, LipschitzWith L f) →
      Tendsto (fun j ↦ ∫ w, f w ∂(ν j)) F (𝓝 (∫ w, f w ∂μ))) : Tendsto ν F (𝓝 μ) := by
  by_cases hμ : μ = 0
  · subst μ; exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  rcases isEmpty_or_nonempty E with hE | hE
  · exact False.elim (hμ (FiniteMeasure.toMeasure_injective (Measure.eq_zero_of_isEmpty _)))
  apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass _ hm
  apply tendsto_iff_forall_lipschitz_integral_tendsto.2
  intro f hf hL
  let g : E →ᵇ ℝ := { toFun := f, continuous_toFun := hL.choose_spec.continuous, map_bounded' := hf }
  have hz := μ.mass_nonzero_iff.mpr hμ
  have hi : Tendsto (fun j ↦ ((ν j).mass : ℝ)⁻¹) F (𝓝 (μ.mass : ℝ)⁻¹) :=
    ((NNReal.continuous_coe.tendsto _).comp hm).inv₀ (NNReal.coe_ne_zero.mpr hz)
  have eqn (v : FiniteMeasure E) (hv : v ≠ 0) :
      (∫ w, f w ∂v.normalize) = (v.mass : ℝ)⁻¹ * ∫ w, g w ∂v := by
    rw [v.toMeasure_normalize_eq_of_nonzero hv, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv]; rfl
  rw [eqn μ hμ]
  exact (hi.mul (ht g hL)).congr' ((hm.eventually_ne hz).mono fun j hj ↦ (eqn _ ((ν j).mass_nonzero_iff.1 hj)).symm)
theorem good_bad_weak_iff (s bad : ∀ j, Finset (I j)) (hb : ∀ j, bad j ⊆ s j)
    (a : J → ℝ≥0) (κ : J → Measure U) [∀ j, IsProbabilityMeasure (κ j)]
    (q : ∀ j, I j → U → E) (hq : ∀ j i, Measurable (q j i)) (z : ∀ j, I j → E)
    {M : ℝ} (hM : ∀ᶠ j in F, (a j : ℝ) * (s j).card ≤ M)
    (hbad : Tendsto (fun j ↦ (a j : ℝ) * (bad j).card) F (𝓝 0))
    {d : J → ℝ} (hd : Tendsto d F (𝓝 0))
    (hg : ∀ᶠ j in F, ∀ i ∈ s j, i ∉ bad j → ∀ᵐ u ∂κ j, dist (q j i u) (z j i) ≤ d j)
    {μ : FiniteMeasure E} :
    Tendsto (fun j ↦ sampleLaw (s j) (a j) (κ j) (q j)) F (𝓝 μ) ↔
      Tendsto (fun j ↦ pointLaw (s j) (a j) (z j)) F (𝓝 μ) := by
  have iff_test (f : E →ᵇ ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) {l : ℝ} :
      Tendsto (fun j ↦ ∫ w, f w ∂(sampleLaw (s j) (a j) (κ j) (q j))) F (𝓝 l) ↔
      Tendsto (fun j ↦ ∫ w, f w ∂(pointLaw (s j) (a j) (z j))) F (𝓝 l) := by
    apply same_limit_iff
    apply tendsto_good_bad_sub s bad hb a κ q hq z hM hbad (e := fun j ↦ L * d j)
      (by simpa using (tendsto_const_nhds (x := (L : ℝ))).mul hd) f.continuous.measurable
      (fun x y ↦ f.dist_le_two_norm x y)
    filter_upwards [hg] with j hj
    exact fun i hi hb' ↦ (hj i hi hb').mono fun u hu ↦
      (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hu L.2)
  constructor <;> intro h <;> apply finite_tendsto_of_mass_of_BL
  · simpa only [pointLaw_mass, sampleLaw_mass _ _ _ _ (hq _)] using h.mass
  · exact fun f ⟨_, hL⟩ ↦ (iff_test f hL).1 (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h f)
  · simpa only [pointLaw_mass, sampleLaw_mass _ _ _ _ (hq _)] using h.mass
  · exact fun f ⟨_, hL⟩ ↦ (iff_test f hL).2 (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h f)
end Perturbed
theorem observed_weak_iff {J : Type*} {F : Filter J} [F.IsCountablyGenerated] {I : J → Type*}
    {T : Type*} [MeasurableSpace T] [PseudoMetricSpace T] [OpensMeasurableSpace T]
    (c : ∀ j, Crossings (I j) T) {a : J → ℝ≥0} {R : J → ℝ} {κ : J → Measure Plane}
    [∀ j, IsProbabilityMeasure (κ j)] (hR : Tendsto R F atTop)
    {M : ℝ} (hM : ∀ᶠ j in F, (a j : ℝ) * (c j).ids.card ≤ M)
    {D : ℝ} (hκ : ∀ᶠ j in F, ∀ᵐ u ∂κ j, ‖u‖ ≤ D) {μ : FiniteMeasure (Plane × T)} :
    Tendsto (fun j ↦ (c j).observed (R j) (a j) (κ j)) F (𝓝 μ) ↔
      Tendsto (fun j ↦ (c j).exactLaw (R j) (a j)) F (𝓝 μ) := by
  apply good_bad_weak_iff (fun j ↦ (c j).ids) (fun _ ↦ ∅) (by simp) a κ
    (fun j ↦ (c j).site (R j)) (fun j ↦ (c j).measurable_site (R j))
    (fun j ↦ (c j).point (R j)) hM (by simp; exact tendsto_const_nhds) (tendsto_radius D hR)
  filter_upwards [hκ] with j hj
  intro i _ _; filter_upwards [hj] with u hu
  rw [Prod.dist_eq]
  change max _ (dist ((c j).tag i) ((c j).tag i)) ≤ _
  rw [dist_self, max_eq_left dist_nonneg, Crossings.site_dist]
  exact div_le_div_of_nonneg_right hu (abs_nonneg _)
theorem tendsto_observed_of_exact {J : Type*} {F : Filter J} [F.IsCountablyGenerated] {I : J → Type*}
    {T : Type*} [MeasurableSpace T] [PseudoMetricSpace T] [OpensMeasurableSpace T]
    (c : ∀ j, Crossings (I j) T) {a : J → ℝ≥0} {R : J → ℝ} {κ : J → Measure Plane}
    [∀ j, IsProbabilityMeasure (κ j)] (hR : Tendsto R F atTop)
    {D : ℝ} (hκ : ∀ᶠ j in F, ∀ᵐ u ∂κ j, ‖u‖ ≤ D) {μ : FiniteMeasure (Plane × T)}
    (h : Tendsto (fun j ↦ (c j).exactLaw (R j) (a j)) F (𝓝 μ)) :
    Tendsto (fun j ↦ (c j).observed (R j) (a j) (κ j)) F (𝓝 μ) := by
  refine (observed_weak_iff c hR (M := (μ.mass : ℝ) + 1) ?_ hκ).2 h
  have hm := ((NNReal.continuous_coe.tendsto _).comp h.mass).eventually_le_const (lt_add_one (μ.mass : ℝ))
  simpa only [Function.comp_def, Crossings.exactLaw, pointLaw_mass, NNReal.coe_mul, NNReal.coe_natCast] using hm
theorem finite_tendsto_apply_of_null_frontier {J E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] {F : Filter J} {ν : J → FiniteMeasure E} {μ : FiniteMeasure E}
    (h : Tendsto ν F (𝓝 μ)) {S : Set E} (hS : μ (frontier S) = 0) :
    Tendsto (fun j ↦ ν j S) F (𝓝 (μ S)) := by
  by_cases hμ : μ = 0
  · subst μ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.mass
      (fun _ ↦ zero_le) (fun j ↦ (ν j).apply_le_mass S)
  rcases isEmpty_or_nonempty E with hE | hE
  · exact False.elim (hμ (FiniteMeasure.toMeasure_injective (Measure.eq_zero_of_isEmpty _)))
  have hnorm := FiniteMeasure.tendsto_normalize_of_tendsto h hμ
  have hnull : μ.normalize (frontier S) = 0 := by rw [μ.normalize_eq_of_nonzero hμ, hS, mul_zero]
  have hs := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hnorm hnull
  simpa only [← FiniteMeasure.self_eq_mass_mul_normalize] using h.mass.mul hs
end Erdos101.SitePalm
