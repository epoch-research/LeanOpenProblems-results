import Mathlib
import Submission.HNDraft.RadonContact

/-! # Positive-measure coincidences in real charts

The parameter can lie in any real normed space (in particular, `ℂ`). The chart is only `C¹`
at the base point and only agrees with a translation as a germ on the base slice.
-/

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal ContDiff

namespace HNChart15

/-- Lebesgue outer measure on a real interval (or any set `I`) is distorted under pullback
by at most the inverse Lipschitz constant. No measurability of `I`, `S`, or `f` is needed. -/
theorem volume_preimage_inter_le {I : Set ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : AntilipschitzWith K (fun t : I => f t)) (S : Set ℝ) :
    volume (f ⁻¹' S ∩ I) ≤ (K : ℝ≥0∞) * volume S := by
  have h := hf.hausdorffMeasure_preimage_le (d := 1) zero_le_one S
  change μH[1] (((↑) : I → ℝ) ⁻¹' (f ⁻¹' S)) ≤ _ at h
  rw [isometry_subtype_coe.hausdorffMeasure_preimage (Or.inl zero_le_one)] at h
  simpa using h

/-- A finite-scale coincidence estimate. The mass in the source beats even the entire
possible preimage of the target's deficit. -/
theorem volume_coinc_pos_of_lt {f : ℝ → ℝ} {B C I J : Set ℝ} {K : ℝ≥0}
    (hf : AntilipschitzWith K (fun t : I => f t)) (hm : MapsTo f I J)
    (hlt : (K : ℝ≥0∞) * volume (J \ C) < volume (B ∩ I)) :
    0 < volume ({t ∈ B | f t ∈ C} ∩ I) := by
  have hcov : B ∩ I ⊆ ({t ∈ B | f t ∈ C} ∩ I) ∪ (f ⁻¹' (J \ C) ∩ I) := by
    intro t ht
    by_cases h : f t ∈ C
    · exact Or.inl ⟨⟨ht.1, h⟩, ht.2⟩
    · exact Or.inr ⟨⟨hm ht.2, h⟩, ht.2⟩
  have hle := (measure_mono (μ := volume) hcov).trans (measure_union_le _ _)
  by_contra! hz
  rw [nonpos_iff_eq_zero.mp hz, zero_add] at hle
  exact hlt.not_ge (hle.trans (volume_preimage_inter_le hf _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E × ℝ → ℝ} {d₀ : E} {t₀ s : ℝ}

/-- Uniform inverse Lipschitz control on a slice, together with localization of its image.
The ball radius is chosen *before* the neighborhood of the chart parameter. -/
theorem eventually_slice_control (hF : ContDiffAt ℝ 1 F (d₀, t₀))
    (htrace : ∀ᶠ t in 𝓝 t₀, F (d₀, t) = t + s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ d in 𝓝 d₀,
      AntilipschitzWith 2 (fun t : closedBall t₀ r => F (d, t)) ∧
      MapsTo (fun t => F (d, t)) (closedBall t₀ r) (closedBall (t₀ + s) (2 * r)) := by
  let L := fderiv ℝ F (d₀, t₀)
  have hstrict : HasStrictFDerivAt F L (d₀, t₀) := hF.hasStrictFDerivAt one_ne_zero
  have hslice : HasFDerivAt (fun t => F (d₀, t)) (ContinuousLinearMap.id ℝ ℝ) t₀ :=
    ((hasFDerivAt_id t₀).add_const s).congr_of_eventuallyEq htrace
  have hL (v : ℝ) : L (0, v) = v := DFunLike.congr_fun
    ((hstrict.hasFDerivAt.comp t₀ (hasFDerivAt_prodMk_right d₀ t₀)).unique hslice) v
  obtain ⟨W, hW, happ⟩ := hstrict.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  obtain ⟨D, hD, V, hV, hDV⟩ := mem_nhds_prod_iff.mp hW
  have hdist {d : E} (hd : d ∈ D) {x y : ℝ} (hx : x ∈ V) (hy : y ∈ V) :
      dist x y ≤ 2 * dist (F (d, x)) (F (d, y)) ∧
      dist (F (d, x)) (F (d, y)) ≤ (3/2) * dist x y := by
    have h := happ (d, x) (hDV ⟨hd, hx⟩) (d, y) (hDV ⟨hd, hy⟩)
    have he : |F (d, x) - F (d, y) - (x-y)| ≤ (1/2) * |x-y| := by
      simpa [Prod.mk_sub_mk, hL, Prod.norm_def, Real.norm_eq_abs] using h
    obtain ⟨hl, hu⟩ := abs_le.mp ((abs_abs_sub_abs_le_abs_sub _ _).trans he)
    simp only [Real.dist_eq]
    constructor <;> linarith
  have hbase : Tendsto (fun d => F (d, t₀)) (𝓝 d₀) (𝓝 (t₀ + s)) := by
    rw [← htrace.self_of_nhds]
    exact hF.continuousAt.tendsto.comp (continuousAt_id.prodMk continuousAt_const).tendsto
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    (eventually_closedBall_subset hV).filter_mono nhdsWithin_le_nhds] with r hr hrV
  have hr' : 0 < r := hr
  filter_upwards [hD, hbase.eventually (ball_mem_nhds _ (half_pos hr'))] with d hd hc
  constructor
  · apply AntilipschitzWith.of_le_mul_dist
    intro x y
    exact (hdist hd (hrV x.property) (hrV y.property)).1
  · intro t ht
    have hu := (hdist hd (hrV ht) (mem_of_mem_nhds hV)).2
    have hb := mem_ball.mp hc
    have ht' := mem_closedBall.mp ht
    apply mem_closedBall.mpr
    linarith [dist_triangle (F (d, t)) (F (d, t₀)) (t₀ + s)]

/-- The exact closed-ball, `ℝ≥0∞`-valued ratio of the Lebesgue density theorem. -/
def DensityOneAt (B : Set ℝ) (x : ℝ) : Prop :=
  Tendsto (fun r => volume (B ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1)

/-- Inner density one, expressed as a small *outer* measure of the missing part. -/
def VanishingDefectAt (C : Set ℝ) (y : ℝ) : Prop :=
  Tendsto (fun r => volume (closedBall y r \ C) / volume (closedBall y r)) (𝓝[>] 0) (𝓝 0)

theorem ae_densityOneAt (B : Set ℝ) : ∀ᵐ x ∂volume.restrict B, DensityOneAt B x :=
  Besicovitch.ae_tendsto_measure_inter_div volume B

/-- Null-measurability is enough to pass from outer density one to inner density one. -/
theorem DensityOneAt.vanishingDefectAt {C : Set ℝ} {y : ℝ} (h : DensityOneAt C y)
    (hm : NullMeasurableSet C volume) : VanishingDefectAt C y := by
  have hlim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have he := congrArg (· / volume (closedBall y r)) (measure_inter_add_sdiff₀ (closedBall y r) hm)
  simp only [ENNReal.add_div, inter_comm (closedBall y r) C,
    ENNReal.div_self (measure_closedBall_pos volume y hr).ne' measure_closedBall_lt_top.ne] at he
  exact (ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top ((add_comm _ _).trans he)).symm

/-- Inner density one implies the usual outer-measure ratio even for a nonmeasurable set. -/
theorem VanishingDefectAt.densityOneAt {C : Set ℝ} {y : ℝ} (h : VanishingDefectAt C y) :
    DensityOneAt C y := by
  have hlim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) h
    (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    apply tsub_le_iff_right.mpr
    have he := ENNReal.div_le_div_right (measure_le_inter_add_sdiff volume (closedBall y r) C)
      (volume (closedBall y r))
    simpa only [ENNReal.add_div, inter_comm (closedBall y r) C,
      ENNReal.div_self (measure_closedBall_pos volume y hr).ne' measure_closedBall_lt_top.ne] using he
  · exact .of_forall fun _ => (ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans
      ENNReal.div_self_le_one

/-- Monotonicity lets one obtain density in both sets from density in their overlap. -/
theorem DensityOneAt.mono {A B : Set ℝ} {x : ℝ} (h : DensityOneAt A x) (hAB : A ⊆ B) :
    DensityOneAt B x := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · exact fun r => ENNReal.div_le_div_right (measure_mono (inter_subset_inter_left _ hAB)) _
  · exact fun _ => (ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans
      ENNReal.div_self_le_one

/-- Transport real density along the translation in the base trace. -/
theorem densityOneAt_preimage_add_iff (C : Set ℝ) (x s : ℝ) :
    DensityOneAt ((fun t => t + s) ⁻¹' C) x ↔ DensityOneAt C (x + s) := by
  have hball (r : ℝ) : (fun t : ℝ => t + s) ⁻¹' closedBall (x+s) r = closedBall x r := by
    ext t; simp only [mem_preimage, mem_closedBall, dist_add_right]
  have hnum (r : ℝ) : volume (((fun t => t+s) ⁻¹' C) ∩ closedBall x r) =
      volume (C ∩ closedBall (x+s) r) := by
    rw [← hball, ← preimage_inter, measure_preimage_add_right]
  simp only [DensityOneAt, hnum, Real.volume_closedBall]

/-- Both density hypotheses of a translated chart hold a.e. on the trace overlap. -/
theorem ae_densityOneAt_pair (B C : Set ℝ) (s : ℝ) :
    ∀ᵐ x ∂volume.restrict (B ∩ (fun t => t + s) ⁻¹' C), DensityOneAt B x ∧ DensityOneAt C (x+s) := by
  filter_upwards [ae_densityOneAt (B ∩ (fun t => t + s) ⁻¹' C)] with x hx
  exact ⟨hx.mono inter_subset_left, (densityOneAt_preimage_add_iff C x s).mp (hx.mono inter_subset_right)⟩

private lemma eventually_measure_gap {B C : Set ℝ} {x y : ℝ}
    (hB : DensityOneAt B x) (hC : VanishingDefectAt C y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * volume (closedBall y (2 * r) \ C) < volume (B ∩ closedBall x r) := by
  have hBr : Tendsto (fun r => volume.real (B ∩ closedBall x r) / volume.real (closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hB
  have hCr : Tendsto (fun r => volume.real (closedBall y r \ C) / volume.real (closedBall y r))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hC
  have hdouble : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos (by norm_num) hr
  filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hBr).1 (1/2) (by norm_num),
    hdouble.eventually ((tendsto_order.mp hCr).2 (1/8) (by norm_num))] with r (hr : 0 < r) hb hc
  rw [Real.volume_real_closedBall hr.le] at hb
  rw [Real.volume_real_closedBall (by positivity : 0 ≤ 2*r)] at hc
  have hb' := (lt_div_iff₀ (by positivity)).mp hb
  have hc' := (div_lt_iff₀ (by positivity)).mp hc
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (by simp)
    (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne))
    (measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)).mp
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def]
  linarith

/-- At all sufficiently small fixed radii there is positive coincidence mass for *every*
nearby parameter. No measurability assumptions when the target has vanishing outer defect. -/
theorem eventually_volume_coinc_pos_of_defect {B C : Set ℝ}
    (hF : ContDiffAt ℝ 1 F (d₀, t₀)) (htrace : ∀ᶠ t in 𝓝 t₀, F (d₀, t) = t + s)
    (hB : DensityOneAt B t₀) (hC : VanishingDefectAt C (t₀ + s)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ d in 𝓝 d₀,
      0 < volume ({t ∈ B | F (d, t) ∈ C} ∩ closedBall t₀ r) := by
  filter_upwards [eventually_measure_gap hB hC, eventually_slice_control hF htrace] with r hr hctrl
  filter_upwards [hctrl] with d ⟨hinv, hmap⟩ using volume_coinc_pos_of_lt hinv hmap (by simpa using hr)

/-- Standard density-point form. Only the target set needs to be Lebesgue measurable. -/
theorem eventually_volume_coinc_pos {B C : Set ℝ}
    (hF : ContDiffAt ℝ 1 F (d₀, t₀)) (htrace : ∀ᶠ t in 𝓝 t₀, F (d₀, t) = t + s)
    (hB : DensityOneAt B t₀) (hC : DensityOneAt C (t₀ + s)) (hm : NullMeasurableSet C volume) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ d in 𝓝 d₀,
      0 < volume ({t ∈ B | F (d, t) ∈ C} ∩ closedBall t₀ r) :=
  eventually_volume_coinc_pos_of_defect hF htrace hB (hC.vanishingDefectAt hm)

/-- The identity-trace, single-set specialization. -/
theorem eventually_volume_self_coinc_pos {B : Set ℝ}
    (hF : ContDiffAt ℝ 1 F (d₀, t₀)) (htrace : ∀ᶠ t in 𝓝 t₀, F (d₀, t) = t)
    (hB : DensityOneAt B t₀) (hm : NullMeasurableSet B volume) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ d in 𝓝 d₀,
      0 < volume ({t ∈ B | F (d, t) ∈ B} ∩ closedBall t₀ r) :=
  eventually_volume_coinc_pos (s := 0) hF (by simpa using htrace) hB (by simpa using hB) hm

/-- Retain a product-neighborhood germ in the positive-measure conclusion. For instance `P` can
be the local equation that defines the chart, or restrict the source to a prescribed open arc. -/
theorem eventually_volume_coinc_pos_of_germ {B C : Set ℝ} {P : E × ℝ → Prop}
    (hF : ContDiffAt ℝ 1 F (d₀, t₀)) (htrace : ∀ᶠ t in 𝓝 t₀, F (d₀, t) = t + s)
    (hB : DensityOneAt B t₀) (hC : DensityOneAt C (t₀ + s)) (hm : NullMeasurableSet C volume)
    (hP : ∀ᶠ p in 𝓝 (d₀, t₀), P p) :
    ∀ᶠ d in 𝓝 d₀, 0 < volume {t ∈ B | F (d, t) ∈ C ∧ P (d, t)} := by
  obtain ⟨D, hD, V, hV, hDV⟩ := mem_nhds_prod_iff.mp hP
  obtain ⟨r, hrV, hr⟩ := (((eventually_closedBall_subset hV).filter_mono nhdsWithin_le_nhds).and
    (eventually_volume_coinc_pos hF htrace hB hC hm)).exists
  filter_upwards [hD, hr] with d hd hpos using hpos.trans_le (measure_mono fun t ht =>
    ⟨ht.1.1, ht.1.2, hDV ⟨hd, hrV ht.2⟩⟩)

/-- The requested single-set conclusion on any prescribed positive-radius *open* ball. -/
theorem eventually_volume_self_coinc_pos_ball {B : Set ℝ}
    (hF : ContDiffAt ℝ 1 F (d₀, t₀)) (htrace : ∀ᶠ t in 𝓝 t₀, F (d₀, t) = t)
    (hB : DensityOneAt B t₀) (hm : NullMeasurableSet B volume) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ d in 𝓝 d₀, 0 < volume ({t ∈ B | F (d, t) ∈ B} ∩ ball t₀ R) := by
  obtain ⟨r, hsub, hr⟩ := (((eventually_closedBall_subset (ball_mem_nhds t₀ hR)).filter_mono
    nhdsWithin_le_nhds).and (eventually_volume_self_coinc_pos hF htrace hB hm)).exists
  exact hr.mono fun _d hpos => hpos.trans_le (measure_mono (inter_subset_inter_right _ hsub))

end HNChart15
