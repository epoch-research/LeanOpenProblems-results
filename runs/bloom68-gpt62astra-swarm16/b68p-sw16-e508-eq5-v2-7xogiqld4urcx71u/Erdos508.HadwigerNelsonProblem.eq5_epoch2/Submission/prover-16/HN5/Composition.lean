import Mathlib
import Submission.R5Lift

/-! Stability of bounded Borel observations of a smooth finite-dimensional sampling map
under perturbation of a parameter. Only the differential in the sampling coordinates
must be invertible, and only almost everywhere at the limiting parameter. -/
noncomputable section
open MeasureTheory Filter Set Metric Topology
open scoped ENNReal NNReal
namespace HN5.Composition

/-- Compact gluing of local vanishing integrals. -/
theorem tendsto_integral_of_locally {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [T2Space X] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {l : Filter ι} {F : ι → X → ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hbound : ∀ n x, F n x ∈ Icc 0 1)
    (hl : ∀ᵐ x ∂μ, ∃ U ∈ 𝓝 x, Tendsto (fun n ↦ ∫ z in U, F n z ∂μ) l (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z, F n z ∂μ) l (𝓝 0) := by
  classical
  let Good := {x | ∃ U ∈ 𝓝 x, Tendsto (fun n ↦ ∫ z in U, F n z ∂μ) l (𝓝 0)}
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (show μ Goodᶜ = 0 from ae_iff.mp hl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hKsub, hK, hKε⟩ := hNm.compl.exists_isCompact_sdiff_lt (μ := μ)
    (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr (half_pos hε))
  have hC : μ Kᶜ < ENNReal.ofReal (ε/2) := calc
    μ Kᶜ ≤ μ ((Nᶜ \ K) ∪ N) := measure_mono (by intro x hx; by_cases h : x ∈ N <;> simp_all)
    _ ≤ μ (Nᶜ \ K) + μ N := measure_union_le _ _
    _ < _ := by simpa [hN0] using hKε
  have hxgood (x : K) : x.val ∈ Good := by by_contra h; exact hKsub x.2 (hN h)
  choose U hU lim using hxgood
  obtain ⟨J, hJ⟩ := hK.elim_nhds_subcover' (fun x hx ↦ U ⟨x,hx⟩) (fun x hx ↦ hU ⟨x,hx⟩)
  let V := ⋃ x ∈ J, U x
  have unionle (n) : (∫ z in V, F n z ∂μ) ≤ ∑ x ∈ J, ∫ z in U x, F n z ∂μ := by
    dsimp [V]; clear hJ V; induction J using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp only [Finset.set_biUnion_insert, Finset.sum_insert hx]
      calc
        _ ≤ ∫ z, F n z ∂(μ.restrict (U x) + μ.restrict (⋃ j ∈ s, U j)) :=
          integral_mono_measure (μ.restrict_union_le _ _) (ae_of_all _ fun z ↦ (hbound n z).1)
            ((hi n).restrict.add_measure (hi n).restrict)
        _ ≤ _ := by rw [integral_add_measure (hi n).restrict (hi n).restrict]; gcongr
  have small : ∀ᶠ n in l, (∑ x ∈ J, ∫ z in U x, F n z ∂μ) < ε/2 := by
    have L : Tendsto _ l (𝓝 (∑ _x ∈ J, (0:ℝ))) := tendsto_finsetSum J (fun x _ ↦ lim x)
    simpa using L.eventually_lt_const (by simpa using half_pos hε)
  filter_upwards [small] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z ↦ (hbound n z).1)]
  have ub := setIntegral_mono_set ((hi n).restrict (s := V))
    (ae_of_all _ fun z ↦ (hbound n z).1) (ae_of_all μ fun z ↦ @hJ z)
  change (∫ z in K, F n z ∂μ) ≤ ∫ z in V, F n z ∂μ at ub
  have cb : (∫ z in Kᶜ, F n z ∂μ) ≤ (μ Kᶜ).toReal := by
    calc _ ≤ ∫ _z in Kᶜ, (1:ℝ) ∂μ := integral_mono (hi n).restrict (integrable_const _) (fun z ↦ (hbound n z).2)
         _ = _ := by simp [Measure.real]
  rw [setIntegral_compl hK.isClosed.measurableSet (hi n)] at cb
  have hC' := ENNReal.toReal_lt_toReal (measure_ne_top μ Kᶜ) ENNReal.ofReal_ne_top |>.mpr hC
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hC'
  linarith [unionle n]

/-- Pullback convergence from convergence of samplers and a uniform dominating finite law. -/
theorem tendsto_of_map_bound {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [PseudoMetricSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] [ν.WeaklyRegular]
    {b : Filter I} [b.IsCountablyGenerated] {q : I → X → Y} {q₀ : X → Y}
    (hqm : ∀ i, Measurable (q i)) (h0m : Measurable q₀)
    (hq : ∀ᵐ x ∂μ, Tendsto (fun i ↦ q i x) b (𝓝 (q₀ x)))
    (C : ℝ≥0) (hbd : ∀ᶠ i in b, μ.map (q i) ≤ (C:ℝ≥0∞) • ν) (hbd0 : μ.map q₀ ≤ (C:ℝ≥0∞) • ν)
    {w : Y → ℝ} (hw : Measurable w) (hwr : ∀ y, w y ∈ Icc 0 1) :
    Tendsto (fun i ↦ ∫ x, |w (q i x) - w (q₀ x)| ∂μ) b (𝓝 0) := by
  have iw {τ : Measure Y} [IsFiniteMeasure τ] : Integrable w τ := Integrable.of_bound hw.aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (hwr y).1] using (hwr y).2)
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ := ε / (4*(C+1:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hg, ig⟩ := (iw (τ := ν)).exists_boundedContinuous_integral_sub_le hδ
  have iwp {φ : X → Y} (hm : Measurable φ) : Integrable (fun x ↦ w (φ x)) μ :=
    Integrable.of_bound (hw.comp hm).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hwr _).1] using (hwr (φ x)).2)
  have igp {φ : X → Y} (hm : Measurable φ) : Integrable (fun x ↦ g (φ x)) μ :=
    Integrable.of_bound (g.continuous.measurable.comp hm).aestronglyMeasurable ‖g‖ (ae_of_all _ fun _ ↦ g.norm_coe_le_norm _)
  have err {φ : X → Y} (hm : Measurable φ) (hb : μ.map φ ≤ (C:ℝ≥0∞) • ν) :
      (∫ x, |w (φ x) - g (φ x)| ∂μ) ≤ C * δ := by
    have ic : Integrable (fun y ↦ |w y - g y|) ν := ((iw (τ := ν)).sub ig).abs
    calc _ = ∫ y, |w y - g y| ∂μ.map φ := (integral_map hm.aemeasurable ((hw.sub g.continuous.measurable).abs.aestronglyMeasurable)).symm
         _ ≤ ∫ y, |w y - g y| ∂(C:ℝ≥0∞) • ν := integral_mono_measure hb (ae_of_all _ fun y ↦ abs_nonneg _) (ic.smul_measure ENNReal.coe_ne_top)
         _ ≤ C * δ := by rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]; gcongr; simpa only [Real.norm_eq_abs] using hg
  have lim : Tendsto (fun i ↦ ∫ x, |g (q i x) - g (q₀ x)| ∂μ) b (𝓝 0) := by
    have hd : ∀ i, ∀ x, ‖|g (q i x) - g (q₀ x)|‖ ≤ 2 * ‖g‖ := by
      intro i x
      simp only [Real.norm_eq_abs, abs_abs]
      have hu := g.norm_coe_le_norm (q i x)
      have hv := g.norm_coe_le_norm (q₀ x)
      simp only [Real.norm_eq_abs] at hu hv
      linarith [abs_sub (g (q i x)) (g (q₀ x))]
    have hp' : ∀ᵐ x ∂μ, Tendsto (fun i ↦ |g (q i x) - g (q₀ x)|) b (𝓝 0) := by
      filter_upwards [hq] with x hx
      simpa only [Real.dist_eq, Function.comp_apply] using tendsto_iff_dist_tendsto_zero.mp (g.continuous.continuousAt.tendsto.comp hx)
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence (fun _ : X ↦ 2 * ‖g‖)
      (F := fun i x ↦ |g (q i x) - g (q₀ x)|) (f := fun _ ↦ (0:ℝ))
      (Eventually.of_forall fun i ↦ ((igp (hqm i)).sub (igp h0m)).abs.1)
      (Eventually.of_forall fun i ↦ ae_of_all _ (hd i)) (integrable_const _) hp'
  filter_upwards [lim.eventually_lt_const (half_pos hε), hbd] with i hsm hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ abs_nonneg _)]
  have est : (∫ x, |w (q i x) - w (q₀ x)| ∂μ) ≤ (∫ x, |w (q i x) - g (q i x)| ∂μ) + (∫ x, |g (q i x) - g (q₀ x)| ∂μ) + (∫ x, |w (q₀ x) - g (q₀ x)| ∂μ) := by
    let f1 := fun x ↦ |w (q i x) - g (q i x)|
    let f2 := fun x ↦ |g (q i x) - g (q₀ x)|
    let f3 := fun x ↦ |w (q₀ x) - g (q₀ x)|
    have h1 : Integrable f1 μ := ((iwp (hqm i)).sub (igp (hqm i))).abs
    have h2 : Integrable f2 μ := ((igp (hqm i)).sub (igp h0m)).abs
    have h3 : Integrable f3 μ := ((iwp h0m).sub (igp h0m)).abs
    calc _ ≤ ∫ x, (f1 x + f2 x) + f3 x ∂μ := by
           apply integral_mono ((iwp (hqm i)).sub (iwp h0m)).abs ((h1.add h2).add h3)
           intro x; dsimp [f1,f2,f3]
           linarith [abs_sub_le (w (q i x)) (g (q i x)) (w (q₀ x)), abs_sub_le (g (q i x)) (g (q₀ x)) (w (q₀ x)), abs_sub_comm (w (q₀ x)) (g (q₀ x))]
         _ = _ := by
           have hh : Integrable (fun x ↦ f1 x + f2 x) μ := h1.add h2
           rw [integral_add hh h3, integral_add h1 h2]
  have hh : δ * (4 * (C+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [err (hqm i) hi, err h0m hbd0]

section Regular
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ν : Measure E) [ν.IsAddHaarMeasure]

/-- Local domination, uniform over all nearby parameter slices. -/
theorem exists_chart_map_le {f : P × E → E} (hf : ∀ p, Measurable (fun z ↦ f (p,z)))
    {p : P} {x : E} {D : P × E →L[ℝ] E} (hd : HasStrictFDerivAt f D (p,x))
    (hdet : (D.comp (ContinuousLinearMap.inr ℝ P E)).det ≠ 0) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ ∃ C : ℝ≥0, ∀ᶠ q in 𝓝 p,
      (ν.restrict V).map (fun z ↦ f (q,z)) ≤ (C:ℝ≥0∞) • ν := by
  let A := D.comp (ContinuousLinearMap.inr ℝ P E)
  obtain ⟨m, hm, hm'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet))
  obtain ⟨δ, hδ, hδpos⟩ := ((mul_le_addHaar_image_of_lt_det ν A hm').and self_mem_nhdsWithin).exists
  obtain ⟨S, hS, happrox⟩ := hd.approximates_deriv_on_nhds (Or.inr hδpos)
  rw [nhds_prod_eq, mem_prod_iff] at hS
  obtain ⟨U, hU, V, hV, hUV⟩ := hS
  refine ⟨interior V, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV), isOpen_interior, m⁻¹, ?_⟩
  filter_upwards [hU] with q hq
  apply Measure.le_iff.mpr
  intro T hT
  rw [Measure.map_apply (hf q) hT, Measure.restrict_apply' isOpen_interior.measurableSet, Measure.smul_apply]
  let W := (fun z ↦ f (q,z)) ⁻¹' T ∩ interior V
  have hW : ApproximatesLinearOn (fun z ↦ f (q,z)) A W δ := by
    intro u hu v hv
    have h := happrox (q,u) (hUV ⟨hq, interior_subset hu.2⟩) (q,v) (hUV ⟨hq, interior_subset hv.2⟩)
    simpa [A, Prod.mk_sub_mk, Prod.norm_def, max_eq_right (norm_nonneg (u-v))] using h
  have hme : (m:ℝ≥0∞) * ν W ≤ ν T := (hδ W _ hW).trans (measure_mono (image_subset_iff.mpr fun z hz ↦ hz.1))
  change ν W ≤ ((m⁻¹:ℝ≥0):ℝ≥0∞) * ν T
  rw [ENNReal.coe_inv (by exact_mod_cast hm.ne')]
  calc ν W = (m:ℝ≥0∞)⁻¹ * ((m:ℝ≥0∞) * ν W) := by rw [← mul_assoc, ENNReal.inv_mul_cancel hm.ne' ENNReal.coe_ne_top, one_mul]
       _ ≤ _ := by gcongr
/-- Smooth perturbations preserve bounded Borel observations in local `L¹`. Finite
sampling measure `μ` is allowed to be any submeasure of Haar, e.g. a rectangle window. -/
theorem tendsto_comp_slices {μ : Measure E} [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (hμ : μ ≤ ν) {f : P × E → E} (hf : ∀ p, Measurable (fun z ↦ f (p,z))) {p : P}
    (hreg : ∀ᵐ x ∂μ, ∃ D : P × E →L[ℝ] E, HasStrictFDerivAt f D (p,x) ∧
      (D.comp (ContinuousLinearMap.inr ℝ P E)).det ≠ 0)
    {w : E → ℝ} (hw : Measurable w) (hr : ∀ x, w x ∈ Icc 0 1) :
    Tendsto (fun q ↦ ∫ x, |w (f (q,x)) - w (f (p,x))| ∂μ) (𝓝 p) (𝓝 0) := by
  classical
  have bound (q : P) (x : E) : |w (f (q,x)) - w (f (p,x))| ∈ Icc (0:ℝ) 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hr (f (q,x))).1, (hr (f (p,x))).2],
      by linarith [(hr (f (p,x))).1, (hr (f (q,x))).2]⟩⟩
  apply tendsto_integral_of_locally (fun q ↦ Integrable.of_bound
    (((hw.comp (hf q)).sub (hw.comp (hf p))).abs.aestronglyMeasurable) 1 (ae_of_all _ fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_abs, Pi.sub_apply, Function.comp_apply] using (bound q x).2)) bound
  filter_upwards [hreg] with x hx
  rcases hx with ⟨D, hd, hD⟩
  obtain ⟨V, hV, hVo, C, hC⟩ := exists_chart_map_le ν hf hd hD
  let B := Metric.ball (f (p,x)) 1
  have hB : f ⁻¹' B ∈ 𝓝 (p,x) := hd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  rw [nhds_prod_eq, mem_prod_iff] at hB
  obtain ⟨U', hU', V', hV', hUV'⟩ := hB
  let T := V ∩ interior V'
  have hT : IsOpen T := hVo.inter isOpen_interior
  refine ⟨T, inter_mem hV (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV')), ?_⟩
  have hbd : ∀ᶠ q in 𝓝 p, (μ.restrict T).map (fun z ↦ f (q,z)) ≤ (C:ℝ≥0∞) • ν.restrict B := by
    filter_upwards [hC, hU'] with q hq hu
    have he := (Measure.map_mono (Measure.restrict_mono (show T ⊆ V from inter_subset_left) hμ) (hf q)).trans hq
    have he' := Measure.restrict_mono (Subset.rfl (s := B)) he
    rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem (s := B) ?_] at he'
    · exact he'
    · rw [ae_map_iff (hf q).aemeasurable (show MeasurableSet {x | x ∈ B} from Metric.isOpen_ball.measurableSet)]
      filter_upwards [ae_restrict_mem hT.measurableSet] with z hz using hUV' ⟨hu, interior_subset hz.2⟩
  let : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  apply tendsto_of_map_bound (μ := μ.restrict T) hf (hf p) ?_ C hbd hbd.self_of_nhds hw hr
  filter_upwards [ae_restrict_of_ae hreg] with z hz
  rcases hz with ⟨D', hD', _⟩
  exact hD'.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)

end Regular
end HN5.Composition
