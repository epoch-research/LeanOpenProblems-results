import Submission.Scratch.FrozenSite20
/-!
# Apertures of the all-pair count, before and after the limit
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.FrozenPair
open SitePalm PairCross
section Weight
variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
def weighted (g : E →ᵇ ℝ≥0) (σ : FiniteMeasure E) : FiniteMeasure E :=
  ⟨(σ : Measure E).withDensity (fun z ↦ g z), isFiniteMeasure_withDensity (g.lintegral_lt_top_of_nnreal _).ne⟩
theorem tendsto_weighted {ι : Type*} {F : Filter ι} {σs : ι → FiniteMeasure E} {σ : FiniteMeasure E}
    (hσ : Tendsto σs F (𝓝 σ)) (g : E →ᵇ ℝ≥0) :
    Tendsto (weighted g ∘ σs) F (𝓝 (weighted g σ)) := by
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro f
  have eqn (v : FiniteMeasure E) : (∫⁻ z, f z ∂(weighted g v)) = ∫⁻ z, (g * f) z ∂v := by
    rw [weighted, FiniteMeasure.toMeasure_mk, lintegral_withDensity_eq_lintegral_mul _
      g.continuous.measurable.coe_nnreal_ennreal f.continuous.measurable.coe_nnreal_ennreal]
    simp only [Pi.mul_apply, BoundedContinuousFunction.mul_apply, ENNReal.coe_mul]
  simpa only [Function.comp_apply, eqn] using
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 hσ (g*f))
theorem tendsto_restrict {ι : Type*} {F : Filter ι} [PseudoMetrizableSpace E] {σs : ι → FiniteMeasure E}
    {σ : FiniteMeasure E} (hσ : Tendsto σs F (𝓝 σ)) {S : Set E} (hS : MeasurableSet S)
    (hbd : (σ : Measure E) (frontier S) = 0) : Tendsto (fun i ↦ (σs i).restrict S) F (𝓝 (σ.restrict S)) := by
  let := pseudoMetrizableSpacePseudoMetric E
  apply FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2
  intro g
  have hg : (weighted g σ) (frontier S) = 0 := (FiniteMeasure.null_iff_toMeasure_null ..).2
    (withDensity_absolutelyContinuous _ _ hbd)
  have lim := ENNReal.tendsto_coe.2 (finite_tendsto_apply_of_null_frontier (tendsto_weighted hσ g) hg)
  have eqn (v : FiniteMeasure E) : ((weighted g v S : ℝ≥0) : ℝ≥0∞) = ∫⁻ z in S, g z ∂v :=
    ((weighted g v).ennreal_coeFn_eq_coeFn_toMeasure S).trans (withDensity_apply _ hS)
  simpa only [Function.comp_apply, eqn, FiniteMeasure.restrict_measure_eq] using lim
end Weight
section Aperture
variable {H T : Type*} [MeasurableSpace H] [MeasurableSpace T]
abbrev aperture (D : Set Plane) : Set (H × (Plane × T)) := univ ×ˢ (D ×ˢ univ)
theorem measurableSet_aperture {D : Set Plane} (hD : MeasurableSet D) :
    MeasurableSet (aperture (H := H) (T := T) D) := MeasurableSet.univ.prod (hD.prod .univ)
def boxLaw (D : Set Plane) (σ : FiniteMeasure (H × (Plane × T))) : FiniteMeasure (H × (Plane × T)) :=
  ((volume D).toNNReal)⁻¹ • σ.restrict (aperture D)
@[simp] theorem boxLaw_toMeasure {D : Set Plane} (hD : volume D ≠ 0) (hD' : volume D ≠ ∞)
    (σ : FiniteMeasure (H × (Plane × T))) : (boxLaw D σ : Measure _) =
      (volume D)⁻¹ • (σ : Measure (H × (Plane × T))).restrict (aperture D) := by
  ext s hs
  simp only [boxLaw, FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    FiniteMeasure.restrict_measure_eq, ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hD,hD'⟩),
    ENNReal.coe_toNNReal hD']
variable [TopologicalSpace H] [OpensMeasurableSpace H] [PseudoMetrizableSpace H] [SecondCountableTopology H]
  [TopologicalSpace T] [OpensMeasurableSpace T] [PseudoMetrizableSpace T] [SecondCountableTopology T]
omit [SecondCountableTopology H] in
theorem tendsto_boxLaw {ι : Type*} {F : Filter ι} {σs : ι → FiniteMeasure (H × (Plane × T))}
    {σ : FiniteMeasure (H × (Plane × T))} (hσ : Tendsto σs F (𝓝 σ)) {D : Set Plane} (hD : MeasurableSet D)
    (hbd : (σ : Measure (H × (Plane × T))) (aperture (frontier D)) = 0) :
    Tendsto (fun i ↦ boxLaw D (σs i)) F (𝓝 (boxLaw D σ)) := by
  apply tendsto_const_nhds.smul (tendsto_restrict hσ (measurableSet_aperture hD) ?_)
  simpa only [aperture, frontier_univ_prod_eq, frontier_prod_univ_eq] using hbd
omit [PseudoMetrizableSpace H] [SecondCountableTopology H] [PseudoMetrizableSpace T] in
theorem tendsto_inside_box {ι : Type*} {F : Filter ι} {σs : ι → FiniteMeasure (H × (Plane × T))}
    {σ : FiniteMeasure (H × (Plane × T))} (hσ : Tendsto σs F (𝓝 σ)) {D : Set Plane}
    (g : (H × (Plane × T)) →ᵇ ℝ) (hg : ∀ z, z.2.1 ∉ D → g z = 0) :
    Tendsto (fun i ↦ ∫ z, g z ∂(boxLaw D (σs i))) F
      (𝓝 ((volume D).toReal⁻¹ * ∫ z, g z ∂σ)) := by
  have he (v : FiniteMeasure (H × (Plane × T))) : (∫ z, g z ∂(boxLaw D v)) =
      (volume D).toReal⁻¹ * ∫ z, g z ∂v := by
    rw [boxLaw, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, FiniteMeasure.restrict_measure_eq,
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := aperture (H := H) (T := T) D) (f := (g : _ → ℝ))
        (fun z hz ↦ hg z fun hx ↦ hz ⟨mem_univ _,hx,mem_univ _⟩)]
    rfl
  simpa only [he] using (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hσ g).const_mul _
end Aperture
section Uniform
variable {H T Ω : Type*} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [CompactSpace H]
  [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [PseudoMetrizableSpace T] [SecondCountableTopology T]
  [MeasurableSpace Ω] {I : Ω → Type*}
theorem lintegral_box_visible (P : FiniteMeasure Ω) {v : Ω → H} (hv : Measurable v)
    (p : C(H, FiniteMeasure (Plane × T))) (c : ∀ ω, Crossings (I ω) T) {R : ℝ} (hR : R ≠ 0)
    (hex : ∀ᵐ ω ∂(P : Measure Ω), p (v ω) = (c ω).exactLaw R (areaWeight R))
    {D : Set Plane} (hD : MeasurableSet D) (hpos : volume D ≠ 0) (hfin : volume D ≠ ∞)
    {g : H × (Plane × T) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂(boxLaw D (seen R⁻¹ (joint (P.map v) p))) =
      ∫⁻ ω, ∫⁻ X : Plane, ∑ i ∈ (c ω).visible unitWindow (R • X), g (v ω, X, (c ω).tag i) ∂(cond volume D) ∂P := by
  rw [boxLaw_toMeasure hpos hfin, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_indicator (measurableSet_aperture hD),
    lintegral_seen_visible P hv p c hR hex (hg.indicator (measurableSet_aperture hD)),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hpos)]
  apply lintegral_congr; intro ω
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← lintegral_indicator hD]
  congr 1; apply lintegral_congr; intro X
  by_cases hx : X ∈ D <;> simp [aperture, hx]
end Uniform
section Relative
variable {H E : Type*} [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H] [CompactSpace H]
  [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E]
theorem restrict_joint (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E)) {s : Set E} (hs : MeasurableSet s) :
    (joint τ p : Measure (H × E)).restrict (univ ×ˢ s) = (τ : Measure H).compProd ((familyKernel p).restrict hs) := by
  ext t ht
  rw [Measure.restrict_apply ht, joint_toMeasure, Measure.compProd_apply (ht.inter (MeasurableSet.univ.prod hs)),
    Measure.compProd_apply ht]
  apply lintegral_congr; intro h
  rw [Kernel.restrict_apply, Measure.restrict_apply (measurable_prodMk_left ht)]
  congr 1; ext e; simp
theorem ae_fiber_of_restrict_joint [MeasurableSpace.CountableOrCountablyGenerated H E]
    (τ : FiniteMeasure H) (p : C(H, FiniteMeasure E)) {s : Set E} (hs : MeasurableSet s)
    (L : Kernel H E) [IsFiniteKernel L]
    (hL : (τ : Measure H).compProd L = (joint τ p : Measure (H × E)).restrict (univ ×ˢ s)) :
    ∀ᵐ h ∂(τ : Measure H), L h = (p h : Measure E).restrict s :=
  (Kernel.ae_eq_of_compProd_eq (hL.trans (restrict_joint τ p hs))).mono fun h hh ↦
    hh.trans (Kernel.restrict_apply _ hs h)
end Relative
section Marks
variable {A B P Q : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Q]
theorem eq_markedStrip_of_fst [StandardBorelSpace P] [Nonempty P] (M : FiniteMeasure ((A × ℝ) × P))
    {μ : Measure A} {U : Set ℝ} (hM : (M : Measure ((A × ℝ) × P)).fst = μ.prod (volume.restrict U)) :
    (M : Measure ((A × ℝ) × P)) = markedStrip μ (M : Measure ((A × ℝ) × P)).condKernel U := by
  rw [markedStrip, ← hM, Measure.disintegrate]
theorem strip_cross_null (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q) [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k) (sep : ∀ a b, m a ≠ k b)
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    {N : Set Plane} (hN : MeasurableSet N) (hn : volume N = 0) :
    (((markedStrip μ κ U).prod (markedStrip ν η V)).map (readout m k)) (N ×ˢ univ) = 0 := by
  rw [markedStrip_eq _ _ hU, markedStrip_eq _ _ hV]
  apply le_antisymm _ bot_le
  refine (Measure.map_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    (measurable_readout _ _ hm hk) _).trans ?_
  rw [map_readout μ ν m k hm hk sep κ η, Measure.compProd_apply_prod hN .univ, Measure.restrict_eq_zero.mpr hn]
  simp
theorem canonical_cross_marks [Nonempty P] [Nonempty Q] [StandardBorelSpace P] [StandardBorelSpace Q]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν] (m : A → ℝ) (k : B → ℝ) (hm : Measurable m) (hk : Measurable k)
    [IsFiniteMeasure (jacLaw μ ν m k)] (κ : Kernel (A × ℝ) P) (η : Kernel (B × ℝ) Q)
    [IsMarkovKernel κ] [IsMarkovKernel η] (x : Plane) :
    ∀ᵐ w ∂jacLaw μ ν m k, (crossKernel μ ν m k hm hk κ η x).condKernel w =
      (κ (w.1,offset (m w.1) x)).prod (η (w.2,offset (k w.2) x)) := by
  let K := (κ.comap (fun a ↦ (a,offset (m a) x)) (by unfold offset; fun_prop)).parallelComp
    (η.comap (fun b ↦ (b,offset (k b) x)) (by unfold offset; fun_prop))
  let J := jacLaw μ ν m k
  have he : crossKernel μ ν m k hm hk κ η x = J.compProd K := crossKernel_apply ..
  have hfst := (congrArg Measure.fst he).trans (Measure.fst_compProd J K)
  have h := eq_condKernel_of_measure_eq_compProd (ρ := crossKernel μ ν m k hm hk κ η x) K (by rw [hfst]; exact he)
  rw [hfst] at h
  exact h.mono fun w hw ↦ hw.symm.trans (Kernel.parallelComp_apply ..)
end Marks
section CrossingLimit
variable {H A B P Q : Type*} [MeasurableSpace H] [TopologicalSpace H] [BorelSpace H] [CompactSpace H]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Q]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace P] [MeasurableSpace Q]
  [PseudoMetrizableSpace A] [PseudoMetrizableSpace B] [PseudoMetrizableSpace P] [PseudoMetrizableSpace Q]
  [SecondCountableTopology A] [SecondCountableTopology B] [SecondCountableTopology P] [SecondCountableTopology Q]
  [BorelSpace A] [BorelSpace B] [BorelSpace P] [BorelSpace Q] [Nonempty A] [Nonempty B] [Nonempty P] [Nonempty Q]
  [StandardBorelSpace P] [StandardBorelSpace Q]
theorem ae_clipped_crossKernel (τ : FiniteMeasure H)
    (M : C(H, FiniteMeasure ((A × ℝ) × P))) (N : C(H, FiniteMeasure ((B × ℝ) × Q)))
    (m : C(A,ℝ)) (k : C(B,ℝ)) (sep : ∀ a b, m a ≠ k b)
    (μ : H → Measure A) (ν : H → Measure B) [∀ h, SFinite (μ h)] [∀ h, SFinite (ν h)]
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hM : ∀ᵐ h ∂(τ : Measure H), (M h : Measure ((A × ℝ) × P)).fst = (μ h).prod (volume.restrict U))
    (hN : ∀ᵐ h ∂(τ : Measure H), (N h : Measure ((B × ℝ) × Q)).fst = (ν h).prod (volume.restrict V))
    {D : Set Plane} (hD : MeasurableSet D)
    (hDU : ∀ x ∈ D, ∀ a, offset (m a) x ∈ U) (hDV : ∀ x ∈ D, ∀ b, offset (k b) x ∈ V)
    (L : Kernel H (Plane × ((A × B) × (P × Q)))) [IsFiniteKernel L]
    (hL : (τ : Measure H).compProd L = (joint τ (crossings M N m k sep)).toMeasure.restrict (aperture D)) :
    ∀ᵐ h ∂(τ : Measure H), L h = (volume.restrict D).compProd (crossKernel (μ h) (ν h) m k
      m.continuous.measurable k.continuous.measurable (M h).toMeasure.condKernel (N h).toMeasure.condKernel) := by
  filter_upwards [ae_fiber_of_restrict_joint τ _ (hD.prod MeasurableSet.univ) L hL,hM,hN] with h hh hm hn
  rw [hh, crossings, pairs_toMeasure]
  conv_lhs => rw [eq_markedStrip_of_fst _ hm, eq_markedStrip_of_fst _ hn]
  exact map_readout_strip _ _ _ _ m.continuous.measurable k.continuous.measurable sep _ _ hU hV hD hDU hDV
theorem crossings_null_aperture (τ : FiniteMeasure H)
    (M : C(H, FiniteMeasure ((A × ℝ) × P))) (N : C(H, FiniteMeasure ((B × ℝ) × Q)))
    (m : C(A,ℝ)) (k : C(B,ℝ)) (sep : ∀ a b, m a ≠ k b)
    (μ : H → Measure A) (ν : H → Measure B) [∀ h, SFinite (μ h)] [∀ h, SFinite (ν h)]
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hM : ∀ᵐ h ∂(τ : Measure H), (M h).toMeasure.fst = (μ h).prod (volume.restrict U))
    (hN : ∀ᵐ h ∂(τ : Measure H), (N h).toMeasure.fst = (ν h).prod (volume.restrict V))
    {C : Set Plane} (hC : MeasurableSet C) (hc : volume C = 0) :
    (joint τ (crossings M N m k sep)).toMeasure (aperture C) = 0 := by
  rw [joint_toMeasure, Measure.compProd_apply_prod .univ (hC.prod .univ), Measure.restrict_univ]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hM,hN] with h hm hn
  rw [familyKernel_apply, crossings, pairs_toMeasure, eq_markedStrip_of_fst _ hm, eq_markedStrip_of_fst _ hn]
  exact strip_cross_null _ _ _ _ _ _ m.continuous.measurable k.continuous.measurable sep hU hV hC hc
theorem ae_site_crossKernel (τ : FiniteMeasure H)
    (M : C(H, FiniteMeasure ((A × ℝ) × P))) (N : C(H, FiniteMeasure ((B × ℝ) × Q)))
    (m : C(A,ℝ)) (k : C(B,ℝ)) (sep : ∀ a b, m a ≠ k b)
    (μ : H → Measure A) (ν : H → Measure B) [∀ h, SFinite (μ h)] [∀ h, SFinite (ν h)]
    [∀ h, IsFiniteMeasure (jacLaw (μ h) (ν h) m k)]
    {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hM : ∀ᵐ h ∂(τ : Measure H), (M h).toMeasure.fst = (μ h).prod (volume.restrict U))
    (hN : ∀ᵐ h ∂(τ : Measure H), (N h).toMeasure.fst = (ν h).prod (volume.restrict V))
    {D : Set Plane} (hD : MeasurableSet D) [IsFiniteMeasure (volume.restrict D)]
    (hDU : ∀ x ∈ D, ∀ a, offset (m a) x ∈ U) (hDV : ∀ x ∈ D, ∀ b, offset (k b) x ∈ V)
    (L : Kernel H (Plane × ((A × B) × (P × Q)))) [IsFiniteKernel L]
    (hL : (τ : Measure H).compProd L = (joint τ (crossings M N m k sep)).toMeasure.restrict (aperture D))
    (K : H → Kernel Plane ((A × B) × (P × Q))) [∀ h, IsFiniteKernel (K h)]
    (hsites : ∀ᵐ h ∂(τ : Measure H), (volume.restrict D).compProd (K h) = L h) :
    ∀ᵐ h ∂(τ : Measure H), ∀ᵐ x ∂volume.restrict D, K h x = crossKernel (μ h) (ν h) m k
      m.continuous.measurable k.continuous.measurable (M h).toMeasure.condKernel (N h).toMeasure.condKernel x := by
  filter_upwards [ae_clipped_crossKernel τ M N m k sep μ ν hU hV hM hN hD hDU hDV L hL,hsites] with h hh he
  exact Kernel.ae_eq_of_compProd_eq (he.trans hh)
end CrossingLimit
section Geometry
def diamond (b : ℝ) : Set Plane := {x | |x.2| + b * |x.1| < 1}
theorem diamond_open (b : ℝ) : IsOpen (diamond b) := isOpen_lt (by fun_prop) continuous_const
theorem diamond_offset {b m : ℝ} (hm : |m| ≤ b) {x : Plane} (hx : x ∈ closure (diamond b)) :
    offset m x ∈ Icc (-1) 1 := by
  have h : closure (diamond b) ⊆ {z : Plane | |z.2| + b * |z.1| ≤ 1} :=
    closure_minimal (fun z hz ↦ show |z.2| + b * |z.1| ≤ 1 from le_of_lt hz) (isClosed_le (by fun_prop) continuous_const)
  apply abs_le.mp
  calc |offset m x| ≤ |x.2| + |m * x.1| := abs_sub _ _
       _ ≤ |x.2| + b * |x.1| := by rw [abs_mul]; gcongr
       _ ≤ 1 := h hx
theorem diamond_pos (b : ℝ) : volume (diamond b) ≠ 0 :=
  (diamond_open b).measure_ne_zero _ ⟨0,by simp [diamond]⟩
theorem diamond_finite {b : ℝ} (hb : 0 < b) : volume (diamond b) ≠ ∞ := by
  have hs : diamond b ⊆ Icc (-b⁻¹) b⁻¹ ×ˢ Icc (-1) 1 := by
    intro x hx
    have h : |x.2| + b * |x.1| < 1 := hx
    have h' : |x.1| ≤ b⁻¹ := by rw [← one_div, le_div_iff₀ hb]; nlinarith [abs_nonneg x.2]
    exact ⟨abs_le.mp h', abs_le.mp (by linarith [mul_nonneg hb.le (abs_nonneg x.1)])⟩
  exact ((measure_mono hs).trans_lt ((isCompact_Icc.prod isCompact_Icc).measure_lt_top)).ne
theorem diamond_null_frontier (b : ℝ) : volume (frontier (diamond b)) = 0 := by
  change (volume.prod (volume : Measure ℝ)) _ = 0
  apply Measure.measure_prod_null_of_ae_null isClosed_frontier.measurableSet
  apply ae_of_all; intro t
  let a := 1 - b * |t|
  apply measure_mono_null (t := ({a,-a} : Set ℝ)) _ ((Set.finite_singleton _).insert _ |>.measure_zero volume)
  intro y hy
  have hh := (frontier_lt_subset_eq (f := fun x : Plane ↦ |x.2| + b * |x.1|) (g := fun _ ↦ 1)
    (by fun_prop) continuous_const) hy
  change |y| + b * |t| = 1 at hh
  have ha : |y| = a := by dsimp [a]; linarith
  rcases le_or_gt 0 y with hy | hy
  · exact Or.inl ((abs_of_nonneg hy).symm.trans ha)
  · exact Or.inr (show y = -a by rw [abs_of_neg hy] at ha; linarith)
end Geometry
end Erdos101.FrozenPair
