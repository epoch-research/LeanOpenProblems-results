import FormalConjecturesUtil
/-!
# Relative Haar sampling in measurable charts
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
namespace RelativeHaar3
variable {X V Y : Type*}
def fiber (D : Set (X × V)) (x : X) : Set V := Prod.mk x ⁻¹' D
section Measurable
variable [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace Y]
theorem measurableSet_fiber {D : Set (X × V)} (hD : MeasurableSet D) (x : X) :
    MeasurableSet (fiber D x) := measurable_prodMk_left hD
theorem measurable_fiberMass (ν : Measure V) [SFinite ν] {D : Set (X × V)}
    (hD : MeasurableSet D) : Measurable (fun x => ν (fiber D x)) :=
  measurable_measure_prodMk_left hD
def positiveFinite (ν : Measure V) (D : Set (X × V)) : Set X :=
  {x | 0 < ν (fiber D x) ∧ ν (fiber D x) < ∞}
theorem measurableSet_positiveFinite (ν : Measure V) [SFinite ν] {D : Set (X × V)}
    (hD : MeasurableSet D) : MeasurableSet (positiveFinite ν D) :=
  (measurable_fiberMass ν hD) measurableSet_Ioo
theorem map_cond_fiber_apply (ν : Measure V) {D : Set (X × V)} {f : X × V → Y}
    (hD : MeasurableSet D) (hf : Measurable f) (x : X) {s : Set Y} (hs : MeasurableSet s) :
    (ν[|fiber D x]).map (fun v => f (x, v)) s =
      (ν (fiber D x))⁻¹ * ν (fiber (D ∩ f ⁻¹' s) x) := by
  have hfx : Measurable (fun v => f (x, v)) := hf.comp measurable_prodMk_left
  rw [Measure.map_apply hfx hs, cond_apply (measurableSet_fiber hD x)]
  rfl
theorem measurable_map_cond_fiber (ν : Measure V) [SFinite ν] {D : Set (X × V)}
    {f : X × V → Y} (hD : MeasurableSet D) (hf : Measurable f) :
    Measurable (fun x => (ν[|fiber D x]).map (fun v => f (x, v))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [map_cond_fiber_apply ν hD hf _ hs]
  exact (measurable_fiberMass ν hD).inv.mul (measurable_fiberMass ν (hD.inter (hf hs)))
end Measurable
structure Family (X Y : Type*) {V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace V] (ν : Measure V) where
  domain : Set (X × V)
  domain_meas : MeasurableSet domain
  eval : X × V → Y
  eval_meas : Measurable eval
  good : Set X
  good_meas : MeasurableSet good
  mass_pos : ∀ x ∈ good, 0 < ν (fiber domain x)
  mass_lt_top : ∀ x ∈ good, ν (fiber domain x) < ∞
  fallback : Y
namespace Family
variable [MeasurableSpace X] [MeasurableSpace V] [MeasurableSpace Y] {ν : Measure V} [SFinite ν]
def ofDomain (ν : Measure V) [SFinite ν] (D : Set (X × V)) (hD : MeasurableSet D)
    (f : X × V → Y) (hf : Measurable f) (y₀ : Y) : Family X Y ν where
  domain := D
  domain_meas := hD
  eval := f
  eval_meas := hf
  good := positiveFinite ν D
  good_meas := measurableSet_positiveFinite ν hD
  mass_pos := fun _ h => h.1
  mass_lt_top := fun _ h => h.2
  fallback := y₀
variable (F : Family X Y ν)
def kernel : Kernel X Y := by
  classical
  exact ⟨fun x => if x ∈ F.good then (ν[|fiber F.domain x]).map (fun v => F.eval (x, v))
      else Measure.dirac F.fallback,
    Measurable.ite F.good_meas (measurable_map_cond_fiber ν F.domain_meas F.eval_meas)
      measurable_const⟩
theorem kernel_of_mem {x : X} (hx : x ∈ F.good) :
    F.kernel x = (ν[|fiber F.domain x]).map (fun v => F.eval (x, v)) := by simp [kernel, hx]
theorem kernel_of_notMem {x : X} (hx : x ∉ F.good) : F.kernel x = Measure.dirac F.fallback := by
  simp [kernel, hx]
instance instIsMarkovKernel : IsMarkovKernel F.kernel where
  isProbabilityMeasure x := by
    by_cases hx : x ∈ F.good
    · rw [F.kernel_of_mem hx]
      have := cond_isProbabilityMeasure_of_finite (F.mass_pos x hx).ne' (F.mass_lt_top x hx).ne
      exact Measure.isProbabilityMeasure_map (F.eval_meas.comp measurable_prodMk_left).aemeasurable
    · rw [F.kernel_of_notMem hx]; infer_instance
theorem ae_kernel_iff {x : X} (hx : x ∈ F.good) {P : Y → Prop} (hP : MeasurableSet {y | P y}) :
    (∀ᵐ y ∂F.kernel x, P y) ↔ ∀ᵐ v ∂ν.restrict (fiber F.domain x), P (F.eval (x, v)) := by
  have hfx : Measurable (fun v => F.eval (x, v)) := F.eval_meas.comp measurable_prodMk_left
  rw [F.kernel_of_mem hx, ae_map_iff hfx.aemeasurable hP,
    ProbabilityTheory.cond, Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr (F.mass_lt_top x hx).ne)]
theorem ae_kernel_of_forall {x : X} (hx : x ∈ F.good) {P : Y → Prop}
    (hP : MeasurableSet {y | P y}) (h : ∀ v, (x, v) ∈ F.domain → P (F.eval (x, v))) :
    ∀ᵐ y ∂F.kernel x, P y :=
  (F.ae_kernel_iff hx hP).2 (ae_restrict_of_forall_mem (measurableSet_fiber F.domain_meas x) h)
theorem ae_compProd_of_forall {μ : Measure X} {P : X × Y → Prop} (hP : MeasurableSet {p | P p})
    (hgood : ∀ᵐ x ∂μ, x ∈ F.good) (h : ∀ᵐ x ∂μ, ∀ v, (x, v) ∈ F.domain → P (x, F.eval (x, v))) :
    ∀ᵐ p ∂(μ ⊗ₘ F.kernel), P p := by
  apply Measure.ae_compProd_of_ae_ae hP
  filter_upwards [hgood, h] with x hx hxP
  exact F.ae_kernel_of_forall hx (measurable_prodMk_left hP) hxP
theorem measurePreserving_fst (μ : Measure X) [SFinite μ] :
    MeasurePreserving Prod.fst (μ ⊗ₘ F.kernel) μ :=
  ⟨measurable_fst, Measure.fst_compProd μ F.kernel⟩
end Family
section JointLaw
variable [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) [SFinite μ] (κ : Kernel X Y)
end JointLaw
theorem measurePreserving_compProd {X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] {μ : Measure X} {μ' : Measure X'} [SFinite μ]
    [SFinite μ'] {κ : Kernel X Y} {η : Kernel X' Y'} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    {b : X → X'} {e : X × Y → Y'} (hb : MeasurePreserving b μ μ') (he : Measurable e)
    (hmap : ∀ᵐ x ∂μ, (κ x).map (fun y => e (x, y)) = η (b x)) :
    MeasurePreserving (fun p : X × Y => (b p.1, e p)) (μ ⊗ₘ κ) (μ' ⊗ₘ η) := by
  have hbe : Measurable (fun p : X × Y => (b p.1, e p)) :=
    (hb.measurable.comp measurable_fst).prodMk he
  refine ⟨hbe, ?_⟩
  ext s hs
  rw [Measure.map_apply hbe hs, Measure.compProd_apply (hbe hs), Measure.compProd_apply hs,
    ← hb.lintegral_comp (Kernel.measurable_kernel_prodMk_left (κ := η) hs)]
  apply lintegral_congr_ae
  filter_upwards [hmap] with x hx
  have hex : Measurable (fun y => e (x, y)) := he.comp measurable_prodMk_left
  change κ x ((fun y => e (x, y)) ⁻¹' (Prod.mk (b x) ⁻¹' s)) = η (b x) (Prod.mk (b x) ⁻¹' s)
  rw [← Measure.map_apply hex (measurable_prodMk_left hs), hx]
theorem map_cond_preimage_of_map_eq_smul {W : Type*} [MeasurableSpace V] [MeasurableSpace W]
    {ν : Measure V} {τ : Measure W} {g : V → W} (hg : Measurable g)
    {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hct : c ≠ ∞) (hm : ν.map g = c • τ)
    {s : Set W} (hs : MeasurableSet s) : (ν[|g ⁻¹' s]).map g = τ[|s] := by
  have hmass : ν (g ⁻¹' s) = c * τ s := by rw [← Measure.map_apply hg hs, hm]; rfl
  simp only [ProbabilityTheory.cond, Measure.map_smul]
  rw [hmass, ← Measure.restrict_map hg hs, hm, Measure.restrict_smul, smul_smul,
    ENNReal.mul_inv (Or.inl hc₀) (Or.inl hct), mul_comm c⁻¹, ENNReal.inv_mul_cancel_right hc₀ hct]
section Haar
variable {W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W] (ν : Measure V) (τ : Measure W) [ν.IsAddHaarMeasure] [τ.IsAddHaarMeasure]
theorem exists_map_addHaar_eq_smul (T : V ≃L[ℝ] W) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ ν.map T = c • τ :=
  ⟨Measure.addHaarScalarFactor (ν.map T) τ,
    ENNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _),
    ENNReal.coe_lt_top, Measure.isAddLeftInvariant_eq_smul _ _⟩
theorem map_cond_linearEquiv (T : V ≃L[ℝ] W) {s : Set V} {t : Set W} (ht : MeasurableSet t)
    (hst : ∀ v, v ∈ s ↔ T v ∈ t) : (ν[|s]).map T = τ[|t] := by
  obtain ⟨c, hc₀, hct, hm⟩ := exists_map_addHaar_eq_smul ν τ T
  rw [show s = T ⁻¹' t from Set.ext hst]
  exact map_cond_preimage_of_map_eq_smul T.continuous.measurable hc₀.ne' hct.ne hm ht
end Haar
namespace Family
variable [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] {ν : Measure V} (F : Family X Y ν)
def ChartAt (b : X → X) (e : X × Y → Y) (x : X) : Prop :=
  ∃ T : V ≃L[ℝ] V, (∀ v, (x, v) ∈ F.domain ↔ (b x, T v) ∈ F.domain) ∧
    ∀ v, (x, v) ∈ F.domain → F.eval (b x, T v) = e (x, F.eval (x, v))
variable [BorelSpace V] [FiniteDimensional ℝ V] [ν.IsAddHaarMeasure] {b : X → X} {e : X × Y → Y}
theorem map_kernel_of_chart (he : Measurable e) {x : X} (hx : x ∈ F.good) (hbx : b x ∈ F.good)
    (hT : F.ChartAt b e x) : (F.kernel x).map (fun y => e (x, y)) = F.kernel (b x) := by
  obtain ⟨T, hD, hf⟩ := hT
  have hcoef : (ν[|fiber F.domain x]).map T = ν[|fiber F.domain (b x)] :=
    map_cond_linearEquiv ν ν T (measurableSet_fiber F.domain_meas _) hD
  have hex : Measurable (fun y => e (x, y)) := he.comp measurable_prodMk_left
  have hfx (z : X) : Measurable (fun v => F.eval (z, v)) := F.eval_meas.comp measurable_prodMk_left
  rw [F.kernel_of_mem hx, F.kernel_of_mem hbx, Measure.map_map hex (hfx x), ← hcoef,
    Measure.map_map (hfx (b x)) T.continuous.measurable]
  exact Measure.map_congr (ae_cond_of_forall_mem (measurableSet_fiber F.domain_meas x)
    (fun v hv => (hf v hv).symm))
variable {μ : Measure X} [SFinite μ]
theorem measurePreserving (hb : MeasurePreserving b μ μ) (he : Measurable e)
    (hgood : ∀ᵐ x ∂μ, x ∈ F.good) (hT : ∀ᵐ x ∂μ, F.ChartAt b e x) :
    MeasurePreserving (fun p : X × Y => (b p.1, e p)) (μ ⊗ₘ F.kernel) (μ ⊗ₘ F.kernel) := by
  apply measurePreserving_compProd hb he
  filter_upwards [hgood, hb.quasiMeasurePreserving.ae hgood, hT] with x hx hbx hxT
  exact F.map_kernel_of_chart he hx hbx hxT
end Family
end RelativeHaar3
