import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Submission.HN5.Palette

/-!
# Marginals of the flat Radon transform on the unit disk

All measures are unnormalized Lebesgue measures. At fixed angle `θ`, the signed offset `r`
and arclength `s` are rotated, reflected Cartesian coordinates. In particular the offset
marginal of `flat` is planar mass, without a factor of `π` or `2`.

`flat` uses the minus sign of `HNFixedRadon.flat` (with its parameters curried).
`point` and `radE` use the plus sign of `HNFlat.point` and `HNFlat.radE`. These formulas
are given here so neither project, nor a normal-operator/kernel theorem, is required.
-/

noncomputable section

namespace HN13Marginal

open Function MeasureTheory Set
open scoped ENNReal

/-- Direction of the unit normal, with `θ` in radians. -/
def cis (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

@[fun_prop] theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

@[simp] theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- Sampling point in the minus-sign convention. -/
def pointMinus (θ r s : ℝ) : ℂ := cis θ * ((r : ℂ) - Complex.I * (s : ℂ))

/-- Real line integral in the minus-sign convention. -/
def flat (f : ℂ → ℝ) (θ r : ℝ) : ℝ := ∫ s : ℝ, f (pointMinus θ r s)

/-- Sampling point in the plus-sign convention. -/
def point (θ r s : ℝ) : ℂ := cis θ * ((r : ℂ) + (s : ℂ) * Complex.I)

/-- Nonnegative line integral in the plus-sign convention. -/
def radE (F : ℂ → ℝ≥0∞) (θ r : ℝ) : ℝ≥0∞ := ∫⁻ s : ℝ, F (point θ r s)

theorem point_neg (θ r s : ℝ) : point θ r (-s) = pointMinus θ r s := by
  simp [point, pointMinus, sub_eq_add_neg, mul_comm Complex.I]

/-- Reversing arclength changes neither the line nor its integral. No regularity needed. -/
theorem flat_eq_integral_plus (f : ℂ → ℝ) (θ r : ℝ) :
    flat f θ r = ∫ s : ℝ, f (point θ r s) := by
  simpa only [flat, point_neg] using integral_neg_eq_self (fun s ↦ f (point θ r s)) volume

/-- For fixed `θ`, Lebesgue measure `dr ds` becomes Lebesgue area on `ℂ`. The three maps
are Cartesian identification, complex conjugation, and rotation by `θ`, in that order. -/
theorem measurePreserving_coordinates (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ pointMinus θ p.1 p.2) volume volume := by
  have h := ((rotation (Circle.exp θ)).measurePreserving.comp Complex.conjLIE.measurePreserving).comp
    Complex.volume_preserving_equiv_real_prod.symm
  refine h.congr (by unfold pointMinus; fun_prop) (.of_forall fun p ↦ ?_)
  change cis θ * Complex.conjLIE (Complex.measurableEquivRealProd.symm p) = _
  unfold pointMinus
  congr 1
  apply Complex.ext <;> simp

variable {f g : ℂ → ℝ}

/-- Joint Borel measurability, also usable with one or both parameters fixed. -/
@[fun_prop] theorem measurable_flat {X : Type*} [MeasurableSpace X] (hf : Measurable f)
    {θ r : X → ℝ} (hθ : Measurable θ) (hr : Measurable r) :
    Measurable (fun x ↦ flat f (θ x) (r x)) := by
  unfold flat
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  unfold uncurry pointMinus
  fun_prop

private theorem integrable_coordinates (hf : Integrable f) (θ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ f (pointMinus θ p.1 p.2)) (volume.prod volume) :=
  (measurePreserving_coordinates θ).integrable_comp_of_integrable hf

/-- Every direction has an integrable offset marginal if the plane input is integrable. -/
theorem integrable_flat (hf : Integrable f) (θ : ℝ) : Integrable (flat f θ) :=
  (integrable_coordinates hf θ).integral_prod_left

/-- Fubini and the volume-preserving change of coordinates. No sign or support
assumption is needed for the whole-line identity. -/
theorem integral_flat (hf : Integrable f) (θ : ℝ) :
    (∫ r, flat f θ r) = ∫ z, f z := by
  have h := measurePreserving_coordinates θ
  calc
    _ = ∫ p : ℝ × ℝ, f (pointMinus θ p.1 p.2) := (integral_prod _ (integrable_coordinates hf θ)).symm
    _ = _ := by
      rw [← h.map_eq, integral_map h.measurable.aemeasurable (h.map_eq.symm ▸ hf.aestronglyMeasurable)]

/-- A plane-a.e. replacement preserves the marginal at a.e. offset in *each* direction,
not necessarily on any specified line. -/
theorem flat_congr_ae (hfg : f =ᵐ[volume] g) (θ : ℝ) : flat f θ =ᵐ[volume] flat g θ :=
  (Measure.ae_ae_of_ae_prod ((measurePreserving_coordinates θ).quasiMeasurePreserving.ae_eq_comp hfg)).mono
    fun _ hr ↦ integral_congr_ae hr

/-- Both coordinates of a sampled point in the closed unit disk have magnitude at most one. -/
theorem coords_of_mem_disk {θ r s : ℝ} (h : pointMinus θ r s ∈ Metric.closedBall 0 1) :
    |r| ≤ 1 ∧ |s| ≤ 1 := by
  have hn := mem_closedBall_zero_iff.mp h
  rw [pointMinus, norm_mul, norm_cis, one_mul] at hn
  exact ⟨by simpa using (Complex.abs_re_le_norm _).trans hn,
    by simpa using (Complex.abs_im_le_norm _).trans hn⟩

theorem support_slice_subset (hs : support f ⊆ Metric.closedBall 0 1) (θ r : ℝ) :
    support (fun s ↦ f (pointMinus θ r s)) ⊆ Icc (-1) 1 :=
  fun _ h ↦ abs_le.mp (coords_of_mem_disk (hs h)).2

theorem flat_eq_integral_Icc (hs : support f ⊆ Metric.closedBall 0 1) (θ r : ℝ) :
    flat f θ r = ∫ s in Icc (-1 : ℝ) 1, f (pointMinus θ r s) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (support_subset_iff'.mp (support_slice_subset hs θ r))).symm

theorem flat_eq_zero (hs : support f ⊆ Metric.closedBall 0 1) (θ : ℝ) {r : ℝ} (hr : 1 < |r|) :
    flat f θ r = 0 := by
  have hz (s : ℝ) : f (pointMinus θ r s) = 0 := by
    by_contra h
    exact hr.not_ge (coords_of_mem_disk (hs h)).1
  simp [flat, hz]

theorem support_flat_subset (hs : support f ⊆ Metric.closedBall 0 1) (θ : ℝ) :
    support (flat f θ) ⊆ Icc (-1) 1 :=
  fun _ h ↦ abs_le.mp (le_of_not_gt fun hr ↦ h (flat_eq_zero hs θ hr))

/-- Any offset window containing `[-1,1]` already captures the whole mass. -/
theorem setIntegral_flat (hf : Integrable f) (hs : support f ⊆ Metric.closedBall 0 1)
    {S : Set ℝ} (hS : Icc (-1 : ℝ) 1 ⊆ S) (θ : ℝ) :
    (∫ r in S, flat f θ r) = ∫ z, f z :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (support_subset_iff'.mp ((support_flat_subset hs θ).trans hS))).trans (integral_flat hf θ)

private theorem unit_subset_two : Icc (-1 : ℝ) 1 ⊆ Icc (-2) 2 :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Pointwise Borel disk input. The support is ordinary function support (nonzero locus). -/
structure DiskProfile (f : ℂ → ℝ) : Prop where
  measurable : Measurable f
  support_subset : support f ⊆ Metric.closedBall 0 1
  range : ∀ z, f z ∈ Icc 0 1

private theorem integrable_of_unit_range {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} {S : Set X} (hm : Measurable u) (hs : support u ⊆ S) (hS : μ S ≠ ∞)
    (hb : ∀ x, u x ∈ Icc 0 1) : Integrable u μ :=
  (integrableOn_iff_integrable_of_support_subset hs).mp <|
    Measure.integrableOn_of_bounded hS hm.aestronglyMeasurable
      (.of_forall fun x ↦ (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2)

theorem DiskProfile.integrable (hf : DiskProfile f) : Integrable f :=
  integrable_of_unit_range hf.measurable hf.support_subset measure_closedBall_lt_top.ne hf.range

/-- The disk hypotheses guarantee integrability even on an individually specified line. -/
theorem DiskProfile.integrable_slice (hf : DiskProfile f) (θ r : ℝ) :
    Integrable (fun s ↦ f (pointMinus θ r s)) :=
  integrable_of_unit_range (hf.measurable.comp (by unfold pointMinus; fun_prop))
    (support_slice_subset hf.support_subset θ r) isCompact_Icc.measure_lt_top.ne (fun _ ↦ hf.range _)

/-- Exact marginal mass in the requested closed offset window, for **every** real angle. -/
theorem DiskProfile.integral_Icc_flat (hf : DiskProfile f) (θ : ℝ) :
    (∫ r in Icc (-2 : ℝ) 2, flat f θ r) = ∫ z, f z :=
  setIntegral_flat hf.integrable hf.support_subset unit_subset_two θ

theorem flat_nonneg (hn : ∀ z, 0 ≤ f z) (θ r : ℝ) : 0 ≤ flat f θ r :=
  integral_nonneg fun _ ↦ hn _

/-- The upper bound is the length of the arclength window `[-1,1]`. -/
theorem DiskProfile.flat_mem_Icc (hf : DiskProfile f) (θ r : ℝ) : flat f θ r ∈ Icc 0 2 := by
  refine ⟨flat_nonneg (fun z ↦ (hf.range z).1) θ r, ?_⟩
  calc
    _ = ∫ s in Icc (-1 : ℝ) 1, f (pointMinus θ r s) := flat_eq_integral_Icc hf.support_subset θ r
    _ ≤ ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) := integral_mono (hf.integrable_slice θ r).restrict
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) (fun s ↦ (hf.range _).2)
    _ = 2 := by norm_num [Real.volume_real_Icc]

/-- A product test is genuinely integrable over the entire offset line, at each angle. -/
theorem DiskProfile.integrable_flat_mul (hf : DiskProfile f) (hg : DiskProfile g) (θ : ℝ) :
    Integrable (fun r ↦ flat f θ r * flat g θ r) :=
  (integrable_flat hf.integrable θ).mul_bdd
    ((measurable_flat hg.measurable measurable_const measurable_id).aestronglyMeasurable)
    (.of_forall fun r ↦ (Real.norm_of_nonneg (hg.flat_mem_Icc θ r).1).trans_le (hg.flat_mem_Icc θ r).2)

/-- The same cutoff works for the product. Only one factor needs the support hypothesis. -/
theorem integral_flat_mul_eq_Icc (hs : support f ⊆ Metric.closedBall 0 1) (g : ℂ → ℝ) (θ : ℝ) :
    (∫ r, flat f θ r * flat g θ r) = ∫ r in Icc (-2 : ℝ) 2, flat f θ r * flat g θ r := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  rw [support_subset_iff'.mp ((support_flat_subset hs θ).trans unit_subset_two) r hr, zero_mul]

/-- Conversion to the plus-sign lower integral needs integrability on the chosen line:
nonnegativity alone would not rule out an infinite lower integral. -/
theorem ofReal_flat_eq_radE_of_integrable_slice {θ r : ℝ}
    (hi : Integrable (fun s ↦ f (pointMinus θ r s))) (hn : ∀ z, 0 ≤ f z) :
    ENNReal.ofReal (flat f θ r) = radE (ENNReal.ofReal ∘ f) θ r := by
  calc
    _ = ∫⁻ s : ℝ, ENNReal.ofReal (f (pointMinus θ r s)) :=
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ hn _)
    _ = _ := by
      simpa only [radE, comp_apply, point_neg] using
        lintegral_neg_eq_self (μ := volume) (fun s ↦ ENNReal.ofReal (f (point θ r s)))

theorem DiskProfile.ofReal_flat_eq_radE (hf : DiskProfile f) (θ r : ℝ) :
    ENNReal.ofReal (flat f θ r) = radE (ENNReal.ofReal ∘ f) θ r :=
  ofReal_flat_eq_radE_of_integrable_slice (hf.integrable_slice θ r) (fun z ↦ (hf.range z).1)

/-- Function form of the bridge: on the left the argument is a single pair `(θ,r)`. -/
theorem DiskProfile.ofReal_comp_uncurry_flat (hf : DiskProfile f) :
    ENNReal.ofReal ∘ uncurry (flat f) = uncurry (radE (ENNReal.ofReal ∘ f)) :=
  funext fun p ↦ hf.ofReal_flat_eq_radE p.1 p.2

/-- Fixed-angle product test in p9's nonnegative convention, without computing a kernel. -/
theorem DiskProfile.ofReal_integral_flat_mul (hf : DiskProfile f) (hg : DiskProfile g) (θ : ℝ) :
    ENNReal.ofReal (∫ r in Icc (-2 : ℝ) 2, flat f θ r * flat g θ r) =
      ∫⁻ r, radE (ENNReal.ofReal ∘ f) θ r * radE (ENNReal.ofReal ∘ g) θ r := by
  rw [← integral_flat_mul_eq_Icc hf.support_subset g θ,
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_flat_mul hg θ)
      (.of_forall fun r ↦ mul_nonneg (hf.flat_mem_Icc θ r).1 (hg.flat_mem_Icc θ r).1)]
  apply lintegral_congr
  intro r
  rw [ENNReal.ofReal_mul (hf.flat_mem_Icc θ r).1, hf.ofReal_flat_eq_radE, hg.ofReal_flat_eq_radE]

/-- Obtain a Borel version with the range and support constraints holding *everywhere*.
Keep a measurable representative on the disk where it lies in `[0,1]`, and use zero elsewhere. -/
theorem exists_diskProfile_ae_eq (hm : AEMeasurable f volume)
    (hs : ∀ᵐ z, z ∉ Metric.closedBall (0 : ℂ) 1 → f z = 0) (hb : ∀ᵐ z, f z ∈ Icc 0 1) :
    ∃ g, DiskProfile g ∧ f =ᵐ[volume] g := by
  let S : Set ℂ := Metric.closedBall 0 1 ∩ hm.mk f ⁻¹' Icc 0 1
  have hS : MeasurableSet S :=
    Metric.isClosed_closedBall.measurableSet.inter (hm.measurable_mk measurableSet_Icc)
  refine ⟨S.indicator (hm.mk f), ⟨hm.measurable_mk.indicator hS,
    support_indicator_subset.trans inter_subset_left, ?_⟩, ?_⟩
  · intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]; exact hz.2
    · simp [hz]
  · filter_upwards [hm.ae_eq_mk, hs, hb] with z he hz hr
    by_cases hd : z ∈ Metric.closedBall (0 : ℂ) 1
    · have hr' : hm.mk f z ∈ Icc 0 1 := he ▸ hr
      have h : z ∈ S := ⟨hd, hr'⟩
      simpa only [indicator_of_mem h] using he
    · have h : z ∉ S := fun h ↦ hd h.1
      simpa only [indicator_of_notMem h] using hz hd

/-- For the original a.e.-specified input, the *integrated* marginal still holds at every
angle. This does not assert pointwise bounds on every trace of that representative. -/
theorem integral_Icc_flat_of_ae (hm : AEMeasurable f volume)
    (hs : ∀ᵐ z, z ∉ Metric.closedBall (0 : ℂ) 1 → f z = 0) (hb : ∀ᵐ z, f z ∈ Icc 0 1) (θ : ℝ) :
    (∫ r in Icc (-2 : ℝ) 2, flat f θ r) = ∫ z, f z := by
  obtain ⟨g, hg, he⟩ := exists_diskProfile_ae_eq hm hs hb
  exact (integral_congr_ae (ae_restrict_of_ae (flat_congr_ae he θ))).trans
    ((hg.integral_Icc_flat θ).trans (integral_congr_ae he.symm))

end HN13Marginal
