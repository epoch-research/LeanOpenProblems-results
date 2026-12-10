import Mathlib
import Submission.HNMask9Geometry

/-!
# Transfer of angular constraints from essential supports to Borel masks

Angles are lifted to `ℝ` with unrestricted Lebesgue measure. The base parameter
has a finite measure; the phase differences, but not the joint phase vector,
must have absolutely continuous laws. In the interval version this follows
from nonvanishing of the ordinary derivatives of the differences.
For periodic masks one may instead use any full angular period `Ico c (c + T)`.
-/

noncomputable section

namespace HNAngularTransfer

open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff

section RealPhase

/-- A noncritical real phase on an interval pushes restricted Lebesgue measure
forward absolutely continuously. No uniform lower bound on the derivative, or
regularity at the endpoints, is required. -/
theorem map_restrict_Ioo_ac_of_deriv_ne_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g) (hd : ∀ x ∈ Ioo a b, deriv g x ≠ 0) :
    (volume.restrict (Ioo a b)).map g ≪ volume := by
  have hdiff (x) (hx : x ∈ Ioo a b) := differentiableAt_of_deriv_ne_zero (hd x hx)
  have hsep {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) : g x ≠ g y := by
    intro heq
    have hsub : Icc x y ⊆ Ioo a b := fun u hu ↦ ⟨hx.1.trans_le hu.1, hu.2.trans_lt hy.2⟩
    obtain ⟨u, hu, hzero⟩ := exists_deriv_eq_zero hxy
      (fun u hu ↦ (hdiff u (hsub hu)).continuousAt.continuousWithinAt) heq
    exact hd u (hsub (Ioo_subset_Icc_self hu)) hzero
  have hinj : InjOn g (Ioo a b) := by
    intro x hx y hy h
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · exact ((hsep hx hy hxy) h).elim
    · exact hxy
    · exact ((hsep hy hx hyx) h.symm).elim
  refine Measure.AbsolutelyContinuous.mk fun N hN hnull ↦ ?_
  rw [Measure.map_apply hg hN, Measure.restrict_apply (hg hN)]
  let S := (g ⁻¹' N) ∩ Ioo a b
  have hS : MeasurableSet S := (hg hN).inter measurableSet_Ioo
  have him : volume (g '' S) = 0 := measure_mono_null (image_subset_iff.mpr fun _ hx ↦ hx.1) hnull
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul (f' := deriv g) hS
    (fun x hx ↦ (hdiff x hx.2).hasDerivAt.hasDerivWithinAt) (hinj.mono inter_subset_right)
    (fun _ ↦ 1)
  have h0 : ∫⁻ x in S, ENNReal.ofReal |deriv g x| = 0 := by simpa [him] using hJ.symm
  have hae := (setLIntegral_eq_zero_iff hS ((measurable_deriv g).abs.ennreal_ofReal)).mp h0
  change volume S = 0
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with x hx hxs
  exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hd x hxs.2))).ne' (hx hxs)

end RealPhase

section Smoothing

/-- Real-line translation smoothing: pair a bounded function with translates
of the `L¹` Radon–Nikodym density. This is the real analogue of the
`HNTranslationIntegral` argument, with no dependency on that module. -/
theorem continuous_integral_add_of_memLp {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hac : ν ≪ volume) {f : ℝ → ℝ} (hf : MemLp f ∞ volume) :
    Continuous (fun x : ℝ ↦ ∫ y, f (x + y) ∂ν) := by
  let ρ : ℝ → ℝ := fun y ↦ (ν.rnDeriv volume y).toReal
  have hρ : MemLp ρ 1 volume := memLp_one_iff_integrable.mpr Measure.integrable_toReal_rnDeriv
  let T (x : ℝ) : Lp ℝ 1 (volume : Measure ℝ) := DomAddAct.mk (-x) +ᵥ hρ.toLp ρ
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have hT : Continuous T := (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have hrep (x : ℝ) : ⇑(T x) =ᵐ[volume] fun z ↦ ρ (-x + z) := by
    dsimp only [T]
    rw [DomAddAct.mk_vadd_toLp]
    exact MemLp.coeFn_toLp _
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℝ) ∞ 1 (hf.toLp f)
  refine (P.continuous.comp hT).congr fun x ↦ ?_
  change P (T x) = _
  dsimp only [P]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  calc
    ∫ z, hf.toLp f z * T x z = ∫ z, ρ (-x + z) * f z := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hrep x] with z hz hz'
      rw [hz, hz', mul_comm]
    _ = ∫ y, ρ y * f (x + y) := by
      simpa only [neg_add_cancel_left] using
        (integral_add_left_eq_self (μ := volume) (fun z ↦ ρ (-x + z) * f z) x).symm
    _ = ∫ y, f (x + y) ∂ν := integral_toReal_rnDeriv_mul hac

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- The time section of a single translated mask at angle `z`. -/
def fiber (g : α → ℝ) (A : Set ℝ) (z : ℝ) : Set α := (fun t ↦ z + g t) ⁻¹' A

theorem measurableSet_fiber {g : α → ℝ} (hg : Measurable g) {A : Set ℝ}
    (hA : MeasurableSet A) (z : ℝ) : MeasurableSet (fiber g A z) :=
  (measurable_const.add hg) hA

/-- A one-mask marginal is continuous, even for unbounded masks and phases. -/
theorem continuous_measureReal_fiber {g : α → ℝ} (hg : Measurable g)
    (hac : μ.map g ≪ volume) {A : Set ℝ} (hA : MeasurableSet A) :
    Continuous (fun z ↦ μ.real (fiber g A z)) := by
  classical
  let f : ℝ → ℝ := A.indicator 1
  have hm : Measurable f := measurable_const.indicator hA
  have hb : MemLp f ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable 1 <|
    ae_of_all _ fun y ↦ by by_cases hy : y ∈ A <;> simp [f, hy]
  refine (continuous_integral_add_of_memLp hac hb).congr fun z ↦ ?_
  rw [integral_map (f := fun y ↦ f (z + y)) hg.aemeasurable
    (hm.comp (measurable_const_add z)).aestronglyMeasurable]
  calc
    ∫ t, f (z + g t) ∂μ = ∫ t, (fiber g A z).indicator 1 t ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun t ↦ (indicator_comp_right (g := (1 : ℝ → ℝ))
        (s := A) (x := t) (fun t ↦ z + g t)).symm
    _ = _ := integral_indicator_one (measurableSet_fiber hg hA z)

/-- The symmetric-difference mass is the `L¹(μ)` distance of the indicators.
Split according to the fixed mask `S`; the two restricted displacement laws
are still finite and absolutely continuous. -/
theorem continuous_measureReal_fiber_symmDiff {g : α → ℝ} (hg : Measurable g)
    (hac : μ.map g ≪ volume) {A : Set ℝ} (hA : MeasurableSet A) {S : Set α}
    (hS : MeasurableSet S) : Continuous (fun z ↦ μ.real ((fiber g A z) ∆ S)) := by
  have H (D : Set α) {B : Set ℝ} (hB : MeasurableSet B) :
      Continuous (fun z ↦ (μ.restrict D).real (fiber g B z)) :=
    continuous_measureReal_fiber hg
      ((Measure.map_mono Measure.restrict_le_self hg).absolutelyContinuous.trans hac) hB
  refine ((H Sᶜ hA).add (H S hA.compl)).congr fun z ↦ ?_
  simp only [Pi.add_apply]
  rw [measureReal_symmDiff_eq (measurableSet_fiber hg hA z) hS,
    measureReal_restrict_apply (measurableSet_fiber hg hA z),
    measureReal_restrict_apply (measurableSet_fiber hg hA.compl z)]
  simp only [fiber, preimage_compl, sdiff_eq, inter_comm S]

end Smoothing

section Marginal

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Real mass of the time section where all translated masks hold. For finite
`μ`, this is exactly the integral of the product of their indicators. -/
def marginal (μ : Measure α) (g : ι → α → ℝ) (A : ι → Set ℝ) (z : ℝ) : ℝ :=
  μ.real (⋂ i, fiber (g i) (A i) z)

/-- Indicator-product integral formula for the marginal. -/
theorem marginal_eq_integral_prod [Fintype ι] {g : ι → α → ℝ} (hg : ∀ i, Measurable (g i))
    {A : ι → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (z : ℝ) :
    marginal μ g A z = ∫ t, ∏ i, (A i).indicator (1 : ℝ → ℝ) (z + g i t) ∂μ := by
  classical
  rw [marginal, ← integral_indicator_one (.iInter fun i ↦ measurableSet_fiber (hg i) (hA i) z)]
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by simp [indicator, fiber, Fintype.prod_boole]

/-- A finite family of phase offsets with individually absolutely continuous
laws has a continuous joint angular marginal. No independence is required. -/
theorem continuous_marginal [Finite ι] [IsFiniteMeasure μ] {g : ι → α → ℝ}
    (hg : ∀ i, Measurable (g i)) (hac : ∀ i, μ.map (g i) ≪ volume)
    {A : ι → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) : Continuous (marginal μ g A) := by
  classical
  let _ := Fintype.ofFinite ι
  let F (z : ℝ) (i : ι) := fiber (g i) (A i) z
  let M (z : ℝ) := ⋂ i, F z i
  have hm (z : ℝ) : MeasurableSet (M z) := .iInter fun i ↦ measurableSet_fiber (hg i) (hA i) z
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  change Tendsto (fun z ↦ μ.real (M z)) (𝓝 x) (𝓝 (μ.real (M x)))
  rw [tendsto_iff_dist_tendsto_zero]
  have hc (i : ι) : Continuous (fun z ↦ μ.real (F z i ∆ F x i)) :=
    continuous_measureReal_fiber_symmDiff (hg i) (hac i) (hA i) (measurableSet_fiber (hg i) (hA i) x)
  have hz : Tendsto (fun z ↦ ∑ i, μ.real (F z i ∆ F x i)) (𝓝 x) (𝓝 0) := by
    simpa using (continuous_finsetSum Finset.univ fun i _ ↦ hc i).tendsto x
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun z ↦ ?_) hz
  rw [Real.dist_eq]
  calc
    |μ.real (M z) - μ.real (M x)| ≤ μ.real ((M z) ∆ (M x)) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hm z).nullMeasurableSet (hm x).nullMeasurableSet
    _ ≤ μ.real (⋃ i, F z i ∆ F x i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      have H : (⋃ i, (F z i)ᶜ) ∆ (⋃ i, (F x i)ᶜ) ⊆ ⋃ i, (F z i)ᶜ ∆ (F x i)ᶜ :=
        iSup_symmDiff_iSup_le
      simpa only [← compl_iInter, compl_symmDiff_compl, M] using H
    _ ≤ ∑ i, μ.real (F z i ∆ F x i) := measureReal_iUnion_fintype_le _

end Marginal

/-- `K` need only be *contained* in the essential support of `A`.
In particular, `K` is not required to contain `A`. -/
def SupportedBy (K A : Set ℝ) : Prop := ∀ z ∈ K, ∀ V ∈ 𝓝 z, 0 < volume (V ∩ A)

theorem supportedBy_iff_subset_support {K A : Set ℝ} (hA : MeasurableSet A) :
    SupportedBy K A ↔ K ⊆ (volume.restrict A).support := by
  simp only [SupportedBy, Set.subset_def, Measure.mem_support_iff_forall, Measure.restrict_apply' hA]

theorem supportedBy_iff_open {K A : Set ℝ} : SupportedBy K A ↔
    ∀ z ∈ K, ∀ V : Set ℝ, IsOpen V → z ∈ V → 0 < volume (V ∩ A) := by
  refine ⟨fun h z hz V ho hv ↦ h z hz V (ho.mem_nhds hv), fun h z hz V hv ↦ ?_⟩
  obtain ⟨U, hUV, ho, hu⟩ := mem_nhds_iff.mp hv
  exact (h z hz U ho hu).trans_le (measure_mono (inter_subset_inter hUV Subset.rfl))

/-- Transfer a positive integral of a continuous nonnegative marginal using
only positivity in neighborhoods, even when Lebesgue mass is infinite. -/
theorem setLIntegral_pos_of_supportedBy {K A : Set ℝ} (hs : SupportedBy K A)
    {m : ℝ → ℝ≥0∞} (hm : Continuous m) (hp : 0 < ∫⁻ z in K, m z) :
    0 < ∫⁻ z in A, m z := by
  rw [setLIntegral_pos_iff hm.measurable] at hp ⊢
  obtain ⟨z, hz, hzK⟩ := nonempty_of_measure_ne_zero hp.ne'
  exact hs z hzK _ (hm.isOpen_support.mem_nhds hz)

section Transfer

variable {α ι : Type*} [MeasurableSpace α]

/-- The event for a family of angular masks, with coordinates `(θ,t)`. -/
def maskEvent (φ : ι → α → ℝ) (A : ι → Set ℝ) : Set (ℝ × α) :=
  {q | ∀ i, q.1 + φ i q.2 ∈ A i}

theorem measurableSet_maskEvent [Countable ι] {φ : ι → α → ℝ} {A : ι → Set ℝ}
    (hφ : ∀ i, Measurable (φ i)) (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (maskEvent φ A) := by
  simp only [maskEvent, ofPred_forall]
  exact .iInter fun i ↦ (measurable_fst.add ((hφ i).comp measurable_snd)) (hA i)

/-- The phase-dependent shear `(θ,t) ↦ (θ + ψ(t),t)` preserves the product
measure on the full angle line, without any boundedness assumption on `ψ`. -/
theorem measurePreserving_phaseShear (μ : Measure α) [SFinite μ] {ψ : α → ℝ}
    (hψ : Measurable ψ) : MeasurePreserving (fun q : ℝ × α ↦ (q.1 + ψ q.2, q.2))
      (volume.prod μ) (volume.prod μ) := by
  have h := (MeasurePreserving.id μ).skew_product (g := fun t θ ↦ θ + ψ t)
    (measurable_snd.add (hψ.comp measurable_fst))
    (ae_of_all _ fun t ↦ (measurePreserving_add_right volume (ψ t)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

variable [Finite ι] {μ : Measure α} [IsFiniteMeasure μ]

/-- Fubini in coordinates `z = θ + φ k t`. The chosen mask occurs only in the
outer integration domain; the marginal involves all *other* phase differences. -/
theorem measure_maskEvent_eq_setLIntegral {φ : ι → α → ℝ} (hφ : ∀ i, Measurable (φ i))
    {C : ι → Set ℝ} (hC : ∀ i, MeasurableSet (C i)) (k : ι) :
    (volume.prod μ) (maskEvent φ C) = ∫⁻ z in C k, ENNReal.ofReal
      (marginal μ (fun (j : {j : ι // j ≠ k}) t ↦ φ j t - φ k t) (fun j ↦ C j) z) := by
  classical
  let g (j : {j : ι // j ≠ k}) (t : α) := φ j t - φ k t
  let B (j : {j : ι // j ≠ k}) := C j
  let W : Set (ℝ × α) := Prod.fst ⁻¹' C k ∩ maskEvent g B
  have hW : MeasurableSet W := (measurable_fst (hC k)).inter <|
    measurableSet_maskEvent (fun j ↦ (hφ j).sub (hφ k)) (fun j ↦ hC j)
  have heq : maskEvent φ C = (fun q : ℝ × α ↦ (q.1 + φ k q.2, q.2)) ⁻¹' W := by
    ext q
    change (∀ i, q.1 + φ i q.2 ∈ C i) ↔ q.1 + φ k q.2 ∈ C k ∧
      ∀ j : {j : ι // j ≠ k}, q.1 + φ k q.2 + (φ j q.2 - φ k q.2) ∈ C j
    have hoff (u : ℝ) : q.1 + φ k q.2 + (u - φ k q.2) = q.1 + u := by abel
    simp only [hoff]
    constructor
    · intro H
      exact ⟨H k, fun j ↦ H j⟩
    · rintro ⟨hk, H⟩ i
      by_cases hi : i = k
      · simpa [hi] using hk
      · exact H ⟨i, hi⟩
  rw [heq, (measurePreserving_phaseShear μ (hφ k)).measure_preimage hW.nullMeasurableSet,
    Measure.prod_apply hW, ← lintegral_indicator (hC k)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ C k
  · rw [indicator_of_mem hz, marginal, ofReal_measureReal]
    congr 1
    ext t
    simp [W, maskEvent, fiber, hz, g, B]
  · have hempty : Prod.mk z ⁻¹' W = ∅ := eq_empty_iff_forall_notMem.mpr fun _ ht ↦ hz ht.1
    simp [hempty, hz]

/-- Replace one supported mask by its Borel mask, leaving every other mask
unchanged. Only the differences with this pivot need have AC laws. -/
theorem transfer_one {φ : ι → α → ℝ} (hφ : ∀ i, Measurable (φ i)) (k : ι)
    (hac : ∀ j, j ≠ k → μ.map (fun t ↦ φ j t - φ k t) ≪ volume)
    {C D : ι → Set ℝ} (hC : ∀ i, MeasurableSet (C i)) (hD : ∀ i, MeasurableSet (D i))
    (hrest : ∀ j, j ≠ k → C j = D j) (hs : SupportedBy (C k) (D k))
    (hp : 0 < (volume.prod μ) (maskEvent φ C)) : 0 < (volume.prod μ) (maskEvent φ D) := by
  rw [measure_maskEvent_eq_setLIntegral hφ hC k] at hp
  rw [measure_maskEvent_eq_setLIntegral hφ hD k]
  have H : (fun j : {j : ι // j ≠ k} ↦ D j) = (fun j : {j : ι // j ≠ k} ↦ C j) :=
    funext fun j ↦ (hrest j j.2).symm
  rw [H]
  exact setLIntegral_pos_of_supportedBy hs (ENNReal.continuous_ofReal.comp
    (continuous_marginal (fun (j : {j : ι // j ≠ k}) ↦ (hφ j).sub (hφ k))
      (fun j ↦ hac j j.2) (fun j ↦ hC j))) hp

/-- Transfer the entire finite family by replacing exactly the indices in a
finite subset. The time space and its finite law are arbitrary. -/
theorem transfer_of_map_ac {φ : ι → α → ℝ} (hφ : ∀ i, Measurable (φ i))
    (hac : ∀ i j, i ≠ j → μ.map (fun t ↦ φ i t - φ j t) ≪ volume)
    {A K : ι → Set ℝ} (hA : ∀ i, MeasurableSet (A i)) (hK : ∀ i, MeasurableSet (K i))
    (hs : ∀ i, SupportedBy (K i) (A i)) (hp : 0 < (volume.prod μ) (maskEvent φ K)) :
    0 < (volume.prod μ) (maskEvent φ A) := by
  classical
  let _ := Fintype.ofFinite ι
  let mix (s : Finset ι) (i : ι) := if i ∈ s then A i else K i
  have hm (s : Finset ι) (i : ι) : MeasurableSet (mix s i) := by
    by_cases hi : i ∈ s <;> simp [mix, hi, hA, hK]
  have H (s : Finset ι) : 0 < (volume.prod μ) (maskEvent φ (mix s)) := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using hp
    | @insert k s hk ih =>
      apply transfer_one hφ k (fun j hj ↦ hac j k hj) (hm s) (hm (insert k s)) ?_ ?_ ih
      · intro j hj
        simp [mix, hj]
      · simpa [mix, hk] using hs k
  simpa [mix] using H Finset.univ

end Transfer

section Interval

variable {ι : Type*} [Finite ι] {φ : ι → ℝ → ℝ} {a b : ℝ} {A K : ι → Set ℝ}

/-- Move an explicit time restriction into the base measure while keeping
Lebesgue measure unrestricted in the angle coordinate. -/
theorem volume_time_maskEvent (J : Set ℝ) (hφ : ∀ i, Measurable (φ i))
    {C : ι → Set ℝ} (hC : ∀ i, MeasurableSet (C i)) :
    volume {q : ℝ × ℝ | q.2 ∈ J ∧ ∀ i, q.1 + φ i q.2 ∈ C i} =
      (volume.prod (volume.restrict J)) (maskEvent φ C) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := volume) (univ : Set ℝ) J
  rw [Measure.restrict_univ] at h
  rw [h, Measure.restrict_apply (measurableSet_maskEvent hφ hC), ← Measure.volume_eq_prod]
  congr 1
  ext q
  simp [maskEvent, and_comm]

/-- **Angular support transfer on an open bounded interval.** For a finite
family, positive two-dimensional Lebesgue mass for the supported masks implies
positive mass for the actual masks. Global Borel phases suffice; there are no
derivative hypotheses outside `(a,b)` or at its endpoints. Use `a := 0`,
`b := r` for the interval `(0,r)`. -/
theorem transfer_Ioo (hφ : ∀ i, Measurable (φ i))
    (hd : ∀ i j, i ≠ j → ∀ t ∈ Ioo a b, deriv (fun s ↦ φ i s - φ j s) t ≠ 0)
    (hA : ∀ i, MeasurableSet (A i)) (hK : ∀ i, MeasurableSet (K i))
    (hs : ∀ i, SupportedBy (K i) (A i))
    (hp : 0 < volume {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + φ i q.2 ∈ K i}) :
    0 < volume {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + φ i q.2 ∈ A i} := by
  rw [volume_time_maskEvent _ hφ hK] at hp
  rw [volume_time_maskEvent _ hφ hA]
  exact transfer_of_map_ac hφ (fun i j h ↦
    map_restrict_Ioo_ac_of_deriv_ne_zero ((hφ i).sub (hφ j)) (hd i j h)) hA hK hs hp

/-- Local version: the phases need not even be measurable outside the time
interval. Internally we use the zero Borel extensions, which have exactly the
same germs and thus the same derivatives in the open interval. -/
theorem transfer_Ioo_of_continuousOn (hφ : ∀ i, ContinuousOn (φ i) (Ioo a b))
    (hd : ∀ i j, i ≠ j → ∀ t ∈ Ioo a b, deriv (fun s ↦ φ i s - φ j s) t ≠ 0)
    (hA : ∀ i, MeasurableSet (A i)) (hK : ∀ i, MeasurableSet (K i))
    (hs : ∀ i, SupportedBy (K i) (A i))
    (hp : 0 < volume {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + φ i q.2 ∈ K i}) :
    0 < volume {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + φ i q.2 ∈ A i} := by
  classical
  let ψ (i : ι) := (Ioo a b).piecewise (φ i) 0
  have hψ (i) : Measurable (ψ i) :=
    (hφ i).measurable_piecewise continuous_zero.continuousOn measurableSet_Ioo
  have hder (i j : ι) (hij : i ≠ j) (t : ℝ) (ht : t ∈ Ioo a b) :
      deriv (fun s ↦ ψ i s - ψ j s) t ≠ 0 := by
    have he : (fun s ↦ ψ i s - ψ j s) =ᶠ[𝓝 t] (fun s ↦ φ i s - φ j s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      simp [ψ, hs']
    rw [he.deriv_eq]
    exact hd i j hij t ht
  have eqE (C : ι → Set ℝ) :
      {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + ψ i q.2 ∈ C i} =
      {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + φ i q.2 ∈ C i} := by
    ext q
    simp only [mem_ofPred_eq]
    exact and_congr_right fun ht ↦ by simp [ψ, ht]
  rw [← eqE A]
  exact transfer_Ioo hψ hder hA hK hs (by rwa [eqE K])

/-- Canonical essential-support formulation, with `K i` filled in as the
(topological) support of Lebesgue measure restricted to `A i`. -/
theorem transfer_support_Ioo (hφ : ∀ i, ContinuousOn (φ i) (Ioo a b))
    (hd : ∀ i j, i ≠ j → ∀ t ∈ Ioo a b, deriv (fun s ↦ φ i s - φ j s) t ≠ 0)
    (hA : ∀ i, MeasurableSet (A i))
    (hp : 0 < volume {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧
      ∀ i, q.1 + φ i q.2 ∈ (volume.restrict (A i)).support}) :
    0 < volume {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + φ i q.2 ∈ A i} :=
  transfer_Ioo_of_continuousOn hφ hd hA (fun _ ↦ Measure.isClosed_support.measurableSet)
    (fun i ↦ (supportedBy_iff_subset_support (hA i)).mpr Subset.rfl) hp

/-- Positivity of a horizontally periodic planar event can be tested in any
single full period. This also works for infinite total mass, by a countable
cover with measure-preserving integer translates. -/
theorem volume_period_pos_iff (E : Set (ℝ × ℝ)) {T : ℝ} (hT : 0 < T) (c : ℝ)
    (hper : ∀ t, Function.Periodic (fun θ : ℝ ↦ (θ,t) ∈ E) T) :
    0 < volume {q : ℝ × ℝ | q.1 ∈ Ico c (c + T) ∧ q ∈ E} ↔ 0 < volume E := by
  let S := {q : ℝ × ℝ | q.1 ∈ Ico c (c + T) ∧ q ∈ E}
  constructor
  · exact fun h ↦ h.trans_le (measure_mono fun _ hq ↦ hq.2)
  · intro h
    refine pos_iff_ne_zero.mpr fun hzero ↦ h.ne' ?_
    refine measure_mono_null (t := ⋃ n : ℤ, (fun q : ℝ × ℝ ↦ q + (n • T, 0)) ⁻¹' S) ?_ ?_
    · rintro ⟨θ,t⟩ ht
      obtain ⟨n, hn⟩ := (existsUnique_add_zsmul_mem_Ico hT θ c).exists
      refine mem_iUnion.mpr ⟨n, hn, ?_⟩
      change (θ + n • T, t + 0) ∈ E
      rw [add_zero]
      exact ((hper t).zsmul n θ).mpr ht
    · exact measure_iUnion_null fun n ↦ (measure_preimage_add_right volume (n • T, 0) S).trans hzero

/-- **Full-period version for lifted periodic masks.** Only the *target* masks
`A i` must be periodic. For angles in radians use `T = 2 * Real.pi` and `c = 0`.
No behavior of the phases outside the open time interval is required. -/
theorem transfer_Ioo_periodic {T : ℝ} (hT : 0 < T) (c : ℝ)
    (hper : ∀ i, Function.Periodic (fun θ : ℝ ↦ θ ∈ A i) T)
    (hφ : ∀ i, ContinuousOn (φ i) (Ioo a b))
    (hd : ∀ i j, i ≠ j → ∀ t ∈ Ioo a b, deriv (fun s ↦ φ i s - φ j s) t ≠ 0)
    (hA : ∀ i, MeasurableSet (A i)) (hK : ∀ i, MeasurableSet (K i))
    (hs : ∀ i, SupportedBy (K i) (A i))
    (hp : 0 < volume {q : ℝ × ℝ | q.1 ∈ Ico c (c + T) ∧ q.2 ∈ Ioo a b ∧
      ∀ i, q.1 + φ i q.2 ∈ K i}) :
    0 < volume {q : ℝ × ℝ | q.1 ∈ Ico c (c + T) ∧ q.2 ∈ Ioo a b ∧
      ∀ i, q.1 + φ i q.2 ∈ A i} := by
  let E := {q : ℝ × ℝ | q.2 ∈ Ioo a b ∧ ∀ i, q.1 + φ i q.2 ∈ A i}
  have hE (t : ℝ) : Function.Periodic (fun θ : ℝ ↦ (θ,t) ∈ E) T := by
    intro θ
    apply propext
    change (_ ∧ _) ↔ (_ ∧ _)
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    change (θ + T + φ i t ∈ A i) ↔ θ + φ i t ∈ A i
    rw [add_right_comm θ T (φ i t)]
    exact Iff.of_eq (hper i (θ + φ i t))
  apply (volume_period_pos_iff E hT c hE).mpr
  exact transfer_Ioo_of_continuousOn hφ hd hA hK hs <|
    hp.trans_le (measure_mono fun _ hq ↦ hq.2)

end Interval


end HNAngularTransfer
