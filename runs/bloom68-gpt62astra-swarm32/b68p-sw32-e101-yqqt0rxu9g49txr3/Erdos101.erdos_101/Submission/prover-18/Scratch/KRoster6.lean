import Submission.Scratch.StripErgodic6

/-!
# From an ordinary, partially named roster to the shear-stationary strip law

`Rows` contains only the measurable reads of the process. A slot is not a tag. The
kernel sums a Dirac measure for each *active* name, and zero for every other name.
Two names displaying the same record still count twice. Covariance needs a bijection
of active subtypes only, a.e. for each shift: no extension to unused names, measurable
choice of bijections, cocycle of bijections or distinguished Palm sample is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal
namespace Erdos101.KRoster
open StripErgodic

/-- Ordinary Borel line reads on a countable set of possible names. -/
structure Rows (Ω A : Type*) [MeasurableSpace Ω] [MeasurableSpace A] where
  active : Ω → ℕ → Prop
  tag : Ω → ℕ → A
  b : Ω → ℕ → ℝ
  active_meas (i : ℕ) : MeasurableSet {x | active x i}
  tag_meas (i : ℕ) : Measurable (fun x ↦ tag x i)
  b_meas (i : ℕ) : Measurable (fun x ↦ b x i)

namespace Rows
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] (R : Rows Ω A)

abbrev Active (x : Ω) := ↥{i : ℕ | R.active x i}

def read (x : Ω) (i : ℕ) : A × ℝ := (R.tag x i, R.b x i)

@[fun_prop] theorem measurable_read (i : ℕ) : Measurable (fun x ↦ R.read x i) :=
  (R.tag_meas i).prodMk (R.b_meas i)

/-- The exact names (not distinct records) in `S`. -/
def ids (x : Ω) (S : Set (A × ℝ)) : Set ℕ := {i | R.active x i ∧ R.read x i ∈ S}

/-- A single gated Dirac kernel. -/
def slot (i : ℕ) : Kernel Ω (A × ℝ) := by
  classical
  exact Kernel.piecewise (R.active_meas i)
    (Kernel.deterministic _ (R.measurable_read i)) 0

instance (i : ℕ) : IsFiniteKernel (R.slot i) := by unfold slot; infer_instance

/-- The real (genuine-active-name) counting kernel, **not** the measure of the entire
padded roster. `Kernel.sum` provides kernel measurability, not just samplewise measures. -/
def REAL_KERNEL : Kernel Ω (A × ℝ) := Kernel.sum R.slot

instance : IsSFiniteKernel R.REAL_KERNEL := by unfold REAL_KERNEL; infer_instance

open Classical in
theorem slot_apply (x : Ω) (i : ℕ) : R.slot i x =
    if R.active x i then Measure.dirac (R.read x i) else 0 := rfl

/-- Explicit measure sum on the *active* subtype at this sample. -/
theorem kernel_eq_sum (x : Ω) : R.REAL_KERNEL x =
    Measure.sum (fun i : R.Active x ↦ Measure.dirac (R.read x i)) := by
  classical
  ext S hS
  rw [REAL_KERNEL, Kernel.sum_apply' _ _ hS, Measure.sum_apply _ hS,
    tsum_subtype {i : ℕ | R.active x i} (fun i ↦ (Measure.dirac (R.read x i)) S)]
  apply tsum_congr
  intro i
  by_cases h : R.active x i <;> simp [slot_apply, Set.indicator, h]

/-- Arbitrary nonnegative Borel tests count physical names with multiplicity. -/
theorem lintegral_kernel (x : Ω) {f : A × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(R.REAL_KERNEL x) = ∑' i : R.Active x, f (R.read x i) := by
  rw [R.kernel_eq_sum, lintegral_sum_measure]
  simp only [lintegral_dirac' _ hf]

/-- For Borel `S`, kernel evaluation literally equals counting measure of `ids x S`. -/
theorem kernel_apply_count (x : Ω) {S : Set (A × ℝ)} (hS : MeasurableSet S) :
    R.REAL_KERNEL x S = Measure.count (R.ids x S) := by
  classical
  rw [REAL_KERNEL, Kernel.sum_apply' _ _ hS, Measure.count, Measure.sum_apply _ (Set.to_countable _).measurableSet]
  apply tsum_congr
  intro i
  by_cases ha : R.active x i <;> by_cases hi : R.read x i ∈ S <;>
    simp [slot_apply, ha, Measure.dirac_apply' _ hS, ids, Set.indicator, hi]

theorem measurable_count_ids {S : Set (A × ℝ)} (hS : MeasurableSet S) :
    Measurable (fun x ↦ Measure.count (R.ids x S)) := by
  simp_rw [← R.kernel_apply_count _ hS]; exact R.REAL_KERNEL.measurable_coe hS

/-- Neither the tag nor the offset on an unused name can affect a sample measure. -/
theorem kernel_congr_active {T : Rows Ω A} {x : Ω}
    (ha : ∀ i, R.active x i ↔ T.active x i)
    (ht : ∀ i, R.active x i → R.read x i = T.read x i) : R.REAL_KERNEL x = T.REAL_KERNEL x := by
  ext S hS
  rw [R.kernel_apply_count x hS, T.kernel_apply_count x hS]
  congr 1
  ext i
  by_cases h : R.active x i
  · simp [ids, h, (ha i).mp h, ht i h]
  · simp [ids, h, mt (ha i).mpr h]

theorem kernel_eq_zero_of_no_active {x : Ω} (h : ∀ i, ¬ R.active x i) : R.REAL_KERNEL x = 0 := by
  ext S hS
  rw [R.kernel_apply_count x hS]
  simp [ids, h]

/-- Local finiteness is stated on the ordinary label reads, not on an input kernel. -/
def LocFinite : Prop := ∀ x r, Set.Finite {i | R.active x i ∧ |R.b x i| ≤ r}

theorem finite_ids_strip (hl : R.LocFinite) (x : Ω) (W : Set A) (u v : ℝ) :
    (R.ids x (strip W u v)).Finite := by
  apply (hl x (max (-u) v)).subset
  rintro i ⟨ha, _, hlo, hhi⟩
  change u ≤ R.b x i at hlo
  change R.b x i < v at hhi
  exact ⟨ha, abs_le.mpr ⟨by linarith [le_max_left (-u) v], hhi.le.trans (le_max_right _ _)⟩⟩

/-- The actual natural count in a tagged half-open slab. Use `LocFinite` when interpreting
`ncard` (which, in Mathlib, would be zero for an infinite set). -/
def slabCount (x : Ω) (W : Set A) (u v : ℝ) : ℕ := (R.ids x (strip W u v)).ncard

theorem kernel_apply_slab (hl : R.LocFinite) (x : Ω) {W : Set A} (hW : MeasurableSet W) (u v : ℝ) :
    R.REAL_KERNEL x (strip W u v) = R.slabCount x W u v := by
  have h := R.finite_ids_strip hl x W u v
  rw [R.kernel_apply_count x (show MeasurableSet (strip W u v) from hW.prod measurableSet_Ico), Measure.count_apply_finite _ h,
    slabCount, Set.ncard_eq_toFinset_card _ h]

theorem measurable_slabCount (hl : R.LocFinite) {W : Set A} (hW : MeasurableSet W) (u v : ℝ) :
    Measurable (fun x ↦ R.slabCount x W u v) := by
  have h := Nat.measurable_floor.comp (R.REAL_KERNEL.measurable_coe (show MeasurableSet (strip W u v) from hW.prod measurableSet_Ico)).ennreal_toReal
  simpa only [comp_def, R.kernel_apply_slab hl _ hW, ENNReal.toReal_natCast, Nat.floor_natCast] using h

/-- Samplewise local finiteness in the topological sense (hence also finiteness on compacts). -/
theorem locallyFinite_kernel [TopologicalSpace A] (hl : R.LocFinite) (x : Ω) :
    IsLocallyFiniteMeasure (R.REAL_KERNEL x) := by
  constructor
  rintro ⟨a,b⟩
  refine ⟨univ ×ˢ Ioo (b-1) (b+1), (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ a, by simp⟩, ?_⟩
  apply (measure_mono (Set.prod_mono (Subset.rfl (s := (univ : Set A))) Ioo_subset_Ico_self)).trans_lt
  rw [← strip, R.kernel_apply_slab hl x MeasurableSet.univ]
  exact ENNReal.natCast_lt_top _

/-- First moment is that of the actual number of active IDs in the unit strip. -/
def UnitFirst (P : Measure Ω) : Prop :=
  (∫⁻ x, (R.slabCount x univ 0 1 : ℝ≥0∞) ∂P) ≠ ∞

theorem unitFirst_of_integrable {P : Measure Ω}
    (h : Integrable (fun x ↦ (R.slabCount x univ 0 1 : ℝ)) P) : R.UnitFirst P := by
  simpa only [UnitFirst, Real.enorm_natCast] using (hasFiniteIntegral_iff_enorm.mp h.hasFiniteIntegral).ne

/-- The first angular intensity measure. This is constructed, not part of the input. -/
abbrev spectrum (P : Measure Ω) : Measure A := angular P R.REAL_KERNEL

theorem spectrum_apply (P : Measure Ω) (hl : R.LocFinite) {W : Set A} (hW : MeasurableSet W) :
    R.spectrum P W = ∫⁻ x, (R.slabCount x W 0 1 : ℝ≥0∞) ∂P := by
  simp only [spectrum, angular_apply hW, R.kernel_apply_slab hl _ hW]

open Classical in
/-- Total active weight in a slab. Inactive rows never contribute, even when the same
physical record or the same bounded tag occurs many times in dummy slots. -/
def markSum (w : A → ℝ≥0∞) (x : Ω) (u v : ℝ) : ℝ≥0∞ :=
  ∑' i : R.Active x, if R.b x i ∈ Ico u v then w (R.tag x i) else 0

theorem lintegral_spectrum (P : Measure Ω) {w : A → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ a, w a ∂(R.spectrum P) = ∫⁻ x, R.markSum w x 0 1 ∂P := by
  let S := strip (univ : Set A) 0 1
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ico
  have hp : Measurable (fun p : A × ℝ ↦ w p.1) := hw.comp measurable_fst
  change (∫⁻ a, w a ∂((((R.REAL_KERNEL : Ω → Measure _) ∘ₘ P).restrict S).map Prod.fst)) = _
  rw [lintegral_map hw measurable_fst, ← lintegral_indicator hS,
    Measure.lintegral_bind R.REAL_KERNEL.aemeasurable (hp.indicator hS).aemeasurable]
  apply lintegral_congr
  intro x
  rw [R.lintegral_kernel _ (hp.indicator hS)]
  simp [markSum, Set.indicator, S, strip, read]

/-- Keep a sample-dependent unary mark, not just the slope. For f88 use a compact
metric payload; measurability is all this constructor and its projection need. -/
def addMark {B : Type*} [MeasurableSpace B] (g : Ω → ℕ → B) (hg : ∀ i, Measurable fun x ↦ g x i) :
    Rows Ω (A × B) where
  active := R.active
  tag x i := (R.tag x i, g x i)
  b := R.b
  active_meas := R.active_meas
  tag_meas i := (R.tag_meas i).prodMk (hg i)
  b_meas := R.b_meas

section AddMark
variable {B : Type*} [MeasurableSpace B] {g : Ω → ℕ → B} (hg : ∀ i, Measurable fun x ↦ g x i)

theorem kernel_addMark_forget (x : Ω) :
    ((R.addMark g hg).REAL_KERNEL x).map (fun p : (A × B) × ℝ ↦ (p.1.1, p.2)) = R.REAL_KERNEL x := by
  have hm : Measurable (fun p : (A × B) × ℝ ↦ (p.1.1, p.2)) := by fun_prop
  ext S hS
  rw [Measure.map_apply hm hS, kernel_apply_count _ _ (hm hS), R.kernel_apply_count x hS]
  rfl

theorem spectrum_addMark_forget (P : Measure Ω) :
    ((R.addMark g hg).spectrum P).map Prod.fst = R.spectrum P := by
  ext W hW
  rw [Measure.map_apply measurable_fst hW, spectrum, spectrum, angular_apply (measurable_fst hW), angular_apply hW]
  apply lintegral_congr
  intro x
  rw [kernel_apply_count _ _ (show MeasurableSet (strip (Prod.fst ⁻¹' W : Set (A × B)) 0 1) from
    (measurable_fst hW).prod measurableSet_Ico), R.kernel_apply_count _
    (show MeasurableSet (strip W 0 1) from hW.prod measurableSet_Ico)]
  rfl

theorem unitFirst_addMark {P : Measure Ω} : (R.addMark g hg).UnitFirst P ↔ R.UnitFirst P := by
  simp [UnitFirst, slabCount, ids, strip, read, addMark]

end AddMark

section Shift
variable [AddAction Plane Ω]

/-- Exact physical transport on an active-old to active-new equivalence. Its existence
is all we use, separately for each translation and almost every sample. -/
def ReindexesAt (m : A → ℝ) (z : Plane) (x : Ω) : Prop :=
  ∃ e : R.Active x ≃ R.Active (z +ᵥ x), ∀ i : R.Active x,
    R.tag (z +ᵥ x) (e i) = R.tag x i ∧
    R.b (z +ᵥ x) (e i) = R.b x i + m (R.tag x i) * z.1 - z.2

/-- No conditions on slopes/offsets of dummy rows occur here. -/
theorem recenter_of_reindex {m : A → ℝ} (hm : Measurable m) {z : Plane} {x : Ω}
    (hx : R.ReindexesAt m z x) : R.REAL_KERNEL (z +ᵥ x) = (R.REAL_KERNEL x).map (recenter m z) := by
  obtain ⟨e, he⟩ := hx
  have hp (i : R.Active x) : R.read (z +ᵥ x) (e i) = recenter m z (R.read x i) :=
    Prod.ext (he i).1 (he i).2
  ext S hS
  rw [Measure.map_apply (measurable_recenter hm z) hS, R.kernel_eq_sum, R.kernel_eq_sum,
    Measure.sum_apply _ hS, Measure.sum_apply _ ((measurable_recenter hm z) hS), ← e.tsum_eq]
  apply tsum_congr
  intro i
  rw [hp, Measure.dirac_apply' _ hS, Measure.dirac_apply' _ ((measurable_recenter hm z) hS)]
  rfl

/-- The requested adapter, with no assumed kernel, sample moments of order two or ergodicity. -/
theorem law {P : Measure Ω} {m : A → ℝ} (hm : Measurable m) (hbound : ∃ M, ∀ a, |m a| ≤ M)
    (hl : R.LocFinite) (hfirst : R.UnitFirst P) (he : ∀ z, ∀ᵐ x ∂P, R.ReindexesAt m z x) :
    Law P R.REAL_KERNEL m where
  meas := hm
  bound := hbound
  finite_strip x u v := by rw [R.kernel_apply_slab hl x MeasurableSet.univ]; exact ENNReal.natCast_ne_top _
  first := by simpa only [UnitFirst, R.kernel_apply_slab hl _ MeasurableSet.univ] using hfirst
  cov z := (he z).mono fun _ hx ↦ R.recenter_of_reindex hm hx

/-- Compact Borel mark version: the bound and slope measurability follow from continuity. -/
theorem law_compact [MetricSpace A] [CompactSpace A] [BorelSpace A] {P : Measure Ω} {m : A → ℝ}
    (hm : Continuous m) (hl : R.LocFinite) (hfirst : R.UnitFirst P)
    (he : ∀ z, ∀ᵐ x ∂P, R.ReindexesAt m z x) : Law P R.REAL_KERNEL m := by
  apply R.law hm.measurable _ hl hfirst he
  simpa [Real.norm_eq_abs] using isCompact_univ.exists_bound_of_continuousOn hm.continuousOn

/-- An extra mark may depend on the sample and the name. Only its values on active
names have to be preserved by the *same* matching as that of the physical lines. -/
theorem law_addMark {B : Type*} [MeasurableSpace B] {g : Ω → ℕ → B} (hg : ∀ i, Measurable fun x ↦ g x i)
    {P : Measure Ω} {m : A → ℝ} (hm : Measurable m) (hb : ∃ M, ∀ a, |m a| ≤ M)
    (hl : R.LocFinite) (hf : R.UnitFirst P)
    (he : ∀ z : Plane, ∀ᵐ x ∂P, ∃ e : R.Active x ≃ R.Active (z +ᵥ x), ∀ i : R.Active x,
      R.tag (z +ᵥ x) (e i) = R.tag x i ∧ g (z +ᵥ x) (e i) = g x i ∧
      R.b (z +ᵥ x) (e i) = R.b x i + m (R.tag x i) * z.1 - z.2) :
    Law P (R.addMark g hg).REAL_KERNEL (m ∘ Prod.fst) := by
  obtain ⟨M, hM⟩ := hb
  apply (R.addMark g hg).law (hm.comp measurable_fst) ⟨M, fun a ↦ hM a.1⟩ hl ((R.unitFirst_addMark hg).mpr hf)
  intro z
  filter_upwards [he z] with x ⟨e, h⟩
  exact ⟨e, fun i ↦ ⟨Prod.ext (h i).1 (h i).2.1, (h i).2.2⟩⟩

/-- Actual normalized counts recover the same deterministic spectrum in both directions,
for every Borel tag test separately, simultaneously on all dilates of real intervals. -/
theorem ae_slabCount_rate {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableConstVAdd Plane Ω]
    [ErgodicVAdd Plane Ω P] {m : A → ℝ} (H : Law P R.REAL_KERNEL m) (hl : R.LocFinite)
    {W : Set A} (hW : MeasurableSet W) : ∀ᵐ x ∂P, ∀ u v : ℝ, u ≤ v →
    Tendsto (fun n : ℕ ↦ (R.slabCount x W (u*n) (v*n) : ℝ) / n) atTop
      (𝓝 ((R.spectrum P).real W * (v-u))) := by
  filter_upwards [H.ae_rect_rate hW] with x hx u v huv
  have h := hx u v huv
  change Tendsto (fun n : ℕ ↦ (R.REAL_KERNEL x).real (strip W (u*n) (v*n)) / n) _ _ at h
  simpa only [measureReal_def, R.kernel_apply_slab hl _ hW, ENNReal.toReal_natCast] using h

end Shift
end Rows
end Erdos101.KRoster
