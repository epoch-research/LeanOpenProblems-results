import Submission.Scratch.RelativeStable21
import Mathlib.MeasureTheory.Group.FoelnerFilter

/-!
# Continuous-time Følner averages of varying marked laws

`average` samples a time and an initial state independently, then applies a jointly
measurable action. The time law will be normalized Haar measure on a finite window;
the initial joint law can vary arbitrarily with the window. In the cluster theorem
only the averaged first marginal must stay fixed. No continuity of the action in
the base or in time is needed.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Function
open scoped ENNReal Pointwise symmDiff Topology BoundedContinuousFunction

namespace E101Folner

section Average

variable {G Z : Type*} [MeasurableSpace G] [MeasurableSpace Z]

/-- Normalized restriction to a window of positive finite mass. In particular this
is *not* counting measure when the reference measure is Lebesgue measure. -/
def timeLaw (m : Measure G) (B : Set G) (h₀ : m B ≠ 0) (h₁ : m B ≠ ∞) : ProbabilityMeasure G :=
  ⟨ProbabilityTheory.cond m B, ProbabilityTheory.cond_isProbabilityMeasure_of_finite h₀ h₁⟩

/-- The law of `step t z` for independent `t ∼ u`, `z ∼ p`. -/
def average (step : G → Z → Z) (hs : Measurable (uncurry step))
    (u : ProbabilityMeasure G) (p : ProbabilityMeasure Z) : ProbabilityMeasure Z :=
  (u.prod p).map hs.aemeasurable

variable {step : G → Z → Z} (hs : Measurable (uncurry step))
    (u : ProbabilityMeasure G) (p : ProbabilityMeasure Z)

/-- Exact evaluation on an arbitrary measurable event. -/
theorem average_apply {A : Set Z} (hA : MeasurableSet A) :
    (average step hs u p : Measure Z) A = ∫⁻ t, (p : Measure Z) (step t ⁻¹' A) ∂u :=
  ((u.prod p).map_apply' hs.aemeasurable hA).trans (Measure.prod_apply (hs hA))

/-- A property of the averaged law is a property at almost every time and
almost every initial state, not necessarily at every point of the window. -/
theorem ae_average_iff {A : Set Z} (hA : MeasurableSet A) :
    (∀ᵐ z ∂(average step hs u p : Measure Z), z ∈ A) ↔
    ∀ᵐ t ∂(u : Measure G), ∀ᵐ z ∂(p : Measure Z), step t z ∈ A := by
  exact (ae_map_iff hs.aemeasurable hA).trans (Measure.ae_prod_iff_ae_ae (hs hA))

/-- Tonelli for a nonnegative load, with no integrability assumption. -/
theorem lintegral_average {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(average step hs u p : Measure Z) = ∫⁻ t, ∫⁻ z, f (step t z) ∂p ∂u :=
  (lintegral_map hf hs).trans (lintegral_prod _ (hf.comp hs).aemeasurable)

/-- Fubini for an integrable real load. -/
theorem integral_average {f : Z → ℝ} (hf : Integrable f (average step hs u p : Measure Z)) :
    ∫ z, f z ∂(average step hs u p : Measure Z) = ∫ t, ∫ z, f (step t z) ∂p ∂u :=
  (integral_map hs.aemeasurable hf.aestronglyMeasurable).trans
    (integral_prod _ (hf.comp_measurable hs))

variable {m : Measure G} {B : Set G} (h₀ : m B ≠ 0) (h₁ : m B ≠ ∞)

/-- Exact measurable-event test under Haar restriction. -/
theorem window_apply {A : Set Z} (hA : MeasurableSet A) :
    (average step hs (timeLaw m B h₀ h₁) p : Measure Z) A =
      (m B)⁻¹ * ∫⁻ t in B, (p : Measure Z) (step t ⁻¹' A) ∂m :=
  (average_apply hs _ p hA).trans (lintegral_smul_measure _ _)

/-- Exact almost-sure test using the *unnormalized* Haar restriction. -/
theorem ae_window_iff {A : Set Z} (hA : MeasurableSet A) :
    (∀ᵐ z ∂(average step hs (timeLaw m B h₀ h₁) p : Measure Z), z ∈ A) ↔
    ∀ᵐ t ∂m.restrict B, ∀ᵐ z ∂(p : Measure Z), step t z ∈ A :=
  (ae_average_iff hs _ p hA).trans (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr h₁))

/-- The precise normalized window integral for a nonnegative load. -/
theorem lintegral_window {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(average step hs (timeLaw m B h₀ h₁) p : Measure Z) =
      (m B)⁻¹ * ∫⁻ t in B, ∫⁻ z, f (step t z) ∂p ∂m :=
  (lintegral_average hs _ p hf).trans (lintegral_smul_measure _ _)

/-- The state-first form of Tonelli: useful when the time spent by each individual
initial marked state in a strip is estimated geometrically. -/
theorem lintegral_window_swap [SFinite m] {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(average step hs (timeLaw m B h₀ h₁) p : Measure Z) =
      (m B)⁻¹ * ∫⁻ z, ∫⁻ t in B, f (step t z) ∂m ∂p := by
  rw [lintegral_window hs p h₀ h₁ hf]
  exact congrArg ((m B)⁻¹ * ·) (lintegral_lintegral_swap (hf.comp hs).aemeasurable)

/-- The precise normalized window integral for an integrable real load. -/
theorem integral_window {f : Z → ℝ}
    (hf : Integrable f (average step hs (timeLaw m B h₀ h₁) p : Measure Z)) :
    ∫ z, f z ∂(average step hs (timeLaw m B h₀ h₁) p : Measure Z) =
      (m.real B)⁻¹ * ∫ t in B, ∫ z, f (step t z) ∂p ∂m := by
  rw [integral_average hs _ p hf]
  exact (integral_smul_measure _ _).trans (by simp [measureReal_def])

end Average

section Marginal

variable {G X K : Type*} [MeasurableSpace G] [MeasurableSpace X] [MeasurableSpace K]
  {step : G → X × K → X × K} (hs : Measurable (uncurry step)) (u : ProbabilityMeasure G)
  {P : ProbabilityMeasure X} {p : ProbabilityMeasure (X × K)}

/-- Each time-map need only preserve the *base* marginal, not the initial marked law. -/
theorem map_fst_average
    (hp : ∀ᵐ t ∂(u : Measure G), MeasurePreserving (Prod.fst ∘ step t) (p : Measure (X × K))
      (P : Measure X)) : (average step hs u p).map measurable_fst.aemeasurable = P := by
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  rw [ProbabilityMeasure.map_apply' _ _ hA, average_apply hs u p (measurable_fst hA)]
  calc
    _ = ∫⁻ _ : G, (P : Measure X) A ∂u := lintegral_congr_ae <| hp.mono fun t ht =>
      ht.measure_preimage hA.nullMeasurableSet
    _ = _ := by simp

/-- In particular this holds when the time-map projects to a `P`-preserving base action. -/
theorem map_fst_average_of_projects {base : G → X → X}
    (hp : p.map measurable_fst.aemeasurable = P)
    (hb : ∀ t, MeasurePreserving (base t) (P : Measure X) P)
    (hproj : ∀ t z, (step t z).1 = base t z.1) :
    (average step hs u p).map measurable_fst.aemeasurable = P := by
  apply map_fst_average hs u
  refine ae_of_all _ fun t => ?_
  have he : Prod.fst ∘ step t = base t ∘ Prod.fst := funext (hproj t)
  rw [he]
  exact (hb t).comp ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hp⟩

end Marginal

section Defect

variable {G Z : Type*} [MeasurableSpace G] [MeasurableSpace Z] {m : Measure G}

/-- The bound is the mass of the symmetric difference, not twice that mass. -/
private theorem norm_sub_setIntegral_le {S T : Set G} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hS' : m S ≠ ∞) (hT' : m T ≠ ∞)
    {F : G → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) :
    ‖(∫ x in S, F x ∂m) - ∫ x in T, F x ∂m‖ ≤ C * m.real (S ∆ T) := by
  classical
  have hi {U : Set G} (hU : MeasurableSet U) (hu : m U ≠ ∞) : Integrable (U.indicator F) m :=
    (IntegrableOn.of_bound hu.lt_top hF.aestronglyMeasurable C (ae_of_all _ hC)).integrable_indicator hU
  have hD := hS.symmDiff hT
  rw [← integral_indicator hS, ← integral_indicator hT, ← integral_sub (hi hS hS') (hi hT hT')]
  calc
    _ ≤ ∫ x, (S ∆ T).indicator (fun _ => C) x ∂m := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_const (measure_symmDiff_ne_top hS' hT')).integrable_indicator hD)
      refine ae_of_all _ fun x => ?_
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp [Set.indicator, Set.symmDiff_def, hs, ht] <;> exact hC x
    _ = _ := by rw [integral_indicator_const _ hD, smul_eq_mul, mul_comm]

variable [AddGroup G] [MeasurableAdd G] [m.IsAddLeftInvariant]
  {step : G → Z → Z} (hs : Measurable (uncurry step))
  (hadd : ∀ g t z, step g (step t z) = step (g + t) z)

include hadd

/-- Uniform in the initial law (and even valid for bounded measurable, not only
continuous, tests). The action is *left* differentiated: `step g ∘ step t = step (g+t)`. -/
theorem norm_integral_defect_le (p : ProbabilityMeasure Z) {B : Set G} (hB : MeasurableSet B)
    (h₀ : m B ≠ 0) (h₁ : m B ≠ ∞) (g : G) {f : Z → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    let q := average step hs (timeLaw m B h₀ h₁) p
    ‖(∫ z, f (step g z) ∂(q : Measure Z)) - ∫ z, f z ∂(q : Measure Z)‖ ≤
      C * (m ((g +ᵥ B) ∆ B) / m B).toReal := by
  let q := average step hs (timeLaw m B h₀ h₁) p
  let F := fun t => ∫ z, f (step t z) ∂p
  have hF : Measurable F := (hf.comp hs).stronglyMeasurable.integral_prod_right'.measurable
  have hFC (t : G) : ‖F t‖ ≤ C := by
    simpa [F] using norm_integral_le_of_norm_le_const (μ := (p : Measure Z))
      (ae_of_all _ fun z => hC (step t z))
  have hg : Measurable (step g) := hs.comp measurable_prodMk_left
  have hi : Integrable f (q : Measure Z) := Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  have hi' : Integrable (fun z => f (step g z)) (q : Measure Z) :=
    Integrable.of_bound (hf.comp hg).aestronglyMeasurable C (ae_of_all _ fun z => hC _)
  have htranslate : (∫ t in g +ᵥ B, F t ∂m) = ∫ t in B, F (g + t) ∂m :=
    (measurePreserving_add_left m g).setIntegral_image_emb (measurableEmbedding_const_vadd g) F B
  have hbnd := norm_sub_setIntegral_le ((measurableEmbedding_const_vadd g).measurableSet_image.mpr hB)
    hB (show m (g +ᵥ B) ≠ ∞ by rwa [measure_vadd]) h₁ hF hFC
  dsimp only
  rw [integral_window hs p h₀ h₁ hi', integral_window hs p h₀ h₁ hi]
  simp_rw [hadd]
  change ‖_ * (∫ t in B, F (g + t) ∂m) - _ * (∫ t in B, F t ∂m)‖ ≤ _
  rw [← htranslate, ← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  calc
    _ ≤ (m.real B)⁻¹ * (C * m.real ((g +ᵥ B) ∆ B)) :=
      mul_le_mul_of_nonneg_left hbnd (inv_nonneg.mpr measureReal_nonneg)
    _ = _ := by rw [ENNReal.toReal_div]; simp only [measureReal_def, div_eq_mul_inv]; ring

/-- Measurable-event version of the same bound (in particular no continuity-set
requirement at finite windows). `real` is the real-valued mass of the event. -/
theorem abs_event_defect_le (p : ProbabilityMeasure Z) {B : Set G} (hB : MeasurableSet B)
    (h₀ : m B ≠ 0) (h₁ : m B ≠ ∞) (g : G) {A : Set Z} (hA : MeasurableSet A) :
    let q := average step hs (timeLaw m B h₀ h₁) p
    |(q : Measure Z).real (step g ⁻¹' A) - (q : Measure Z).real A| ≤ (m ((g +ᵥ B) ∆ B) / m B).toReal := by
  classical
  have hg : Measurable (step g) := hs.comp measurable_prodMk_left
  have he : (fun z => A.indicator (1 : Z → ℝ) (step g z)) = (step g ⁻¹' A).indicator 1 := by
    funext z
    by_cases hz : step g z ∈ A <;> simp [indicator, hz]
  have h := norm_integral_defect_le hs hadd p hB h₀ h₁ g (f := A.indicator (1 : Z → ℝ))
    (measurable_const.indicator hA) (C := 1) (fun z => by
      by_cases hz : z ∈ A <;> simp [indicator, hz])
  simpa only [he, integral_indicator_one hA, integral_indicator_one (hg hA), Real.norm_eq_abs, one_mul] using h

/-- The defect tends to zero even if the initial law and its integrand on the time
window change at every index. Only the common test sup bound enters. -/
theorem tendsto_integral_defect {ι : Type*} {l : Filter ι} (p : ι → ProbabilityMeasure Z)
    {B : ι → Set G} (h₀ : ∀ n, m (B n) ≠ 0) (h₁ : ∀ n, m (B n) ≠ ∞)
    (hB : IsAddFoelner G m l B) (g : G) {f : Z → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    let q := fun n => average step hs (timeLaw m (B n) (h₀ n) (h₁ n)) (p n)
    Tendsto (fun n => (∫ z, f (step g z) ∂(q n : Measure Z)) - ∫ z, f z ∂(q n : Measure Z)) l (𝓝 0) := by
  apply squeeze_zero_norm'
  · exact hB.eventually_measurableSet.mono fun n hn => norm_integral_defect_le hs hadd (p n)
      hn (h₀ n) (h₁ n) g hf hC
  · simpa using (((ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp
      (hB.tendsto_meas_vadd_symmDiff g)).const_mul C)

end Defect

section Cluster

variable {G X K : Type*} [MeasurableSpace G] [AddGroup G] [MeasurableAdd G]
  {m : Measure G} [m.IsAddLeftInvariant]
  [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
  {step : G → X × K → X × K} (hs : Measurable (uncurry step))

/-- Continuous-time Følner extraction. The very same subsequence works for **every**
`g`, without enumerating a dense subgroup or imposing continuity in `g`. -/
theorem exists_subseq_invariant
    (hadd : ∀ g t z, step g (step t z) = step (g + t) z)
    (P : ProbabilityMeasure X) (hc : ∀ g, ∀ᵐ x ∂(P : Measure X), Continuous (fun k => step g (x, k)))
    (p : ℕ → ProbabilityMeasure (X × K)) {B : ℕ → Set G}
    (h₀ : ∀ n, m (B n) ≠ 0) (h₁ : ∀ n, m (B n) ≠ ∞) (hB : IsAddFoelner G m atTop B)
    (hP : ∀ n, (average step hs (timeLaw m (B n) (h₀ n) (h₁ n)) (p n)).map
      measurable_fst.aemeasurable = P) :
    let q := fun n => average step hs (timeLaw m (B n) (h₀ n) (h₁ n)) (p n)
    ∃ (μ : ProbabilityMeasure (X × K)) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => q (s n)) atTop (𝓝 μ) ∧ μ.map measurable_fst.aemeasurable = P ∧
      ∀ g, MeasurePreserving (step g) (μ : Measure (X × K)) μ := by
  let q := fun n => average step hs (timeLaw m (B n) (h₀ n) (h₁ n)) (p n)
  obtain ⟨μ, s, hs', ht, hμ⟩ := E101Relative.exists_subseq_fixed_fst q hP
  refine ⟨μ, s, hs', ht, hμ, fun g => ?_⟩
  have hg : Measurable (step g) := hs.comp measurable_prodMk_left
  have hmap := E101Relative.tendsto_map_of_ae_fiber_continuous ht (fun n => hP (s n)) hg (hc g)
  suffices hmap' : Tendsto (fun n => (q (s n)).map hg.aemeasurable) atTop (𝓝 μ) from
    ⟨hg, congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hmap hmap')⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hdef := (tendsto_integral_defect hs hadd p h₀ h₁ hB g f.continuous.measurable
    f.norm_coe_le_norm).comp hs'.tendsto_atTop
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
  have hmg (i : ℕ) : (∫ z, f z ∂((q i).map hg.aemeasurable : Measure (X × K))) =
      ∫ z, f (step g z) ∂(q i : Measure (X × K)) :=
    integral_map hg.aemeasurable f.continuous.aestronglyMeasurable
  simp only [hmg]
  simpa only [Function.comp_def, q, sub_add_cancel, zero_add] using hdef.add htest

end Cluster

section Transfer

variable {G X K ι : Type*} [MeasurableSpace G]
  [MeasurableSpace X] [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
  {step : G → X × K → X × K} {hs : Measurable (uncurry step)}
  {l : Filter ι} [l.NeBot] {u : ι → ProbabilityMeasure G} {p : ι → ProbabilityMeasure (X × K)}
  {P : ProbabilityMeasure X} {μ : ProbabilityMeasure (X × K)}

/-- A relatively closed constraint (preimage of a closed set under a Borel,
mark-continuous observable) holding almost surely along the sampled orbits transfers
to the same weak limit. Take `T = id` for ordinary closed constraints. -/
theorem ae_limit_preimage_closed_of_orbits
    (ht : Tendsto (fun n => average step hs (u n) (p n)) l (𝓝 μ))
    (hP : ∀ n, (average step hs (u n) (p n)).map measurable_fst.aemeasurable = P)
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]
    {T : X × K → Y} (hT : Measurable T) (hc : ∀ᵐ x ∂(P : Measure X), Continuous (fun k => T (x, k)))
    {A : Set Y} (hA : IsClosed A)
    (ha : ∀ᶠ n in l, ∀ᵐ t ∂(u n : Measure G), ∀ᵐ z ∂(p n : Measure (X × K)), T (step t z) ∈ A) :
    ∀ᵐ z ∂(μ : Measure (X × K)), T z ∈ A := by
  have hS := hT hA.measurableSet
  have hprob (ν : ProbabilityMeasure (X × K)) :
      (∀ᵐ z ∂(ν : Measure (X × K)), T z ∈ A) ↔ (ν : Measure (X × K)) (T ⁻¹' A) = 1 := by
    simpa only [measure_univ, preimage] using
      (ae_iff_measure_eq (p := fun z => T z ∈ A) (μ := (ν : Measure (X × K))) hS.nullMeasurableSet)
  have he := ha.mono fun n hn => (hprob _).mp ((ae_average_iff hs (u n) (p n) hS).mpr hn)
  have h := E101Relative.limsup_measure_preimage_closed ht hP hT hc hA
  rw [limsup_congr he, limsup_const] at h
  exact (hprob _).mpr (le_antisymm prob_le_one h)

/-- Not just a bounded continuous test: a measurable field of continuous-mark loads
with integrable sup norm. This exact limit retains any eventual lower bound for the
time/state integral (by `ge_of_tendsto`). -/
theorem tendsto_average_load
    (ht : Tendsto (fun n => average step hs (u n) (p n)) l (𝓝 μ))
    (hP : ∀ n, (average step hs (u n) (p n)).map measurable_fst.aemeasurable = P)
    {F : X → C(K, ℝ)} (hF : Integrable F (P : Measure X)) :
    Tendsto (fun n => ∫ t, ∫ z, F (step t z).1 (step t z).2 ∂(p n : Measure (X × K)) ∂(u n : Measure G))
      l (𝓝 (∫ z, F z.1 z.2 ∂(μ : Measure (X × K)))) := by
  apply (E101Relative.tendsto_integral_eval ht hP hF).congr
  intro n
  exact integral_average hs (u n) (p n) (E101Relative.integrable_eval_of_fst
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hP n)⟩ hF)

end Transfer

section Boxes

/-- Time coordinates are the ordinary Cartesian product `(horizontal, vertical)`;
`volume` on this type is the product of the two Lebesgue measures. -/
def box (r : ℝ) : Set (ℝ × ℝ) := Icc (-r) r ×ˢ Icc (-r) r

theorem measurableSet_box (r : ℝ) : MeasurableSet (box r) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem box_mono : Monotone box := fun _ _ h =>
  prod_mono (Icc_subset_Icc (neg_le_neg h) h) (Icc_subset_Icc (neg_le_neg h) h)

theorem volume_box (r : ℝ) : volume (box r) = ENNReal.ofReal (2 * r) ^ 2 := by
  rw [box, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Icc]
  simp [two_mul, pow_two]

theorem volume_box_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    volume (box r) = ENNReal.ofReal ((2 * r) ^ 2) := by
  rw [volume_box, ENNReal.ofReal_pow (by positivity)]

theorem volume_box_ne_zero {r : ℝ} (hr : 0 < r) : volume (box r) ≠ 0 := by
  rw [volume_box_of_nonneg hr.le, ENNReal.ofReal_ne_zero_iff]; positivity

theorem volume_box_ne_top (r : ℝ) : volume (box r) ≠ ∞ := by rw [volume_box]; finiteness

private theorem vadd_box_subset (g : ℝ × ℝ) (r : ℝ) {D : ℝ} (hx : |g.1| ≤ D) (hy : |g.2| ≤ D) :
    g +ᵥ box r ⊆ box (r + D) := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := mem_vadd_set.mp hw
  obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ : (-r ≤ z.1 ∧ z.1 ≤ r) ∧ (-r ≤ z.2 ∧ z.2 ≤ r) := hz
  obtain ⟨h₅, h₆⟩ := abs_le.mp hx
  obtain ⟨h₇, h₈⟩ := abs_le.mp hy
  change (-(r + D) ≤ g.1 + z.1 ∧ g.1 + z.1 ≤ r + D) ∧ (-(r + D) ≤ g.2 + z.2 ∧ g.2 + z.2 ≤ r + D)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Both boxes contain the inner square and are contained in the outer square.
No omissions of the edges, null-boundary reasoning, or lattice rounding. -/
theorem vadd_box_symmDiff_subset_shell (g : ℝ × ℝ) (r : ℝ) {D : ℝ} (hx : |g.1| ≤ D) (hy : |g.2| ≤ D) :
    (g +ᵥ box r) ∆ box r ⊆ box (r + D) \ box (r - D) := by
  have hD := (abs_nonneg _).trans hx
  have hsub : box (r - D) ⊆ g +ᵥ box r := by
    intro z hz
    apply mem_vadd_set_iff_neg_vadd_mem.mpr
    have h := vadd_box_subset (-g) (r-D) (by simpa using hx) (by simpa using hy)
      (vadd_mem_vadd_set hz)
    simpa only [sub_add_cancel] using h
  intro z hz
  rcases mem_symmDiff.mp hz with ⟨ht, hb⟩ | ⟨hb, ht⟩
  · exact ⟨vadd_box_subset g r hx hy ht, fun hz' => hb (box_mono (by linarith) hz')⟩
  · exact ⟨box_mono (by linarith) hb, fun hz' => ht (hsub hz')⟩

/-- Quantitative Følner bound: area of the shell divided by the box mass is `4D/r`.
It is enough that both coordinates of the fixed displacement have magnitude at most `D`. -/
theorem box_boundary_ratio_le (g : ℝ × ℝ) {D r : ℝ} (hx : |g.1| ≤ D) (hy : |g.2| ≤ D)
    (hr : 0 < r) (hDr : D ≤ r) :
    volume ((g +ᵥ box r) ∆ box r) / volume (box r) ≤ ENNReal.ofReal (4 * D / r) := by
  have hD := (abs_nonneg _).trans hx
  calc
    _ ≤ volume (box (r+D) \ box (r-D)) / volume (box r) :=
      ENNReal.div_le_div_right (measure_mono (vadd_box_symmDiff_subset_shell g r hx hy)) _
    _ = _ := by
      rw [measure_sdiff (box_mono (by linarith)) (measurableSet_box _).nullMeasurableSet (volume_box_ne_top _),
        volume_box_of_nonneg (r := r+D) (by linarith), volume_box_of_nonneg (sub_nonneg.mpr hDr),
        volume_box_of_nonneg hr.le, ← ENNReal.ofReal_sub _ (sq_nonneg _),
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
      ring

/-- Actual Følner property, for every radius family tending to infinity. In
particular `r i = C * R i` is allowed for every fixed `C > 0`. -/
theorem isAddFoelner_box {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop) :
    IsAddFoelner (ℝ × ℝ) volume l (fun i => box (r i)) where
  eventually_measurableSet := .of_forall fun _ => measurableSet_box _
  eventually_meas_ne_zero := (hr.eventually_gt_atTop 0).mono fun _ => volume_box_ne_zero
  eventually_meas_ne_top := .of_forall fun _ => volume_box_ne_top _
  tendsto_meas_vadd_symmDiff g := by
    let D := max |g.1| |g.2|
    have h : Tendsto (fun i => 4 * D / r i) l (𝓝 0) := tendsto_const_nhds.div_atTop hr
    have h' : Tendsto (fun i => ENNReal.ofReal (4 * D / r i)) l (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' (.of_forall fun _ => bot_le)
    filter_upwards [hr.eventually_gt_atTop 0, hr.eventually_ge_atTop D] with i hi hi'
    exact box_boundary_ratio_le g (le_max_left _ _) (le_max_right _ _) hi hi'

/-- The normalized Lebesgue time law on the full square. -/
def boxLaw (r : ℝ) (hr : 0 < r) : ProbabilityMeasure (ℝ × ℝ) :=
  timeLaw volume (box r) (volume_box_ne_zero hr) (volume_box_ne_top r)

/-- Integrable real loads with the explicit Euclidean area normalization. -/
theorem integral_box_average {Z : Type*} [MeasurableSpace Z] {step : (ℝ × ℝ) → Z → Z}
    (hs : Measurable (uncurry step)) (p : ProbabilityMeasure Z) {r : ℝ} (hr : 0 < r) {f : Z → ℝ}
    (hf : Integrable f (average step hs (boxLaw r hr) p : Measure Z)) :
    ∫ z, f z ∂(average step hs (boxLaw r hr) p : Measure Z) =
      ((2*r)^2)⁻¹ * ∫ t in box r, ∫ z, f (step t z) ∂p := by
  simpa only [boxLaw, measureReal_def, volume_box_of_nonneg hr.le, ENNReal.toReal_ofReal (sq_nonneg _)] using
    integral_window hs p (volume_box_ne_zero hr) (volume_box_ne_top r) hf

end Boxes

section BoxCluster

variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
  {step : (ℝ × ℝ) → X × K → X × K} (hs : Measurable (uncurry step))

/-- The projected-action theorem in the plane, with windows `[-C*R n,C*R n]²`.
The *initial* `p n` need not be invariant, independent joinings, or even convergent. -/
theorem exists_box_subseq_invariant
    (hadd : ∀ g t z, step g (step t z) = step (g + t) z)
    (P : ProbabilityMeasure X) (hc : ∀ g, ∀ᵐ x ∂(P : Measure X), Continuous (fun k => step g (x,k)))
    (p : ℕ → ProbabilityMeasure (X × K)) (hp : ∀ n, (p n).map measurable_fst.aemeasurable = P)
    {base : (ℝ × ℝ) → X → X} (hb : ∀ t, MeasurePreserving (base t) (P : Measure X) P)
    (hproj : ∀ t z, (step t z).1 = base t z.1) {C : ℝ} (hC : 0 < C)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hpos : ∀ n, 0 < R n) :
    let q := fun n => average step hs (boxLaw (C * R n) (mul_pos hC (hpos n))) (p n)
    ∃ (μ : ProbabilityMeasure (X × K)) (s : ℕ → ℕ), StrictMono s ∧
      Tendsto (fun n => q (s n)) atTop (𝓝 μ) ∧ μ.map measurable_fst.aemeasurable = P ∧
      ∀ g : ℝ × ℝ, MeasurePreserving (step g) (μ : Measure (X × K)) μ :=
  exists_subseq_invariant hs hadd P hc p (fun n => volume_box_ne_zero (mul_pos hC (hpos n)))
    (fun _ => volume_box_ne_top _) (isAddFoelner_box (hR.const_mul_atTop hC))
    fun n => map_fst_average_of_projects hs _ (hp n) hb hproj

end BoxCluster

section BoxLoad

variable {X K ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [MeasurableSpace K] [BorelSpace K]
  {step : (ℝ × ℝ) → X × K → X × K} {hs : Measurable (uncurry step)}
  {l : Filter ι} [l.NeBot] {p : ι → ProbabilityMeasure (X × K)} {P : ProbabilityMeasure X}
  {μ : ProbabilityMeasure (X × K)} {r : ι → ℝ} {hr : ∀ i, 0 < r i}

/-- Limit of the *actual normalized double integrals* for unbundled, possibly
unbounded loads. A single integrable base envelope suffices. Apply `ge_of_tendsto`
to transfer a uniform positive lower bound to the limit. -/
theorem tendsto_box_load
    (ht : Tendsto (fun i => average step hs (boxLaw (r i) (hr i)) (p i)) l (𝓝 μ))
    (hP : ∀ i, (average step hs (boxLaw (r i) (hr i)) (p i)).map measurable_fst.aemeasurable = P)
    {f : X × K → ℝ} (hf : Measurable f) (hc : ∀ᵐ x ∂(P : Measure X), Continuous (fun k => f (x,k)))
    {b : X → ℝ} (hb : Integrable b (P : Measure X)) (hdom : ∀ᵐ x ∂(P : Measure X), ∀ k, ‖f (x,k)‖ ≤ b x) :
    Tendsto (fun i => ((2*r i)^2)⁻¹ * ∫ t in box (r i), ∫ z, f (step t z) ∂(p i : Measure (X × K)))
      l (𝓝 (∫ z, f z ∂(μ : Measure (X × K)))) := by
  apply (E101Relative.tendsto_integral_of_fiber_continuous ht hP
    (fun k => (hf.comp measurable_prodMk_right).aemeasurable) hc hb hdom).congr
  intro i
  apply integral_box_average hs (p i) (hr i)
  have hm : MeasurePreserving Prod.fst (average step hs (boxLaw (r i) (hr i)) (p i) : Measure (X × K))
      (P : Measure X) := ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure (hP i)⟩
  exact (hm.integrable_comp_of_integrable hb).mono' hf.aestronglyMeasurable
    ((hm.quasiMeasurePreserving.ae hdom).mono fun z hz => hz z.2)

end BoxLoad

end E101Folner
