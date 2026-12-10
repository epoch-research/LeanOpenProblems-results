import Submission.OrbitCount104
import Submission.CorePeel104
import Mathlib.Topology.Instances.Int
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bilateral mark clocks and regular origins

The probability need not be ergodic or normalized. Large individual jumps
are allowed: rather than bounding short increments by the time difference,
we allow an additive buffer `T` that is finite a.e. and common to a finite
family of clocks. The integral of any integrable weight at origins outside
these regularity events tends to zero as `T` increases.
-/

namespace Erdos104.MarkClock

open MeasureTheory MeasurableSpace Set Filter Topology
open Work5.Pointwise104
open scoped MeasureTheory

variable {α ι : Type*} [MeasurableSpace α]

/-- Track slope, using the canonical everywhere-defined invariant version. -/
noncomputable def slope (μ : Measure α) (e : α ≃ᵐ α) (φ : α → ℝ) : α → ℝ :=
  μ[φ | invariants e]

lemma slope_measurable (μ : Measure α) (e : α ≃ᵐ α) (φ : α → ℝ) :
    Measurable (slope μ e φ) :=
  (stronglyMeasurable_condExp.measurable : Measurable[invariants e] (slope μ e φ)).mono
    (invariants_le e) le_rfl

lemma slope_apply_next (μ : Measure α) (e : α ≃ᵐ α) (φ : α → ℝ) (x : α) :
    slope μ e φ (e x) = slope μ e φ x :=
  congrFun (comp_eq_of_measurable_invariants
    (stronglyMeasurable_condExp.measurable : Measurable[invariants e] (slope μ e φ))) x

lemma slope_apply_zpow (μ : Measure α) (e : α ≃ᵐ α) (φ : α → ℝ) (k : ℤ) (x : α) :
    slope μ e φ ((e.toEquiv ^ k) x) = slope μ e φ x := by
  have hp : Function.Periodic (fun j : ℤ ↦ slope μ e φ ((e.toEquiv ^ j) x)) 1 := fun j => by
    dsimp only
    rw [add_comm j, zpow_add, Equiv.Perm.mul_apply, zpow_one]
    exact slope_apply_next μ e φ _
  simpa using hp.int_mul_eq k

lemma measurable_sum (e : α ≃ᵐ α) {φ : α → ℝ} (hφ : Measurable φ) (k : ℤ) :
    Measurable (signedBirkhoffSum e.toEquiv φ k) := by
  cases k with
  | ofNat n =>
    change Measurable (fun x : α => ∑ j ∈ Finset.range n, φ (e^[j] x))
    exact Finset.measurable_sum _ fun j _ => hφ.comp (e.measurable.iterate j)
  | negSucc n =>
    change Measurable (fun x : α => -(∑ j ∈ Finset.range (n+1), φ (e.symm^[j] (e.symm x))))
    exact (Finset.measurable_sum _ fun j _ => hφ.comp ((e.symm.measurable.iterate j).comp e.symm.measurable)).neg

/-- All signed rank/frequency errors at this origin obey a common affine bound. -/
def regularSet (μ : Measure α) (e : α ≃ᵐ α) (φ : ι → α → ℝ) (ε : ℝ) (T : ℕ) : Set α :=
  {x | ∀ i k, |signedBirkhoffSum e.toEquiv (φ i) k x - (k : ℝ) * slope μ e (φ i) x|
    ≤ ε * |(k : ℝ)| + T}

lemma regularSet_measurable [Countable ι] (μ : Measure α) (e : α ≃ᵐ α) (φ : ι → α → ℝ)
    (hφ : ∀ i, Measurable (φ i)) (ε : ℝ) (T : ℕ) :
    MeasurableSet (regularSet μ e φ ε T) := by
  simp only [regularSet, ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun k => measurableSet_le ?_ measurable_const
  exact continuous_abs.measurable.comp ((measurable_sum e (hφ i) k).sub ((slope_measurable μ e _).const_mul _))

lemma regularSet_mono (μ : Measure α) (e : α ≃ᵐ α) (φ : ι → α → ℝ) (ε : ℝ) :
    Monotone (regularSet μ e φ ε) := fun _ _ h _ hx i k =>
  (hx i k).trans (add_le_add_right (by exact_mod_cast h) _)

/-- A deterministic two-ended slope gives a finite additive error buffer. -/
lemma exists_buffer {A : ℤ → ℝ} {v ε : ℝ} (hε : 0 < ε)
    (h1 : Tendsto (fun k : ℤ => A k / k) atTop (𝓝 v))
    (h2 : Tendsto (fun k : ℤ => A k / k) atBot (𝓝 v)) :
    ∃ T : ℕ, ∀ k : ℤ, |A k - (k : ℝ) * v| ≤ ε * |(k : ℝ)| + T := by
  classical
  have hlim : Tendsto (fun k : ℤ => A k / k) cofinite (𝓝 v) := Int.cofinite_eq ▸ h2.sup h1
  have hev : ∀ᶠ k : ℤ in cofinite, |A k - (k : ℝ) * v| ≤ ε * |(k : ℝ)| := by
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε, eventually_cofinite_ne 0] with k hk h0
    have h0' : (k : ℝ) ≠ 0 := by exact_mod_cast h0
    have hmul : (A k / k - v) * (k : ℝ) = A k - (k : ℝ) * v := by
      rw [sub_mul, div_mul_cancel₀ _ h0', mul_comm v]
    rw [← hmul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((Real.dist_eq _ _ ▸ hk).le) (abs_nonneg _)
  let B := {k : ℤ | ¬ |A k - (k : ℝ) * v| ≤ ε * |(k : ℝ)|}
  have hB : B.Finite := mem_cofinite.mp hev
  obtain ⟨C,hC⟩ := (hB.image (fun k => |A k - (k : ℝ) * v|)).bddAbove
  obtain ⟨T,hT⟩ := exists_nat_ge C
  refine ⟨T,fun k => ?_⟩
  by_cases h : k ∈ B
  · have hh := (hC (mem_image_of_mem _ h)).trans hT
    linarith [mul_nonneg hε.le (abs_nonneg (k:ℝ))]
  · exact (not_not.mp h).trans (le_add_of_nonneg_right (Nat.cast_nonneg T))

/-- Every root eventually obeys the affine error bounds, outside one null set.
`[Finite ι]` is essential for a *common* buffer at a fixed precision. -/
lemma ae_exists_regular [Finite ι] (μ : Measure α) [IsFiniteMeasure μ]
    (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ) (φ : ι → α → ℝ)
    (hφ : ∀ i, Integrable (φ i) μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂μ, ∃ T, x ∈ regularSet μ e φ ε T := by
  classical
  let _ := Fintype.ofFinite ι
  have hs := ae_all_iff.mpr (fun i => signedBirkhoffSum_slopes μ e he (hφ i))
  filter_upwards [hs] with x hx
  choose T hT using (fun i => exists_buffer hε (hx i).1 (hx i).2)
  refine ⟨∑ i, T i, fun i k => (hT i k).trans ?_⟩
  gcongr
  exact Finset.single_le_sum (f := T) (fun j _ => Nat.zero_le (T j)) (Finset.mem_univ i)

/-- An arbitrary integrable origin weight has vanishing mass at irregular sites,
with no second moment, truncation rate, or conditional uniform integrability. -/
theorem integral_bad_tendsto_zero [Finite ι] (μ : Measure α) [IsFiniteMeasure μ]
    (e : α ≃ᵐ α) (he : MeasurePreserving e μ μ)
    (φ : ι → α → ℝ) (hm : ∀ i, Measurable (φ i)) (hφ : ∀ i, Integrable (φ i) μ)
    {ε : ℝ} (hε : 0 < ε) {w : α → ℝ} (hw : Integrable w μ) :
    Tendsto (fun T => ∫ x in (regularSet μ e φ ε T)ᶜ, w x ∂μ) atTop (𝓝 0) := by
  have hlim := tendsto_setIntegral_of_antitone
    (fun T => (regularSet_measurable μ e φ hm ε T).compl)
    (fun i j hij => compl_subset_compl.mpr (regularSet_mono μ e φ ε hij))
    ⟨(0:ℕ), hw.integrableOn⟩
  suffices hz : μ (⋂ T, (regularSet μ e φ ε T)ᶜ) = 0 by simpa [Measure.restrict_eq_zero.mpr hz] using hlim
  apply compl_mem_ae_iff.mp
  change ∀ᵐ x ∂μ, x ∉ ⋂ T, (regularSet μ e φ ε T)ᶜ
  filter_upwards [ae_exists_regular μ e he φ hφ hε] with x hx
  simpa using hx

/-- A stationary positive core of marked triples. Count increases along *original*
mark steps, including steps whose marks were thinned away. -/
structure Core (μ : Measure α) (e : α ≃ᵐ α) (U : Set α) (rot : α → α) where
  threshold : ℝ
  threshold_pos : 0 < threshold
  kept : Set α
  kept_invariant : MeasurableSet[invariants e] kept
  marked : Set α
  marked_def : marked = CorePeel.marks3 U rot kept
  marked_meas : MeasurableSet marked
  marked_pos : 0 < μ.real marked
  rotate_marked : ∀ x ∈ marked, rot x ∈ marked
  frequency_lower : ∀ᵐ x ∂μ, x ∈ kept → threshold ≤ slope μ e (marked.indicator 1) x

/-- Peel the core at any sufficiently small *strictly positive* threshold. -/
theorem exists_core_at {μ : Measure α} [IsFiniteMeasure μ] (e : α ≃ᵐ α) {U : Set α}
    {rot : α → α} (hU : MeasurableSet U) (hr : MeasurePreserving rot μ μ)
    (hstable : ∀ x ∈ U, rot x ∈ U) (horder : ∀ x ∈ U, rot (rot (rot x)) = x)
    {κ : ℝ} (hk : 0 < κ) (hpos : 3 * κ * μ.real univ < μ.real U) :
    ∃ C : Core μ e U rot, C.threshold = κ := by
  obtain ⟨H,hH,hs,hf⟩ := CorePeel.exists_core3 hU hr hstable horder e κ hk.le
  let M := CorePeel.marks3 U rot H
  have hM := CorePeel.marks3_measurable hU ((invariants_le e) H hH) hr.measurable
  exact ⟨⟨κ,hk,H,hH,M,rfl,hM,lt_of_lt_of_le (sub_pos.mpr hpos) hs,
    fun _ hm => CorePeel.marks3_next hstable horder hm,hf⟩,rfl⟩

/-- Positive intensity alone allows choosing a threshold and a positive-frequency core. -/
theorem nonempty_core {μ : Measure α} [IsFiniteMeasure μ] (e : α ≃ᵐ α) {U : Set α}
    {rot : α → α} (hU : MeasurableSet U) (hplus : 0 < μ.real U) (hr : MeasurePreserving rot μ μ)
    (hstable : ∀ x ∈ U, rot x ∈ U) (horder : ∀ x ∈ U, rot (rot (rot x)) = x) :
    Nonempty (Core μ e U rot) := by
  have htotal : 0 < μ.real (univ : Set α) := lt_of_lt_of_le hplus (measureReal_mono (subset_univ _))
  have h3 : 0 < 6 * μ.real (univ : Set α) := mul_pos (by norm_num) htotal
  let κ := μ.real U / (6 * μ.real univ)
  have hk : 0 < κ := div_pos hplus h3
  have hpos : 3 * κ * μ.real univ < μ.real U := by
    dsimp [κ]
    field_simp
    nlinarith [mul_pos hplus htotal]
  obtain ⟨C,_⟩ := exists_core_at e hU hr hstable horder hk hpos
  exact ⟨C⟩

/-- Atlas of clocks for a core: `none` is its signed retained mark count, `some i`
its i-th original observable (e.g. signed successor displacement). -/
noncomputable def clocks {μ : Measure α} {e : α ≃ᵐ α} {U : Set α} {rot : α → α}
    (C : Core μ e U rot) (φ : ι → α → ℝ) : Option ι → α → ℝ
  | none => C.marked.indicator 1
  | some i => φ i

theorem Core.integral_bad_tendsto_zero [Finite ι] {μ : Measure α} [IsFiniteMeasure μ]
    {e : α ≃ᵐ α} {U : Set α} {rot : α → α} (C : Core μ e U rot) (he : MeasurePreserving e μ μ)
    (φ : ι → α → ℝ) (hm : ∀ i, Measurable (φ i)) (hi : ∀ i, Integrable (φ i) μ)
    {ε : ℝ} (hε : 0 < ε) {w : α → ℝ} (hw : Integrable w μ) :
    Tendsto (fun T => ∫ x in (regularSet μ e (clocks C φ) ε T)ᶜ, w x ∂μ) atTop (𝓝 0) := by
  apply MarkClock.integral_bad_tendsto_zero μ e he _ _ _ hε hw
  · exact fun | none => measurable_one.indicator C.marked_meas | some i => hm i
  · exact fun | none => (integrable_const (1:ℝ)).indicator C.marked_meas | some i => hi i

end Erdos104.MarkClock
