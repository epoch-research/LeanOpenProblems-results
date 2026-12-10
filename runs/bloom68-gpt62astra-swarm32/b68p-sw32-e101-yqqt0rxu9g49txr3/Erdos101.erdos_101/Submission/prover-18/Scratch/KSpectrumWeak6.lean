import Submission.Scratch.KRoster6
import Submission.Scratch.SlabWeak6

/-!
# Weak convergence of the closed-window empirical spectrum of the actual roster

Every term in `windowEmpirical` is a Dirac at a rescaled *named* record. Thus names
with identical records still contribute with multiplicity. The supplied `Finset` can
be the process's own window, or `windowNames` constructed from local finiteness.
The endpoint argument uses only vertical stationarity: a countable family of Borel
real-valued reads has some deterministic common non-atom, which can be translated
to any prescribed height for the active counting kernel.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Erdos101.KRoster.Rows
open StripErgodic SlabWeak

variable {Ω A : Type*}

/-- Keep the tag and project the intercept continuously onto the compact unit window. -/
def windowClamp (p : A × ℝ) : A × Icc (-1 : ℝ) 1 :=
  (p.1, projIcc (-1) 1 (by norm_num) p.2)

@[fun_prop] theorem continuous_windowClamp [TopologicalSpace A] : Continuous (windowClamp (A := A)) :=
  continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)

@[fun_prop] theorem measurable_windowClamp [MeasurableSpace A] : Measurable (windowClamp (A := A)) :=
  measurable_fst.prodMk (continuous_projIcc.measurable.comp measurable_snd)

variable [MeasurableSpace Ω] [MeasurableSpace A] (R : Rows Ω A)

/-- The canonical closed window; indices, not record values, form the finite set. -/
def windowNames (hl : R.LocFinite) (n : ℕ) (x : Ω) : Finset ℕ := (hl x n).toFinset

@[simp] theorem mem_windowNames (hl : R.LocFinite) (n : ℕ) (x : Ω) (i : ℕ) :
    i ∈ R.windowNames hl n x ↔ R.active x i ∧ |R.b x i| ≤ (n : ℝ) := Set.Finite.mem_toFinset _

/-- Exact empirical measure for the finite window `W n x`. The normalizing scalar
is the inverse in `ℝ≥0` (in particular it is **zero**, not `∞`, when `n = 0`). -/
def windowEmpirical (W : ℕ → Ω → Finset ℕ) (n : ℕ) (x : Ω) : FiniteMeasure (A × ℝ) :=
  ⟨(n : ℝ≥0)⁻¹ • ∑ i ∈ W n x, Measure.dirac (R.tag x i, R.b x i / (n : ℝ)), inferInstance⟩

@[simp] theorem windowEmpirical_zero (W : ℕ → Ω → Finset ℕ) (x : Ω) :
    R.windowEmpirical W 0 x = 0 := by
  apply FiniteMeasure.toMeasure_injective
  simp [windowEmpirical]

theorem coe_windowEmpirical (W : ℕ → Ω → Finset ℕ) (n : ℕ) (x : Ω) :
    (R.windowEmpirical W n x : Measure (A × ℝ)) =
      (n : ℝ≥0)⁻¹ • ∑ i ∈ W n x, Measure.dirac (R.tag x i, R.b x i / (n : ℝ)) := rfl

/-- The same finite Dirac sum, now taking values in the compact tag/offset space. -/
def clampedWindowEmpirical (W : ℕ → Ω → Finset ℕ) (n : ℕ) (x : Ω) :
    FiniteMeasure (A × Icc (-1 : ℝ) 1) :=
  ⟨(n : ℝ≥0)⁻¹ • ∑ i ∈ W n x, Measure.dirac (windowClamp (R.tag x i, R.b x i / (n : ℝ))),
    inferInstance⟩

@[simp] theorem clampedWindowEmpirical_zero (W : ℕ → Ω → Finset ℕ) (x : Ω) :
    R.clampedWindowEmpirical W 0 x = 0 := by
  apply FiniteMeasure.toMeasure_injective
  simp [clampedWindowEmpirical]

theorem coe_clampedWindowEmpirical (W : ℕ → Ω → Finset ℕ) (n : ℕ) (x : Ω) :
    (R.clampedWindowEmpirical W n x : Measure (A × Icc (-1 : ℝ) 1)) =
      (n : ℝ≥0)⁻¹ • ∑ i ∈ W n x, Measure.dirac (windowClamp (R.tag x i, R.b x i / (n : ℝ))) := rfl

theorem map_windowEmpirical_clamp (W : ℕ → Ω → Finset ℕ) (n : ℕ) (x : Ω) :
    (R.windowEmpirical W n x).map windowClamp = R.clampedWindowEmpirical W n x := by
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, R.coe_windowEmpirical, Measure.map_smul,
    Measure.map_finset_sum measurable_windowClamp.aemeasurable]
  simp only [Measure.map_dirac' measurable_windowClamp]
  rfl

/-- Clamping does not move any atom from the specified window, even at `n = 0`. -/
theorem map_clampedWindowEmpirical (W : ℕ → Ω → Finset ℕ) (n : ℕ) (x : Ω)
    (hW : ∀ i ∈ W n x, |R.b x i| ≤ (n : ℝ)) :
    (R.clampedWindowEmpirical W n x).map (fun p ↦ (p.1, (p.2 : ℝ))) = R.windowEmpirical W n x := by
  have hm : Measurable (fun p : A × Icc (-1 : ℝ) 1 ↦ (p.1, (p.2 : ℝ))) := by fun_prop
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, R.coe_windowEmpirical, R.coe_clampedWindowEmpirical,
    Measure.map_smul, Measure.map_finset_sum hm.aemeasurable]
  simp only [Measure.map_dirac' hm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hp : R.b x i / (n : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div, Nat.abs_cast]
    exact div_le_one_of_le₀ (hW i hi) (Nat.cast_nonneg n)
  simp [windowClamp, projIcc_of_mem (by norm_num) hp]

/-- Restricting the kernel to a finite window literally gives a finite sum, with
no injectivity of the record map and no measurability assumption on the enumerator. -/
theorem restrict_kernel_eq_finset (x : Ω) {S : Set (A × ℝ)} (hS : MeasurableSet S)
    (w : Finset ℕ) (hw : ∀ i, i ∈ w ↔ R.active x i ∧ R.read x i ∈ S) :
    (R.REAL_KERNEL x).restrict S = ∑ i ∈ w, Measure.dirac (R.read x i) := by
  classical
  ext T hT
  rw [Measure.restrict_apply hT, R.kernel_apply_count x (hT.inter hS)]
  have hids : R.ids x (T ∩ S) = ↑(w.filter (fun i ↦ R.read x i ∈ T)) := by
    ext i; simp [ids, hw, and_comm, and_left_comm, and_assoc]
  rw [hids, Measure.count_apply_finset, Measure.finsetSum_apply]
  simp [Measure.dirac_apply' _ hT, Set.indicator]

private theorem kernel_horizontal_zero_iff (x : Ω) (d : ℝ) :
    R.REAL_KERNEL x (univ ×ˢ {d}) = 0 ↔ ∀ i, R.active x i → R.b x i ≠ d := by
  rw [R.kernel_apply_count x (MeasurableSet.univ.prod (measurableSet_singleton d)),
    Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
  simp [ids, read]

section Boundaries
variable [AddAction Plane Ω] {P : Measure Ω} [SFinite P] [VAddInvariantMeasure Plane Ω P]
  {m : A → ℝ} (H : Law P R.REAL_KERNEL m)

include H

/-- No active line has a prescribed intercept, almost surely. There is no independence
or diffuseness assumption on the individual reads (especially the inactive reads). -/
theorem ae_active_ne_height (d : ℝ) : ∀ᵐ x ∂P, ∀ i, R.active x i → R.b x i ≠ d := by
  classical
  let B (i : ℕ) := {t : ℝ | 0 < P {x | R.b x i = t}}
  have hB : (⋃ i, B i).Countable := countable_iUnion fun i ↦
    Measure.countable_meas_level_set_pos (R.b_meas i)
  obtain ⟨c, hc⟩ := (ne_univ_iff_exists_notMem _).mp
    (show (⋃ i, B i) ≠ univ from fun h ↦ not_countable_univ (h ▸ hB))
  have hfree : ∀ᵐ x ∂P, ∀ i, R.b x i ≠ c := by
    apply ae_all_iff.mpr
    intro i
    have hi : ¬ 0 < P {x | R.b x i = c} := fun h ↦ hc (mem_iUnion.mpr ⟨i, h⟩)
    simpa only [ae_iff, ne_eq, not_not] using (not_lt.mp hi).antisymm zero_le
  let z : Plane := (0, d - c)
  filter_upwards [H.cov z, (tendsto_vadd_ae P z).eventually hfree] with x hx hcx
  have hz := (R.kernel_horizontal_zero_iff (z +ᵥ x) c).mpr (fun i _ ↦ hcx i)
  have hpre : recenter m z ⁻¹' (univ ×ˢ {c}) = univ ×ˢ {d} := by
    ext p
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_singleton_iff,
      recenter, z, mul_zero, add_zero]
    constructor <;> intro h <;> linarith
  rwa [hx, Measure.map_apply (measurable_recenter H.meas z)
    (MeasurableSet.univ.prod (measurableSet_singleton c)), hpre, R.kernel_horizontal_zero_iff] at hz

/-- One event handles both endpoints of all integer windows. -/
theorem ae_active_ne_int : ∀ᵐ x ∂P, ∀ j : ℤ, ∀ i, R.active x i → R.b x i ≠ (j : ℝ) :=
  ae_all_iff.mpr fun j ↦ R.ae_active_ne_height H j

end Boundaries

section Targets
variable [AddAction Plane Ω] {P : Measure Ω} {m : A → ℝ}

/-- The deterministic product target on the original (unclamped) space, bundled as a
finite measure. Neither normalization to a probability nor nonzero intensity is needed. -/
def windowSpectrum (H : Law P R.REAL_KERNEL m) : FiniteMeasure (A × ℝ) := by
  letI : IsFiniteMeasure (R.spectrum P) := H.finite_angular
  exact ⟨(R.spectrum P).prod (volume.restrict (Icc (-1 : ℝ) 1)), inferInstance⟩

@[simp] theorem coe_windowSpectrum (H : Law P R.REAL_KERNEL m) :
    (R.windowSpectrum H : Measure (A × ℝ)) = (R.spectrum P).prod (volume.restrict (Icc (-1 : ℝ) 1)) := rfl

/-- The compact-space target is the continuous image of the closed-window product. -/
def clampedWindowSpectrum (H : Law P R.REAL_KERNEL m) : FiniteMeasure (A × Icc (-1 : ℝ) 1) :=
  (R.windowSpectrum H).map windowClamp

@[simp] theorem map_clampedWindowSpectrum (H : Law P R.REAL_KERNEL m) :
    (R.clampedWindowSpectrum H).map (fun p ↦ (p.1, (p.2 : ℝ))) = R.windowSpectrum H := by
  have hm : Measurable (fun p : A × Icc (-1 : ℝ) 1 ↦ (p.1, (p.2 : ℝ))) := by fun_prop
  have hmem : ∀ᵐ p ∂(R.windowSpectrum H : Measure (A × ℝ)), p.2 ∈ Icc (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  apply FiniteMeasure.toMeasure_injective
  rw [clampedWindowSpectrum, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
    Measure.map_map hm measurable_windowClamp]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hmem] with p hp
  exact Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem (by norm_num) hp))

/-- Pushing the compact target forward by subtype coercion gives exactly the claimed product. -/
theorem map_coe_clampedWindowSpectrum (H : Law P R.REAL_KERNEL m) :
    (R.clampedWindowSpectrum H : Measure (A × Icc (-1 : ℝ) 1)).map (fun p ↦ (p.1, (p.2 : ℝ))) =
      (R.spectrum P).prod (volume.restrict (Icc (-1 : ℝ) 1)) :=
  congrArg FiniteMeasure.toMeasure (R.map_clampedWindowSpectrum H)

end Targets

section Limit
variable [MetricSpace A] [CompactSpace A] [BorelSpace A]

private theorem clip_rescale_eq_windowEmpirical
    (W : ℕ → Ω → Finset ℕ) (hW : ∀ n x i, i ∈ W n x ↔ R.active x i ∧ |R.b x i| ≤ (n : ℝ))
    (n : ℕ) (x : Ω) [IsFiniteMeasureOnCompacts (R.REAL_KERNEL x)]
    (hb : ∀ i, R.active x i → R.b x i ≠ (n : ℝ)) :
    clip (rescale (R.REAL_KERNEL x) n) (-1) 1 = R.windowEmpirical W n x := by
  apply FiniteMeasure.toMeasure_injective
  rw [coe_clip, rescale, R.coe_windowEmpirical]
  by_cases hn : n = 0
  · simp [hn]
  have hpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let f : A × ℝ → A × ℝ := fun p ↦ (p.1, p.2 / (n : ℝ))
  let S := (univ : Set A) ×ˢ Ico (-1 : ℝ) 1
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.div_const _)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ico
  have hw : ∀ i, i ∈ W n x ↔ R.active x i ∧ R.read x i ∈ f ⁻¹' S := by
    intro i
    rw [hW]
    refine and_congr_right fun hi ↦ ?_
    simp [S, f, read, abs_le, le_div_iff₀ hpos, div_lt_iff₀ hpos, lt_iff_le_and_ne, hb i hi]
  change ((n : ℝ≥0)⁻¹ • (R.REAL_KERNEL x).map f).restrict S = _
  rw [Measure.restrict_smul, Measure.restrict_map hf hS,
    R.restrict_kernel_eq_finset x (hf hS) (W n x) hw, Measure.map_finset_sum hf.aemeasurable]
  simp only [Measure.map_dirac' hf]
  rfl

variable [AddAction Plane Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableConstVAdd Plane Ω]
  [ErgodicVAdd Plane Ω P] {m : A → ℝ}

/-- Weak convergence as finite measures, not separate conull events for test functions.
`W` is any exact list of the closed-window names, with no order or measurability input. -/
theorem ae_tendsto_windowEmpirical (hl : R.LocFinite) (H : Law P R.REAL_KERNEL m)
    (W : ℕ → Ω → Finset ℕ) (hW : ∀ n x i, i ∈ W n x ↔ R.active x i ∧ |R.b x i| ≤ (n : ℝ)) :
    ∀ᵐ x ∂P, Tendsto (fun n ↦ R.windowEmpirical W n x) atTop (𝓝 (R.windowSpectrum H)) := by
  have : IsFiniteMeasure (R.spectrum P) := H.finite_angular
  have : ∀ x, IsLocallyFiniteMeasure (R.REAL_KERNEL x) := R.locallyFinite_kernel hl
  have hclip := ae_tendsto_rescaled_clip P (fun x ↦ R.REAL_KERNEL x) (R.spectrum P)
    (fun _ hU a b hab ↦ (H.ae_rect_rate hU).mono fun _ hx ↦ hx a b (Rat.cast_le.2 hab.le))
  have ht : clip ((R.spectrum P).prod volume) (-1) 1 = R.windowSpectrum H := by
    apply FiniteMeasure.toMeasure_injective
    rw [coe_clip_prod, coe_windowSpectrum, restrict_Ico_eq_restrict_Icc]
  filter_upwards [hclip, R.ae_active_ne_int H] with x hx hb
  rw [← ht]
  exact (hx (-1) 1).congr fun n ↦ R.clip_rescale_eq_windowEmpirical W hW n x
    (by simpa only [Int.cast_natCast] using hb (n : ℤ))

/-- Weak convergence of the explicit clamped finite sums on the compact space. -/
theorem ae_tendsto_clampedWindowEmpirical (hl : R.LocFinite) (H : Law P R.REAL_KERNEL m)
    (W : ℕ → Ω → Finset ℕ) (hW : ∀ n x i, i ∈ W n x ↔ R.active x i ∧ |R.b x i| ≤ (n : ℝ)) :
    ∀ᵐ x ∂P, Tendsto (fun n ↦ R.clampedWindowEmpirical W n x) atTop (𝓝 (R.clampedWindowSpectrum H)) := by
  filter_upwards [R.ae_tendsto_windowEmpirical hl H W hW] with x hx
  simpa only [map_windowEmpirical_clamp, clampedWindowSpectrum] using
    FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx continuous_windowClamp

/-- The same sample event works for both spaces and **every** sequence of natural scales
escaping to infinity. The sequence need not be monotone or chosen in advance. -/
theorem ae_tendsto_windowEmpirical_comp (hl : R.LocFinite) (H : Law P R.REAL_KERNEL m)
    (W : ℕ → Ω → Finset ℕ) (hW : ∀ n x i, i ∈ W n x ↔ R.active x i ∧ |R.b x i| ≤ (n : ℝ)) :
    ∀ᵐ x ∂P, ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun j ↦ R.windowEmpirical W (k j) x) atTop (𝓝 (R.windowSpectrum H)) ∧
      Tendsto (fun j ↦ R.clampedWindowEmpirical W (k j) x) atTop (𝓝 (R.clampedWindowSpectrum H)) := by
  filter_upwards [R.ae_tendsto_windowEmpirical hl H W hW, R.ae_tendsto_clampedWindowEmpirical hl H W hW]
    with x hx hc k hk
  exact ⟨hx.comp hk, hc.comp hk⟩

end Limit
end Erdos101.KRoster.Rows
