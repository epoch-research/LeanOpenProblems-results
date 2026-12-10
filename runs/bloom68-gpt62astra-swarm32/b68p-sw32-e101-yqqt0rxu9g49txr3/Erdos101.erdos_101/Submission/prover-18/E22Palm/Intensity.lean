import Submission.E22Palm.EventFrame
import Submission.E22Palm.TimeWindows

/-!
# Slot-by-slot intensity transport from actual counts

All tests below are allowed to have zero mass. First disintegrate a *literal* count over the
parent map in a single ordinary sample, then compare the two vertical fundamental domains.
-/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical

namespace Erdos101.LinePalm
variable {Ω I J : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J]
    [Countable I] [Countable J] [MeasurableSingletonClass I] [MeasurableSingletonClass J]
    {μ : Measure Ω}

/-- Cardinality (possibly infinite) in one fiber of the slot-name map in this sample. -/
def nameCount (edge : Ω × J → I) (S : Set (Ω × J)) (l : Ω × I) : ℝ≥0∞ :=
  ∑' j, if (l.1,j) ∈ S ∧ l.2 = edge (l.1,j) then 1 else 0

omit [MeasurableSingletonClass J] in
theorem measurable_nameCount {edge : Ω × J → I} (he : Measurable edge) {S : Set (Ω × J)}
    (hS : MeasurableSet S) : Measurable (nameCount edge S) := by
  unfold nameCount
  apply Measurable.tsum
  intro j
  have hj : Measurable fun l : Ω × I => (l.1,j) := measurable_fst.prodMk measurable_const
  exact Measurable.ite ((hj hS).inter (measurableSet_eq_fun measurable_snd (he.comp hj)))
    measurable_const measurable_const

/-- Counting Fubini: summing over lines first or events first gives *one* contribution per
actual event in its stated slot, with any Borel event restriction and line restriction. -/
theorem nameCount_disintegrate [SFinite μ] {edge : Ω × J → I} (he : Measurable edge)
    {S : Set (Ω × J)} (hS : MeasurableSet S) {B : Set (Ω × I)} (hB : MeasurableSet B) :
    ∫⁻ l in B, nameCount edge S l ∂μ.prod Measure.count =
      (μ.prod Measure.count) (S ∩ (fun z => (z.1,edge z)) ⁻¹' B) := by
  let V := S ∩ (fun z => (z.1,edge z)) ⁻¹' B
  have hV : MeasurableSet V := hS.inter ((measurable_fst.prodMk he) hB)
  change _ = (μ.prod Measure.count) V
  rw [← lintegral_indicator hB, ← lintegral_indicator_one hV,
    lintegral_prod _ ((measurable_nameCount he hS).indicator hB).aemeasurable,
    lintegral_prod _ (measurable_one.indicator hV).aemeasurable]
  simp only [lintegral_count]
  apply lintegral_congr
  intro ω
  let g (i : I) (j : J) : ℝ≥0∞ := if edge (ω,j) = i then V.indicator 1 (ω,j) else 0
  calc ∑' i, B.indicator (nameCount edge S) (ω,i) = ∑' i, ∑' j, g i j := by
         apply tsum_congr
         intro i
         by_cases hi : (ω,i) ∈ B
         · rw [indicator_of_mem hi]
           apply tsum_congr
           intro j
           by_cases hj : edge (ω,j) = i
           · simp [g, V, hj, hi, indicator_apply]
           · simp [g, hj, Ne.symm hj]
         · rw [indicator_of_notMem hi]
           symm
           apply ENNReal.tsum_eq_zero.mpr
           intro j
           by_cases hj : edge (ω,j) = i <;> simp [g, V, hj, hi, indicator_apply]
       _ = ∑' j, ∑' i, g i j := ENNReal.tsum_comm
       _ = ∑' j, V.indicator 1 (ω,j) := by
         apply tsum_congr
         intro j
         exact tsum_ite_eq' (edge (ω,j)) (fun _ => V.indicator (1 : Ω × J → ℝ≥0∞) (ω,j))

namespace EventFrame
variable [SFinite μ] {A : Observers Ω μ} {Q : Roster A I} {P : Roster A J} (D : EventFrame A Q P)

/-- Read an event from the very same sample as the specified line. -/
abbrev read (p : (Ω × I) × J) : Ω × J := (p.1.1,p.2)

abbrev times : (Ω × I) × J → ℝ := D.t ∘ read

def incident (s : Fin 4) (F : Set (Ω × J)) : Set ((Ω × I) × J) :=
  read ⁻¹' D.kept F ∩ {p | p.1.2 = D.edge s (read p)}

def weights (s : Fin 4) (F : Set (Ω × J)) : (Ω × I) × J → ℝ≥0∞ := (D.incident s F).indicator 1

abbrev cells (s) (F : Set (Ω × J)) := cellCount D.times (D.weights s F)

def count (s : Fin 4) (F : Set (Ω × J)) (l : Ω × I) : ℝ := (D.cells s F 0 l).toReal

theorem measurable_weights (s) {F} (hF : MeasurableSet F) : Measurable (D.weights s F) := by
  have hr : Measurable (read : (Ω × I) × J → Ω × J) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact measurable_one.indicator ((hr (D.measurableSet_kept hF)).inter
    (measurableSet_eq_fun (measurable_snd.comp measurable_fst) ((D.edge_meas s).comp hr)))

theorem measurable_cells (s) {F} (hF : MeasurableSet F) (d) : Measurable (D.cells s F d) :=
  measurable_cellCount (D.t_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (D.measurable_weights s hF) d

theorem measurable_count (s) {F} (hF : MeasurableSet F) : Measurable (D.count s F) :=
  (D.measurable_cells s hF 0).ennreal_toReal

/-- Pointwise interpretation, including infinite or empty ordinary fibers. -/
theorem cells_eq_nameCount (s F d) : D.cells s F d =
    nameCount (D.edge s) (D.kept F ∩ D.t ⁻¹' Ico (d : ℝ) (d+1)) := by
  funext l
  apply tsum_congr
  intro j
  simp only [weights, incident, times, Function.comp_apply, read, indicator_apply,
    mem_inter_iff, mem_preimage, mem_ofPred_eq, Pi.one_apply]
  split_ifs <;> tauto

/-- The exact count in the `d`-th cell translates by `n`. In a dummy event the weight is zero,
so the time readout of that event need not translate. -/
theorem cells_cov (s F d n k l) : D.cells s F d ((labelled A Q).shift n k l) = D.cells s F (n+d) l := by
  rw [D.cells_eq_nameCount, D.cells_eq_nameCount]
  unfold nameCount
  rw [← (P.perm n k l.1).tsum_eq]
  apply tsum_congr
  intro j
  let z := (l.1,j)
  let V := labelled A P
  congr 1
  apply propext
  change (V.shift n k z ∈ D.kept F ∩ _ ∧ Q.perm n k l.1 l.2 = D.edge s (V.shift n k z)) ↔
    (z ∈ D.kept F ∩ _ ∧ l.2 = D.edge s z)
  simp only [mem_inter_iff, mem_preimage, D.kept_shift, V]
  by_cases hz : z ∈ D.kept F
  · have he := D.slot s n k z hz.1
    have ht := D.time n k z hz.1
    simp only [hz, true_and, ht, he, Equiv.apply_eq_iff_eq, z, mem_Ico, Int.cast_add]
    constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h3⟩
  · simp only [hz, false_and]

theorem cells_law (s) {F} (hF : MeasurableSet F) : CellLaw (labelled A Q) (D.cells s F) :=
  ⟨D.measurable_cells s hF, D.cells_cov s F⟩

/-- Localized mass transport with actual event count on the left. Stronger than invariant-B
transport: there is no invariance, absolute continuity, or positivity condition on `B` or `F`. -/
theorem lintegral_cells (s) {F B} (hF : MeasurableSet F) (hB : MeasurableSet B) :
    ∫⁻ l in B, D.cells s F 0 l ∂D.ρ = D.ν (F ∩ D.proj s ⁻¹' B) := by
  rw [ρ, Measure.restrict_restrict hB, Measure.restrict_restrict (hB.inter (measurableSet_strip D.b_meas)),
    D.cells_eq_nameCount]
  simp only [Int.cast_zero, zero_add]
  rw [nameCount_disintegrate (D.edge_meas s) ((D.measurableSet_kept hF).inter (D.t_meas measurableSet_Ico))
    ((hB.inter (measurableSet_strip D.b_meas)).inter D.lines.meas), ← D.change_parent_strip s hF hB]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨hf,ht⟩,⟨hp,hb⟩,_⟩
    have hw := (labelled A Q).wrap_on_strip (b := D.b) (x := D.parent s z) hb
    exact ⟨⟨hf,ht,by simpa only [mem_preimage, proj, hw] using hp⟩,hb⟩
  · rintro ⟨⟨hf,ht,hp⟩,hb⟩
    have hw := (labelled A Q).wrap_on_strip (b := D.b) (x := D.parent s z) hb
    exact ⟨⟨hf,ht⟩,⟨by simpa only [mem_preimage, proj, hw] using hp,hb⟩,D.parent_active s z hf.1⟩

theorem lintegral_cells_finite (hunit : D.ν univ ≠ ∞) (s) {F} (hF : MeasurableSet F) :
    ∫⁻ l, D.cells s F 0 l ∂D.ρ ≠ ∞ := by
  have H := D.lintegral_cells s hF MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  exact H ▸ ne_top_of_le_ne_top hunit (measure_mono (subset_univ _))

theorem integrable_count (hunit : D.ν univ ≠ ∞) (s) {F} (hF : MeasurableSet F) :
    Integrable (D.count s F) D.ρ :=
  integrable_toReal_of_lintegral_ne_top (D.measurable_cells s hF 0).aemeasurable
    (D.lintegral_cells_finite hunit s hF)

/-- Exact real set integral, even if `ν F = 0`. Finiteness follows from the single physical
unit-cell first moment; there is no division by event intensity. -/
theorem integral_count (hunit : D.ν univ ≠ ∞) (s) {F B} (hF : MeasurableSet F) (hB : MeasurableSet B) :
    ∫ l in B, D.count s F l ∂D.ρ = D.ν.real (F ∩ D.proj s ⁻¹' B) := by
  have hm := D.measurable_cells s hF 0
  have hf := ae_lt_top hm (D.lintegral_cells_finite hunit s hF)
  simp only [count]
  rw [integral_toReal hm.aemeasurable (ae_restrict_of_ae hf), D.lintegral_cells s hF hB, measureReal_def]

end EventFrame
end Erdos101.LinePalm
