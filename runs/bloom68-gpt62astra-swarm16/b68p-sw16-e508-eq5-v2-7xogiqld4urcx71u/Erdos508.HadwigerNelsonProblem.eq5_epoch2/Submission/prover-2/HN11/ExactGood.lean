import Submission.HN11.Connectivity
import Submission.HN11.Overlap
import Submission.HN11.AngleCone

namespace HN11
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

noncomputable abbrev angleMeasure : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
noncomputable abbrev diskMeasure : Measure ℂ := volume.restrict (closedBall 0 1)

/-- An almost-everywhere positive projection-overlap edge. -/
def GoodPair (f g : ℂ → ℝ) : Prop := ∀ᵐ θ ∂angleMeasure, 0 < score f g θ

/-- A non-edge in the exact-good overlap graph forbids a positive-area cone of differences. -/
theorem badCone_of_not_good {f g : ℂ → ℝ} (hf : DiskFn f) (hg : DiskFn g)
    (h : ¬ GoodPair f g) : BadCone {z | 0 < f z} {z | 0 < g z} := by
  let E := {θ | ¬ 0 < score f g θ}
  have he : MeasurableSet E := (measurableSet_lt measurable_const (measurable_score hf.meas hg.meas)).compl
  have hE : angleMeasure E ≠ 0 := fun h0 => h (ae_iff.2 h0)
  rw [angleMeasure, Measure.restrict_apply he] at hE
  refine badCone_of_angles he hE ?_
  intro θ hθ a ha b hb t _ hab
  exact hθ.1 (score_pos_of_core_pair hf hg ha hb hab)

noncomputable abbrev rawMass (f : ℂ → ℝ) := ∫ z, f z ∂diskMeasure

/-- Exact good-pair graph on positive-mass hues. The mass used here is the
unnormalized disk integral; scalar normalization by `1 / π` does not affect positivity. -/
def goodOnActive {ι : Type*} (f : ι → ℂ → ℝ) : SimpleGraph {i : ι // 0 < rawMass (f i)} where
  Adj a b := a ≠ b ∧ GoodPair (f a.val) (f b.val)
  symm := by
    constructor
    intro a b hab
    refine ⟨hab.1.symm,?_⟩
    have he : score (f a.val) (f b.val) = score (f b.val) (f a.val) := by funext θ; simp [score,mul_comm]
    rw [GoodPair,← he]; exact hab.2
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Almost all interior points are covered by positive-density cores of positive-mass hues
and hence their closed supports cover the open disk. -/
theorem goodOnActive_preconnected {ι : Type*} [Fintype ι] (f : ι → ℂ → ℝ) (hf : ∀ i, DiskFn (f i))
    (ht : ∀ᵐ z ∂diskMeasure, ∑ i, f i z = 1) : (goodOnActive f).Preconnected := by
  classical
  let B := closedBall (0:ℂ) 1
  let U := ball (0:ℂ) 1
  let A (i : ι) := {z | 0 < f i z}
  let P := {i : ι // 0 < rawMass (f i)}
  have hA (i : ι) : MeasurableSet (A i) := measurableSet_lt measurable_const (hf i).meas
  have hB : MeasurableSet B := measurableSet_closedBall
  have hiB : IsFiniteMeasure diskMeasure := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hInt (i : ι) : Integrable (f i) diskMeasure := Integrable.of_bound (hf i).meas.aestronglyMeasurable 1 <|
    ae_of_all _ fun z => (abs_of_nonneg ((hf i).range' z).1).trans_le ((hf i).range' z).2
  have hmass (i : ι) : 0 < rawMass (f i) ↔ 0 < diskMeasure (A i) := by
    rw [rawMass,integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun z => ((hf i).range' z).1) (hInt i)]
    have heq : Function.support (f i) = A i := by
      ext z
      exact ⟨fun h => lt_of_le_of_ne ((hf i).range' z).1 (Ne.symm h), fun hp => (show 0 < f i z from hp).ne'⟩
    rw [heq]
  have hActiveAe (i : ι) : ∀ᵐ z ∂diskMeasure, z ∈ A i → 0 < rawMass (f i) := by
    by_cases hi : 0 < rawMass (f i)
    · exact ae_of_all _ fun _ _ => hi
    have hzero := nonpos_iff_eq_zero.mp (not_lt.mp (mt (hmass i).mpr hi))
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with z hz hzA using (hz hzA).elim
  have hAll : ∀ᵐ z ∂diskMeasure, z ∈ ⋃ i : P, core (A i.val) := by
    filter_upwards [ht, ae_all_iff.2 hActiveAe,
      (ae_restrict_le (s := B) (μ := volume)) (eventually_all.2 (fun i => core_ae (hA i)))] with z hz hAc hC
    obtain ⟨i,hi⟩ : ∃ i, 0 < f i z := by
      obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.trans_ne one_ne_zero)
      exact ⟨i,lt_of_le_of_ne ((hf i).range' z).1 hi.symm⟩
    exact mem_iUnion_of_mem (⟨i,hAc i hi⟩ : P) ((hC i).mpr hi)
  have hU : IsOpen U := isOpen_ball
  let F := ⋃ i : P, closure (core (A i.val))
  have hF : IsClosed F := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hCov : U ⊆ F := by
    have hae : ∀ᵐ x ∂volume, x ∉ U \ F := by
      filter_upwards [(ae_restrict_iff' hB).1 hAll] with x hx hxUF
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hx (ball_subset_closedBall hxUF.1))
      exact hxUF.2 (mem_iUnion_of_mem i (subset_closure hi))
    exact sdiff_eq_empty.mp ((hU.sdiff hF).eq_empty_of_measure_zero (measure_eq_zero_iff_ae_notMem.2 hae))
  have hInterior : ∀ᵐ x ∂diskMeasure, x ∈ U := by
    apply (ae_restrict_iff' hB).2
    apply (ae_iff.2 ?_)
    convert Measure.addHaar_sphere volume (0:ℂ) (1:ℝ) using 2
    rw [← closedBall_sdiff_ball]; ext x; simp [U,B, le_antisymm_iff]
  have hcActive (i : P) : (U ∩ core (A i.val)).Nonempty := by
    by_contra hnone
    have hnull : ∀ᵐ z ∂diskMeasure, z ∉ A i.val := by
      filter_upwards [hInterior, (ae_restrict_le (s:=B) (μ := volume)) (core_ae (hA i.val))] with z hz hi hmem
      exact hnone ⟨z,hz,hi.mpr hmem⟩
    exact ((hmass i.val).1 i.property).ne' (measure_eq_zero_iff_ae_notMem.2 hnull)
  exact preconnected_of_badCones (goodOnActive f) (fun i => A i.val) (fun i => hA i.val)
    hU isPreconnected_ball hCov hcActive fun i j hij hnadj =>
      badCone_of_not_good (hf i.val) (hf j.val) (fun hg => hnadj ⟨hij,hg⟩)

end HN11
