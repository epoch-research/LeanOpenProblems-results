import Submission.HN.Basic

/-! # Closed-disk mass

Area fractions are continuous in the center, even for an arbitrary set. For a
null-measurable independent set, the fractions in two unit-separated disks sum
to at most one: translate the two tested subsets to the *same* disk first.
-/

namespace HN

open Metric Set Filter MeasureTheory
open scoped Topology ENNReal

theorem mass_nonneg (A : Set Plane) (x : Plane) (r : ℝ) : 0 ≤ mass A x r :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem mass_le_one (A : Set Plane) (x : Plane) (r : ℝ) : mass A x r ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne)
    measureReal_nonneg

/-- Moving the center changes the disk indicator continuously almost everywhere:
only the boundary circle is exceptional. No regularity of `A` is needed. -/
theorem continuous_mass (A : Set Plane) (r : ℝ) : Continuous (fun x ↦ mass A x r) := by
  let μ := volume.restrict A
  have hc : Continuous (fun x : Plane ↦ μ.real (closedBall x r)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h : Tendsto (fun z : Plane ↦ μ (closedBall z r)) (𝓝 x) (𝓝 (μ (closedBall x r))) := by
      apply tendsto_measure_of_ae_tendsto_indicator (𝓝 x) measurableSet_closedBall
        (fun _ ↦ measurableSet_closedBall) (B := closedBall x (r + 1)) measurableSet_closedBall
      · exact measure_closedBall_lt_top.ne
      · filter_upwards [ball_mem_nhds x zero_lt_one] with z hz
        exact closedBall_subset_closedBall' (add_le_add le_rfl (mem_ball.mp hz).le)
      · have hoff : ∀ᵐ y : Plane ∂volume, y ∉ sphere x r :=
          compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume x r)
        filter_upwards [ae_restrict_of_ae (s := A) hoff] with y hy
        have hdist : Tendsto (fun z : Plane ↦ dist y z) (𝓝 x) (𝓝 (dist y x)) :=
          (continuous_const.dist continuous_id).continuousAt
        rcases lt_or_gt_of_ne (show dist y x ≠ r from hy) with hlt | hgt
        · filter_upwards [hdist.eventually_lt_const hlt] with z hz
          exact iff_of_true hz.le hlt.le
        · filter_upwards [hdist.eventually_const_lt hgt] with z hz
          exact iff_of_false (not_le.mpr hz) (not_le.mpr hgt)
    exact (ENNReal.tendsto_toReal measure_closedBall_lt_top.ne).comp h
  simpa only [mass, Measure.addHaar_real_closedBall_center volume, μ,
    measureReal_restrict_apply measurableSet_closedBall, inter_comm] using
    hc.div_const (volume.real (closedBall (0 : Plane) r))

/-- Lebesgue density in the real-valued normalization used by `mass`. -/
theorem ae_tendsto_mass_one (A : Set Plane) :
    ∀ᵐ x ∂volume.restrict A, Tendsto (mass A x) (𝓝[>] 0) (𝓝 1) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume A] with x hx
  change Tendsto (fun r ↦ mass A x r) _ _
  simpa only [Function.comp_def, ENNReal.toReal_one, ENNReal.toReal_div, mass,
    measureReal_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hx

/-- A finite null-measurable partition, disjoint and covering up to null sets,
has total mass one on every positive-radius disk. -/
theorem sum_mass_eq_one_of_aeDisjoint {ι : Type*} [Fintype ι] (A : ι → Set Plane)
    (hm : ∀ i, NullMeasurableSet (A i) volume)
    (hd : Pairwise (fun i j ↦ AEDisjoint volume (A i) (A j)))
    (hcov : ∀ᵐ z ∂volume, ∃ i, z ∈ A i) (x : Plane) {r : ℝ} (hr : 0 < r) :
    ∑ i, mass (A i) x r = 1 := by
  let D := closedBall x r
  let B (i : ι) := A i ∩ D
  have hb : ∀ i, volume (B i) ≠ ∞ := fun _ ↦
    measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have hsum : volume (⋃ i, B i) = ∑ i, volume (B i) := by
    rw [measure_iUnion₀, tsum_fintype]
    · exact fun i j hij ↦ (hd hij).mono inter_subset_left inter_subset_left
    · exact fun i ↦ (hm i).inter measurableSet_closedBall.nullMeasurableSet
  have heq : (⋃ i, B i) =ᵐ[volume] D := by
    filter_upwards [hcov] with z hz
    apply propext
    change z ∈ (⋃ i, B i) ↔ z ∈ D
    simpa only [B, mem_iUnion, mem_inter_iff, exists_and_right] using
      (and_iff_right hz : ((∃ i, z ∈ A i) ∧ z ∈ D) ↔ z ∈ D)
  have hD : 0 < volume.real D :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne
  simp only [mass, ← Finset.sum_div]
  apply (div_eq_iff hD.ne').mpr
  rw [one_mul]
  calc
    ∑ i, volume.real (B i) = (∑ i, volume (B i)).toReal :=
      (ENNReal.toReal_sum fun i _ ↦ hb i).symm
    _ = volume.real D := by rw [← hsum, measure_congr heq]; rfl

/-- The pointwise-disjoint version of `sum_mass_eq_one_of_aeDisjoint`. -/
theorem sum_mass_eq_one {ι : Type*} [Fintype ι] (A : ι → Set Plane)
    (hm : ∀ i, NullMeasurableSet (A i) volume)
    (hd : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hcov : ∀ᵐ z ∂volume, ∃ i, z ∈ A i) (x : Plane) {r : ℝ} (hr : 0 < r) :
    ∑ i, mass (A i) x r = 1 :=
  sum_mass_eq_one_of_aeDisjoint A hm (fun _ _ hij ↦ (hd hij).aedisjoint) hcov x hr

/-- Translate both disks to the origin. At unit separation their occupied offset
sets are genuinely disjoint by *pointwise* independence. -/
theorem Independent.mass_add_le_one {A : Set Plane} (hI : Independent A)
    (hm : NullMeasurableSet A volume) {x y : Plane} (hxy : dist x y = 1) (r : ℝ) :
    mass A x r + mass A y r ≤ 1 := by
  let D := closedBall (0 : Plane) r
  let B (z : Plane) := (z + ·) ⁻¹' (A ∩ closedBall z r)
  have hsub (z : Plane) : B z ⊆ D := by
    have h := preimage_mono (f := (z + ·)) (inter_subset_right (s := A) (t := closedBall z r))
    simpa only [preimage_add_closedBall, sub_self] using h
  have hvol (z : Plane) : volume.real (B z) = volume.real (A ∩ closedBall z r) :=
    congrArg ENNReal.toReal (measure_preimage_add volume z _)
  have hd : Disjoint (B x) (B y) := by
    apply disjoint_left.mpr
    intro u hxu hyu
    exact hI hxu.1 hyu.1 ((dist_add_right x y u).trans hxy)
  have hy : NullMeasurableSet (B y) volume :=
    (hm.inter measurableSet_closedBall.nullMeasurableSet).preimage
      (measurePreserving_add_left volume y).quasiMeasurePreserving
  have hfin (z : Plane) := measure_ne_top_of_subset (μ := volume) (hsub z) measure_closedBall_lt_top.ne
  simp only [mass, Measure.addHaar_real_closedBall_center volume, ← hvol, ← add_div]
  apply div_le_one_of_le₀ _ measureReal_nonneg
  rw [← measureReal_union₀ hy hd.aedisjoint (hfin x) (hfin y)]
  exact measureReal_mono (union_subset (hsub x) (hsub y)) measure_closedBall_lt_top.ne

end HN
