import Submission.HN11.SliceBase
import Submission.HNDraft.MeasCycle

/-! # Positive projection overlap along a core-pair direction -/

namespace HN11

open Set Filter Metric MeasureTheory Complex
open scoped Topology ENNReal

/-- Translating the second set back to the first core point gives positive overlap.
Otherwise, in each ball the two density ratios would sum to at most one. -/
private theorem translated_overlap_pos {A B : Set ℂ} {a b : ℂ}
    (ha : a ∈ core A) (hb : b ∈ core B) (hB : MeasurableSet B) :
    0 < volume (A ∩ (fun z => z + (b - a)) ⁻¹' B) := by
  let Q := (fun z => z + (b - a)) ⁻¹' B
  have hQm : MeasurableSet Q := hB.preimage (measurable_add_const _)
  have hball (r : ℝ) : (fun z => z + (b - a)) ⁻¹' closedBall b r = closedBall a r := by
    have hab : a + (b - a) = b := by abel
    simpa only [hab] using (isometry_add_right (b - a)).preimage_closedBall a r
  have hQ : Tendsto (fun r => volume (Q ∩ closedBall a r) / volume (closedBall a r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply hb.2.congr
    intro r
    dsimp only [Q]
    rw [← hball, ← preimage_inter, measure_preimage_add_right, measure_preimage_add_right]
  change 0 < volume (A ∩ Q)
  by_contra! hn
  have hz := nonpos_iff_eq_zero.mp hn
  have hle : (1 : ℝ≥0∞) + 1 ≤ 1 := by
    apply le_of_tendsto' (ha.2.add hQ)
    intro r
    let K := closedBall a r
    have hzK : volume ((A ∩ K) ∩ (Q ∩ K)) = 0 :=
      measure_mono_null (t := A ∩ Q) (fun _ h => ⟨h.1.1, h.2.1⟩) hz
    change volume (A ∩ K) / volume K + volume (Q ∩ K) / volume K ≤ 1
    rw [← ENNReal.add_div, ← measure_union_add_inter _ (hQm.inter measurableSet_closedBall), hzK,
      add_zero]
    have hsub : (A ∩ K) ∪ (Q ∩ K) ⊆ K := union_subset inter_subset_right inter_subset_right
    exact (ENNReal.div_le_div_right (measure_mono hsub) (volume K)).trans ENNReal.div_self_le_one
  norm_num at hle

/-- The coordinates used in `slice`: `r` is the offset, `s` runs along the line. -/
private noncomputable def linePt (θ r s : ℝ) : ℂ := cis θ * ((r : ℂ) + I * (s : ℂ))

private theorem linePt_preserving (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => linePt θ p.1 p.2) := by
  have he : (fun p : ℝ × ℝ => linePt θ p.1 p.2) =
      (rotation (Circle.exp θ)) ∘ measurableEquivRealProd.symm := by
    funext p
    change cis θ * ((p.1 : ℂ) + I * (p.2 : ℂ)) = cis θ * measurableEquivRealProd.symm p
    congr 1
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [he]
  exact (rotation (Circle.exp θ)).measurePreserving.comp volume_preserving_equiv_real_prod.symm

private theorem linePt_shift (θ r s t : ℝ) :
    linePt θ r s + t • (cis θ * I) = linePt θ r (s + t) := by
  simp only [linePt, Complex.real_smul, Complex.ofReal_add]
  ring

/-- A point of the disk has both its rotated coordinates in `[-1, 1]`. -/
private theorem coords_mem_of_linePt_mem {θ r s : ℝ} (h : linePt θ r s ∈ closedBall 0 1) :
    r ∈ closedBall 0 1 ∧ s ∈ closedBall 0 1 := by
  have h' : ‖(r : ℂ) + I * (s : ℂ)‖ ≤ 1 := by
    simpa [mem_closedBall, linePt, cis, norm_mul, norm_exp_ofReal_mul_I] using h
  simpa [mem_closedBall, Real.norm_eq_abs, Complex.mul_re, Complex.mul_im] using
    And.intro ((abs_re_le_norm _).trans h') ((abs_im_le_norm _).trans h')

private theorem profile_norm_le {f : ℂ → ℝ} (hf : DiskFn f) (z : ℂ) : ‖f z‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf.range' z).1] using (hf.range' z).2

private theorem row_vanish {f : ℂ → ℝ} (hf : DiskFn f) (θ r s : ℝ)
    (hs : s ∉ closedBall 0 1) : f (linePt θ r s) = 0 :=
  hf.vanish _ (fun h => hs (coords_mem_of_linePt_mem h).2)

private theorem integrable_of_unit_support {u : ℝ → ℝ} (hm : Measurable u) {C : ℝ}
    (hb : ∀ x, ‖u x‖ ≤ C) (hz : ∀ x ∉ closedBall 0 1, u x = 0) : Integrable u :=
  (Measure.integrableOn_of_bounded (isCompact_closedBall (0 : ℝ) 1).measure_ne_top
    hm.aestronglyMeasurable (Eventually.of_forall hb)).integrable_of_forall_notMem_eq_zero hz

private theorem row_integrable {f : ℂ → ℝ} (hf : DiskFn f) (θ r : ℝ) :
    Integrable (fun s => f (linePt θ r s)) :=
  integrable_of_unit_support
    (hf.meas.comp ((linePt_preserving θ).measurable.comp measurable_prodMk_left))
    (fun s => profile_norm_le hf (linePt θ r s)) (row_vanish hf θ r)

private theorem slice_nonnegative {f : ℂ → ℝ} (hf : DiskFn f) (θ r : ℝ) : 0 ≤ slice f θ r :=
  integral_nonneg (fun s => (hf.range' (linePt θ r s)).1)

private theorem norm_slice_le_two {f : ℂ → ℝ} (hf : DiskFn f) (θ r : ℝ) :
    ‖slice f θ r‖ ≤ 2 := by
  calc
    ‖slice f θ r‖ = ‖∫ s in closedBall (0 : ℝ) 1, f (linePt θ r s)‖ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (row_vanish hf θ r)]
      rfl
    _ ≤ 1 * volume.real (closedBall (0 : ℝ) 1) :=
      norm_setIntegral_le_of_norm_le_const (isCompact_closedBall (0 : ℝ) 1).measure_lt_top
        (fun s _ => profile_norm_le hf (linePt θ r s))
    _ = 2 := by norm_num

private theorem slice_vanish {f : ℂ → ℝ} (hf : DiskFn f) (θ r : ℝ) (hr : r ∉ closedBall 0 1) :
    slice f θ r = 0 := by
  have hz (s : ℝ) : f (linePt θ r s) = 0 :=
    hf.vanish _ (fun h => hr (coords_mem_of_linePt_mem h).1)
  change (∫ s, f (linePt θ r s)) = 0
  simp [hz]

private theorem slice_meas_at_angle {f : ℂ → ℝ} (hf : DiskFn f) (θ : ℝ) :
    Measurable (slice f θ) :=
  (hf.meas.comp (linePt_preserving θ).measurable).stronglyMeasurable.integral_prod_right'.measurable

private theorem row_ae_zero {f : ℂ → ℝ} (hf : DiskFn f) {θ r : ℝ} (hz : slice f θ r = 0) :
    ∀ᵐ s : ℝ, f (linePt θ r s) = 0 :=
  (integral_eq_zero_iff_of_nonneg (fun s => (hf.range' (linePt θ r s)).1)
    (row_integrable hf θ r)).1 hz

private theorem slice_product_integrable {f g : ℂ → ℝ} (hf : DiskFn f) (hg : DiskFn g) (θ : ℝ) :
    Integrable (fun r => slice f θ r * slice g θ r) := by
  apply integrable_of_unit_support ((slice_meas_at_angle hf θ).mul (slice_meas_at_angle hg θ))
    (C := 2 * 2)
  · intro r
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (norm_slice_le_two hf θ r) (norm_slice_le_two hg θ r)
      (norm_nonneg _) zero_le_two
  · intro r hr
    rw [Pi.mul_apply, slice_vanish hf θ r hr, zero_mul]

/-- The projection overlap of two disk profiles is nonnegative at every angle. -/
theorem score_nonneg {f g : ℂ → ℝ} (hf : DiskFn f) (hg : DiskFn g) (θ : ℝ) :
    0 ≤ score f g θ :=
  integral_nonneg (fun r => mul_nonneg (slice_nonnegative hf θ r) (slice_nonnegative hg θ r))

/-- If a directed line meets the density-one cores of both positive supports,
then the two line projections have strictly positive overlap at this angle. -/
theorem score_pos_of_core_pair {f g : ℂ → ℝ} (hf : DiskFn f) (hg : DiskFn g) {a b : ℂ}
    (ha : a ∈ core {z | 0 < f z}) (hb : b ∈ core {z | 0 < g z}) {θ t : ℝ}
    (hab : b - a = t • (cis θ * Complex.I)) : 0 < score f g θ := by
  let D := {z | 0 < f z} ∩ (fun z => z + (b - a)) ⁻¹' {z | 0 < g z}
  have hB : MeasurableSet {z | 0 < g z} := measurableSet_lt measurable_const hg.meas
  have hmD : MeasurableSet D := (measurableSet_lt measurable_const hf.meas).inter
    (hB.preimage (measurable_add_const _))
  let T := (fun p : ℝ × ℝ => linePt θ p.1 p.2) ⁻¹' D
  have hmT : MeasurableSet T := hmD.preimage (linePt_preserving θ).measurable
  have hpos : 0 < volume T := calc
    0 < volume D := translated_overlap_pos ha hb hB
    _ = volume T := ((linePt_preserving θ).measure_preimage hmD.nullMeasurableSet).symm
  -- If the score were zero, almost every offset would have at least one zero slice.
  by_contra! hle
  have hrows : (fun r => slice f θ r * slice g θ r) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun r => mul_nonneg (slice_nonnegative hf θ r)
      (slice_nonnegative hg θ r)) (slice_product_integrable hf hg θ)).1
      (le_antisymm hle (score_nonneg hf hg θ))
  apply hpos.ne'
  apply measure_eq_zero_iff_ae_notMem.2
  apply (Measure.ae_prod_iff_ae_ae hmT.compl).2
  filter_upwards [hrows] with r hr
  rcases mul_eq_zero.mp hr with hf0 | hg0
  · filter_upwards [row_ae_zero hf hf0] with s hs hmem
    exact (ne_of_gt hmem.1) hs
  · -- Translate the a.e.-zero second row by `t` in its signed-length coordinate.
    have hs0 := (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
      (row_ae_zero hg hg0)
    filter_upwards [hs0] with s hs hmem
    have hp : 0 < g (linePt θ r s + (b - a)) := hmem.2
    rw [hab, linePt_shift] at hp
    exact hp.ne' hs

end HN11
