import Mathlib
import Submission.HN.HN13Marginal
import Submission.HN.HN13Physical

/-! # Angular palettes forced by the root and annular tangent profiles

The Borel radial weights `H` are extracted from the indicators on the entire rescaled annulus.
`palette ν H t` is their (offset-integrated) positive support. Its singleton vectors are absent
from the positive-mass disk hues; if it is contained in two hues, their Radon overlap score is zero.
In particular these statements concern the **same** palette as in the two-sum exclusion.
-/
noncomputable section
namespace HN13Limit
open Function Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal Topology Classical

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- If `Hₙ` are bounded nonnegative and orthogonal to `Gₙ`, the positive weak limit `H`
remains orthogonal to the strong limit `G`. Only weak testing against this one `G` is needed. -/
theorem limit_orthogonal {μ : Measure X} {Hn Gn : ℕ → X → ℝ} {H G : X → ℝ}
    (hGn : ∀ᶠ n in atTop, Integrable (Gn n) μ)
    (hG : Integrable G μ) (hG0 : 0 ≤ᵐ[μ] G)
    (hHn : ∀ n, AEStronglyMeasurable (Hn n) μ ∧ ∀ᵐ x ∂μ, Hn n x ∈ Icc 0 1)
    (hH : AEStronglyMeasurable H μ ∧ ∀ᵐ x ∂μ, H x ∈ Icc 0 1)
    (ht : Tendsto (fun n ↦ ∫ x, Hn n x * G x ∂μ) atTop (𝓝 (∫ x, H x * G x ∂μ)))
    (hs : Tendsto (fun n ↦ ∫ x, |Gn n x - G x| ∂μ) atTop (𝓝 0))
    (horth : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, Hn n x * Gn n x = 0) :
    ∀ᵐ x ∂μ, H x * G x = 0 := by
  have aux {h : X → ℝ} (hh : AEStronglyMeasurable h μ ∧ ∀ᵐ x ∂μ, h x ∈ Icc 0 1) :
      Integrable (fun x ↦ h x * G x) μ :=
    hG.bdd_mul hh.1 (hh.2.mono fun a ha ↦ (Real.norm_of_nonneg ha.1).trans_le ha.2)
  have hl : Tendsto (fun n ↦ ∫ x, Hn n x * G x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun n ↦ integral_nonneg_of_ae <|
      ((hHn n).2.and hG0).mono fun x hx ↦ mul_nonneg hx.1.1 hx.2) _ hs
    filter_upwards [horth,hGn] with n hn hgi
    apply integral_mono_ae (aux (hHn n)) (hgi.sub hG).abs
    filter_upwards [(hHn n).2, hn, hG0] with x hx hx0 hxg
    rcases mul_eq_zero.mp hx0 with ha|ha
    · simp only [ha,zero_mul]; exact abs_nonneg _
    · simpa only [Pi.sub_apply, ha, zero_sub, abs_neg, abs_of_nonneg hxg] using
        (mul_le_of_le_one_left hxg hx.2)
  exact (integral_eq_zero_iff_of_nonneg_ae
    ((hH.2.and hG0).mono fun x hx ↦ mul_nonneg hx.1.1 hx.2) (aux hH)).mp (tendsto_nhds_unique ht hl)

section Palette
variable [Fintype ι] (ν : Measure Y)

/-- Positive support of the integral across offsets, *before* making a finite selection. -/
def palette (H : ι → X × Y → ℝ) (t : X) : Finset ι :=
  Finset.univ.filter fun i ↦ 0 < ∫ r, H i (t,r) ∂ν

omit [MeasurableSpace X] in
@[simp] theorem mem_palette {H : ι → X × Y → ℝ} {i : ι} {t : X} :
    i ∈ palette ν H t ↔ 0 < ∫ r, H i (t,r) ∂ν := by simp [palette]

variable [SFinite ν]

theorem measurable_palette {H : ι → X × Y → ℝ} (hH : ∀ i, Measurable (H i)) :
    Measurable (palette ν H) := by
  rw [measurable_finset_iff]
  intro i
  simp only [mem_palette, ← measurableSet_setOfPred]
  exact measurableSet_lt measurable_const (hH i).stronglyMeasurable.integral_prod_right'.measurable

/-- The projection conclusion phrased without assuming at most two positive indices at a
normal. At a.e. offset at least one of the palette's Radon coefficients is zero. -/
theorem ae_exists_mem_palette_zero {μ : Measure X} [SFinite μ] {H F : ι → X × Y → ℝ}
    (hint : ∀ i, Integrable (H i) (μ.prod ν))
    (hnon : ∀ i, 0 ≤ᵐ[μ.prod ν] H i) (hsum : ∀ᵐ p ∂μ.prod ν, ∑ i, H i p = 1)
    (horth : ∀ i, ∀ᵐ p ∂μ.prod ν, H i p * F i p = 0) :
    ∀ᵐ t ∂μ, ∀ᵐ r ∂ν, ∃ i ∈ palette ν H t, F i (t,r) = 0 := by
  filter_upwards [ae_all_iff.2 (fun i ↦ (hint i).prod_right_ae),
    ae_ae_of_ae_prod (ae_all_iff.2 hnon), ae_ae_of_ae_prod hsum,
    ae_ae_of_ae_prod (ae_all_iff.2 horth)] with t ht hpos htot hor
  have ho (i : ι) : ∀ᵐ r ∂ν, i ∉ palette ν H t → H i (t,r) = 0 := by
    by_cases h : i ∈ palette ν H t
    · exact .of_forall fun _ h' ↦ False.elim (h' h)
    · have h0 := (hpos.mono fun r hr ↦ hr i)
      have hh := (integral_eq_zero_iff_of_nonneg_ae h0 (ht i)).mp
        ((not_lt.mp (mt (mem_palette ν).mpr h)).antisymm (integral_nonneg_of_ae h0))
      exact hh.mono fun r hr _ ↦ hr
  filter_upwards [ae_all_iff.2 ho, htot, hor] with r hr hr1 hr2
  by_contra! hh
  have hz (i : ι) : H i (t,r) = 0 := by
    by_cases hi : i ∈ palette ν H t
    · exact (mul_eq_zero.mp (hr2 i)).resolve_right (hh i hi)
    · exact hr i hi
  simp [hz] at hr1

end Palette

abbrev ang : Measure ℝ := volume.restrict HN13Physical.angleSet
abbrev rad : Measure ℝ := volume.restrict (Icc (-2 : ℝ) 2)

private instance : IsFiniteMeasure ang := by unfold ang HN13Physical.angleSet; infer_instance

variable [Fintype ι] {p : ι → ℂ → ℝ} {H : ι → ℝ × ℝ → ℝ}

/-- The two constraints on actual lists needed by the color-cycle classifier. Here a pair
has zero score even for `i=j`, and the score is integrated over the FULL real offset line. -/
theorem palette_radon {μ : Measure ℝ} [SFinite μ] (hp : ∀ i, HN13Marginal.DiskProfile (p i))
    (hint : ∀ i, Integrable (H i) (μ.prod rad)) (hnon : ∀ i, 0 ≤ᵐ[μ.prod rad] H i)
    (hpart : ∀ᵐ a ∂μ.prod rad, ∑ i, H i a = 1)
    (horth : ∀ i, ∀ᵐ a ∂μ.prod rad, H i a * HN13Marginal.flat (p i) a.1 a.2 = 0) :
    ∀ᵐ t ∂μ, (palette rad H t).Nonempty ∧
      (∀ i, palette rad H t ⊆ {i} → (∫ z, p i z) = 0) ∧
      (∀ i j, palette rad H t ⊆ {i,j} →
        (∫ r : ℝ, HN13Marginal.flat (p i) t r * HN13Marginal.flat (p j) t r) = 0) := by
  have he := ae_exists_mem_palette_zero rad hint hnon hpart horth
  filter_upwards [he] with t ht
  have hrad : rad ≠ 0 := by
    intro h
    have h' := congrArg (fun m : Measure ℝ ↦ m univ) h
    norm_num [rad,Real.volume_Icc] at h'
  let := NeZero.mk hrad
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r,i,hi,-⟩ := ht.exists
    exact ⟨i,hi⟩
  · intro i hi
    rw [← (hp i).integral_Icc_flat t]
    apply (integral_congr_ae _).trans (integral_zero ℝ ℝ)
    filter_upwards [ht] with r ⟨j, hj, hzero⟩
    obtain rfl : j = i := Finset.mem_singleton.mp (hi hj)
    exact hzero
  · intro i j hij
    rw [HN13Marginal.integral_flat_mul_eq_Icc (hp i).support_subset]
    apply (integral_congr_ae _).trans (integral_zero ℝ ℝ)
    filter_upwards [ht] with r ⟨k, hk, hzero⟩
    rcases Finset.mem_insert.mp (hij hk) with rfl | hj
    · simp [hzero]
    · obtain rfl := Finset.mem_singleton.mp hj
      simp [hzero]

end HN13Limit
