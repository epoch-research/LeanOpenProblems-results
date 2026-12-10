import Submission.HN.TransitionEnergy

/-! # Disk-local measure, masks, and the active overlap graph

The coloring may have merely Lebesgue-measurable fibers. For the weights we
use measurable functions, with their bounds and their agreement with the
assigned color needed only almost everywhere. Both the clipped-sum and the
finite-maximum mask satisfy the same `MaskFamily` laws.
-/

namespace HN.Transition
open MeasureTheory Metric Set Filter Finset
open scoped ENNReal

noncomputable abbrev diskMeasure (x : Plane) (r : ℝ) : Measure Plane :=
  volume.restrict (closedBall x r)

private theorem finite_on_disk (S : Set Plane) (x : Plane) (r : ℝ) : diskMeasure x r S ≠ ∞ := by
  rw [Measure.restrict_apply' measurableSet_closedBall]
  exact measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne

theorem mass_local (S : Set Plane) (x : Plane) (r : ℝ) :
    mass S x r = (diskMeasure x r).real S / volume.real (closedBall x r) := by
  rw [measureReal_restrict_apply' measurableSet_closedBall]; rfl

theorem area_pos (x : Plane) {r : ℝ} (hr : 0 < r) : 0 < volume.real (closedBall x r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' measure_closedBall_lt_top.ne

theorem mass_pos_iff_local (S : Set Plane) (x : Plane) {r : ℝ} (hr : 0 < r) :
    0 < mass S x r ↔ 0 < diskMeasure x r S := by
  rw [mass_local, div_pos_iff_of_pos_right (area_pos x hr), measureReal_def, ENNReal.toReal_pos_iff,
    and_iff_left (finite_on_disk S x r).lt_top]

theorem mass_mono_local {S T : Set Plane} {x : Plane} {r : ℝ} (h : S ≤ᵐ[diskMeasure x r] T) :
    mass S x r ≤ mass T x r := by
  rw [mass_local, mass_local]
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono (finite_on_disk T x r) (measure_mono_ae h))
    measureReal_nonneg

private def clip (v : ℝ) := max (min v 1) 0

private theorem clip_bounds (v : ℝ) : clip v ∈ Set.Icc 0 1 :=
  ⟨le_max_right .., max_le (min_le_right ..) zero_le_one⟩

private theorem clip_lip (a b : ℝ) : |clip a - clip b| ≤ |a-b| := by
  apply (abs_max_sub_max_le_abs (min a 1) (min b 1) 0).trans
  simpa using abs_min_sub_min_le_max a 1 b 1

/-- Bounds on a *particular disk*, even just modulo null sets, suffice.
Clipping is a contraction of the kernel, so no exceptional-set regularity
under sampling of chords has to be assumed. -/
theorem intermediate_disk_ae {g : Plane → ℝ} (hg : Measurable g) (x : Plane) {r M α : ℝ}
    (hr : 0 < r) (hb : ∀ᵐ z ∂diskMeasure x r, g z ∈ Set.Icc 0 1)
    (hM : 0 ≤ M) (hE : energy (g ∘ rescale x r) ≤ ENNReal.ofReal M) (hα : 0 < α)
    (h0 : α ≤ mass {z | g z = 0} x r) (h1 : α ≤ mass {z | g z = 1} x r) :
    beta M α ≤ mass {z | 0 < g z ∧ g z < 1} x r := by
  have heq (P : ℝ → Prop) : mass {z | P (clip (g z))} x r = mass {z | P (g z)} x r := by
    have h : {z | P (clip (g z))} =ᵐ[diskMeasure x r] {z | P (g z)} := by
      filter_upwards [hb] with z hz
      change P (clip (g z)) = P (g z)
      rw [clip, min_eq_left hz.2, max_eq_left hz.1]
    rw [mass_local, mass_local, measureReal_def, measure_congr h]; rfl
  have hle : energy ((clip ∘ g) ∘ rescale x r) ≤ energy (g ∘ rescale x r) := by
    apply lintegral_mono
    intro p
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [Function.comp_apply, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (clip_lip (g (rescale x r p.1)) (g (rescale x r p.2))) 2
  have hm : Measurable (clip ∘ g) := by unfold clip; fun_prop
  rw [← heq (fun t ↦ t = 0)] at h0
  rw [← heq (fun t ↦ t = 1)] at h1
  rw [← heq (fun t ↦ 0 < t ∧ t < 1)]
  exact intermediate_disk hm x hr (fun _ ↦ clip_bounds _) hM (hle.trans hE) hα h0 h1

/-- Binary rigidity: finite energy and a binary mask a.e. force a *single*
value almost everywhere on that disk. This version has no specified uniform
bound or specified lower bounds on the two level-set masses. -/
theorem binary_disk_constant {g : Plane → ℝ} (hg : Measurable g) (x : Plane) {r : ℝ} (hr : 0 < r)
    (hE : energy (g ∘ rescale x r) ≠ ∞) (hb : ∀ᵐ z ∂diskMeasure x r, g z = 0 ∨ g z = 1) :
    (∀ᵐ z ∂diskMeasure x r, g z = 0) ∨ (∀ᵐ z ∂diskMeasure x r, g z = 1) := by
  have hnot (v : ℝ) (h : ¬0 < mass {z | g z = v} x r) : ∀ᵐ z ∂diskMeasure x r, g z ≠ v :=
    compl_mem_ae_iff.mpr (nonpos_iff_eq_zero.mp <| not_lt.mp <| fun H ↦ h ((mass_pos_iff_local _ x hr).mpr H))
  by_cases h0 : 0 < mass {z | g z = 0} x r
  · by_cases h1 : 0 < mass {z | g z = 1} x r
    · exfalso
      let M := (energy (g ∘ rescale x r)).toReal
      have hbd : ∀ᵐ z ∂diskMeasure x r, g z ∈ Set.Icc 0 1 := hb.mono fun z h ↦ by rcases h with h|h <;> simp [h]
      have h := intermediate_disk_ae hg x hr hbd (M := M) ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal hE).symm.le (lt_min h0 h1) (min_le_left ..) (min_le_right ..)
      have hle : mass {z | 0 < g z ∧ g z < 1} x r ≤ mass ∅ x r := by
        apply mass_mono_local
        filter_upwards [hb] with z hz hm
        rcases hz with hz|hz
        · exact (hm.1.ne' hz).elim
        · exact (hm.2.ne hz).elim
      simpa [mass] using ((beta_pos M (lt_min h0 h1)).trans_le h).trans_le hle
    · exact Or.inl ((hb.and (hnot 1 h1)).mono fun _ h ↦ h.1.resolve_right h.2)
  · exact Or.inr ((hb.and (hnot 0 h0)).mono fun _ h ↦ h.1.resolve_left h.2)

/-- Pointwise labels. We only need their fibers to be null-measurable. -/
abbrev color (c : Plane → Ink) (i : Ink) : Set Plane := c ⁻¹' {i}

noncomputable abbrev colorMass (c : Plane → Ink) (x : Plane) (r : ℝ) (i : Ink) :=
  mass (color c i) x r

theorem colorMass_nonneg (c : Plane → Ink) (x : Plane) (r : ℝ) (i : Ink) : 0 ≤ colorMass c x r i :=
  div_nonneg measureReal_nonneg measureReal_nonneg

theorem sum_colorMass {c : Plane → Ink} (hc : ∀ i, NullMeasurableSet (color c i) volume)
    (A : Finset Ink) (x : Plane) (r : ℝ) :
    ∑ i ∈ A, colorMass c x r i = mass {z | c z ∈ A} x r := by
  have he : (⋃ i ∈ A, color c i) = {z | c z ∈ A} := by ext z; simp [color]
  have hd := pairwiseDisjoint_fiber c (A : Set Ink)
  simp only [colorMass, mass_local, ← Finset.sum_div]
  rw [← he, measureReal_biUnion_finset₀ hd.aedisjoint
    (fun i _ ↦ (hc i).mono_ac Measure.absolutelyContinuous_restrict) (fun i _ ↦ finite_on_disk _ _ _)]

theorem total_colorMass {c : Plane → Ink} (hc : ∀ i, NullMeasurableSet (color c i) volume)
    (x : Plane) {r : ℝ} (hr : 0 < r) : ∑ i, colorMass c x r i = 1 := by
  rw [sum_colorMass hc]
  simp [mass, (area_pos x hr).ne']

/-- The key a.e. fact about *actual colors*, not about all positive weights. -/
theorem ae_color_active (c : Plane → Ink) (x : Plane) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z ∂diskMeasure x r, 0 < colorMass c x r (c z) := by
  have hi (i : Ink) : ∀ᵐ z ∂diskMeasure x r, c z = i → 0 < colorMass c x r i := by
    by_cases h : 0 < colorMass c x r i
    · exact ae_of_all _ fun _ _ ↦ h
    · have hnull : diskMeasure x r (color c i) = 0 :=
        nonpos_iff_eq_zero.mp (not_lt.mp (fun h' ↦ h ((mass_pos_iff_local _ x hr).mpr h')))
      filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz hi
      exact (hz hi).elim
  filter_upwards [ae_all_iff.mpr hi] with z hz
  exact hz _ rfl

/-- Positive-weight overlaps, tested only between active vertices. Other
vertices remain as isolates so that the ambient vertex type stays `Ink`. -/
def overlap (w : Ink → Plane → ℝ) (i j : Ink) : Set Plane := {z | 0 < w i z ∧ 0 < w j z}

noncomputable def diskGraph (c : Plane → Ink) (w : Ink → Plane → ℝ) (x : Plane) (r : ℝ) :
    SimpleGraph Ink where
  Adj i j := i ≠ j ∧ 0 < colorMass c x r i ∧ 0 < colorMass c x r j ∧
    0 < diskMeasure x r (overlap w i j)
  symm := ⟨fun i j h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, by simpa only [overlap, and_comm] using h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Disk inclusion preserves all realized edges (both endpoints stay active). -/
theorem diskGraph_mono (c : Plane → Ink) (w : Ink → Plane → ℝ) {x y : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hD : closedBall x r ⊆ closedBall y s) :
    diskGraph c w x r ≤ diskGraph c w y s := by
  have hμ : diskMeasure x r ≤ diskMeasure y s := Measure.restrict_mono hD le_rfl
  have ha (i : Ink) (hi : 0 < colorMass c x r i) : 0 < colorMass c y s i :=
    (mass_pos_iff_local _ _ hs).mpr (((mass_pos_iff_local _ _ hr).mp hi).trans_le (hμ _))
  intro i j hij
  exact ⟨hij.1, ha _ hij.2.1, ha _ hij.2.2.1, hij.2.2.2.trans_le (hμ _)⟩

/-- What the cut argument needs from *any* choice of subset masks. All
pointwise laws are only a.e.; zero and one are tested on actual colors later. -/
structure MaskFamily (w : Ink → Plane → ℝ) (g : Finset Ink → Plane → ℝ) : Prop where
  measurable : ∀ A, Measurable (g A)
  laws : ∀ A, ∀ᵐ z ∂volume, g A z ∈ Set.Icc 0 1 ∧
    ((∃ i ∈ A, w i z = 1) → g A z = 1) ∧ ((∀ i ∈ A, w i z ≤ 0) → g A z = 0)

noncomputable def sumMask (w : Ink → Plane → ℝ) (A : Finset Ink) (z : Plane) : ℝ :=
  min 1 (∑ i ∈ A, w i z)

theorem sumMask_family {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hw : ∀ i, ∀ᵐ z ∂volume, w i z ∈ Set.Icc 0 1) : MaskFamily w (sumMask w) where
  measurable A := by unfold sumMask; fun_prop
  laws A := by
    filter_upwards [ae_all_iff.mpr hw] with z hz
    have hs (i : Ink) (hi : i ∈ A) : w i z ≤ ∑ j ∈ A, w j z := single_le_sum (fun j _ ↦ (hz j).1) hi
    refine ⟨⟨le_min zero_le_one (sum_nonneg (fun i _ ↦ (hz i).1)), min_le_left ..⟩, ?_, ?_⟩
    · rintro ⟨i,hi,he⟩; exact min_eq_left (he ▸ hs i hi)
    · intro h
      have he := sum_eq_zero (s := A) (f := fun i ↦ w i z) (fun i hi ↦ le_antisymm (h i hi) (hz i).1)
      simp [sumMask, he]

/-- Finite maximum, with the value zero for an empty subset. -/
noncomputable def maxMask (w : Ink → Plane → ℝ) (A : Finset Ink) (z : Plane) : ℝ :=
  univ.sup' univ_nonempty (fun i : Ink ↦ if i ∈ A then w i z else 0)

theorem maxMask_family {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hw : ∀ i, ∀ᵐ z ∂volume, w i z ∈ Set.Icc 0 1) : MaskFamily w (maxMask w) where
  measurable A := by
    have hm' := Finset.measurable_sup' (s := (univ : Finset Ink)) univ_nonempty
      (f := fun i z ↦ if i ∈ A then w i z else 0) (fun i _ ↦ by split_ifs <;> fun_prop)
    convert hm' using 1; funext z; exact (Finset.sup'_apply ..).symm
  laws A := by
    filter_upwards [ae_all_iff.mpr hw] with z hz
    let v (i : Ink) := if i ∈ A then w i z else 0
    have hv (i : Ink) : v i ∈ Set.Icc 0 1 := by dsimp [v]; split_ifs <;> simp [hz]
    have hl (i : Ink) : v i ≤ maxMask w A z := le_sup' v (mem_univ i)
    have hbound : maxMask w A z ∈ Set.Icc 0 1 := ⟨(hv 0).1.trans (hl 0), sup'_le _ v (fun i _ ↦ (hv i).2)⟩
    refine ⟨hbound, ?_, ?_⟩
    · rintro ⟨i,hi,he⟩; exact hbound.2.antisymm (by simpa [v, hi, he] using hl i)
    · intro h
      exact le_antisymm (sup'_le _ v (fun i _ ↦ by by_cases hi : i ∈ A <;> simp [v, hi, h])) hbound.1

end HN.Transition
