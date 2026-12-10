import Submission.HN.RepairPalette
import Submission.HN.RepairExtension
import Submission.HN.RepairIntegral

/-! # Repair of a fractional proper five-coloring

`HN.Repair.exists_proper_coloring` is the bare pointwise-coloring interface.
`exists_repaired` additionally preserves *every* point of the canonical Borel
palette, changes no disk mass of the least-positive classes and selects a positive
weight almost everywhere. The exceptional values of the weights need not lie in
`[0,1]`. The output fibers are null-measurable, not asserted to be Borel.
-/

namespace HN.Repair
open MeasureTheory Set Metric

/-- Quantitative and representative information retained by the repair. -/
structure Repaired (w : Ink → Plane → ℝ) (c : Plane → Ink) : Prop where
  proper : ∀ x y, dist x y = 1 → c x ≠ c y
  nullMeasurable : ∀ i, NullMeasurableSet (c ⁻¹' {i}) volume
  extends_palette : ∀ i, palette w i ⊆ c ⁻¹' {i}
  ae_eq_leastPositive : ∀ i, c ⁻¹' {i} =ᵐ[volume] leastPositive w i

lemma Repaired.independent {w c} (hc : Repaired w c) (i : Ink) : Independent (c ⁻¹' {i}) := by
  intro x hx y hy hxy
  exact hc.proper x y hxy ((show c x = i from hx).trans (show c y = i from hy).symm)

lemma Repaired.ae_eq_palette {w c} (hc : Repaired w c) (i : Ink) :
    c ⁻¹' {i} =ᵐ[volume] palette w i := by
  have h := hc.ae_eq_leastPositive i
  exact h.trans (densityOne_ae_eq ((hc.nullMeasurable i).congr h)).symm

lemma Repaired.mass_eq_palette {w c} (hc : Repaired w c) (i : Ink) (x : Plane) (r : ℝ) :
    mass (c ⁻¹' {i}) x r = mass (palette w i) x r := mass_congr_ae (hc.ae_eq_palette i) x r

lemma Repaired.mass_eq_leastPositive {w c} (hc : Repaired w c) (i : Ink) (x : Plane) (r : ℝ) :
    mass (c ⁻¹' {i}) x r = mass (leastPositive w i) x r := mass_congr_ae (hc.ae_eq_leastPositive i) x r

lemma Repaired.densityOne_fiber {w c} (hc : Repaired w c) (i : Ink) :
    densityOne (c ⁻¹' {i}) = palette w i := densityOne_congr (hc.ae_eq_leastPositive i)

lemma Repaired.positive_ae {w c} (hc : Repaired w c) : ∀ᵐ x ∂volume, 0 < w (c x) x := by
  filter_upwards [ae_all_iff.mpr hc.ae_eq_leastPositive] with x hx
  exact leastPositive_subset w (c x) ((hx (c x)).mp rfl)

/-- Full repair, including exact preservation of the disjoint density-one palette. -/
theorem exists_repaired {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∀ᵐ x ∂volume, w i x ∈ Icc 0 1) (hs : ∀ᵐ x ∂volume, ∑ i, w i x = 1)
    (hz : ∀ i, ∀ᵐ x ∂volume, w i x * circ (w i) 1 x = 0) :
    ∃ c : Plane → Ink, Repaired w c := by
  obtain ⟨hmP, hdP, hiP, hcov, he⟩ := palette_spec hm hb hs hz
  obtain ⟨c, hproper, hfix, ha, hmC⟩ := extend_palette (palette w)
    (fun i ↦ (hmP i).nullMeasurableSet) hdP hiP hcov
  refine ⟨c, hproper, hmC, ?_, fun i ↦ (ha i).trans (he i)⟩
  intro i
  simpa only [palette, densityOne_idem (measurableSet_leastPositive hm i).nullMeasurableSet] using hfix i

/-- Zero unit-circle defect implies a total, pointwise proper coloring with
Lebesgue-null-measurable fibers. In particular the conclusion is not merely an
a.e. assertion on centers, pairs, or displacements. -/
theorem exists_proper_coloring {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∀ᵐ x ∂volume, w i x ∈ Icc 0 1) (hs : ∀ᵐ x ∂volume, ∑ i, w i x = 1)
    (hz : ∀ i, ∀ᵐ x ∂volume, w i x * circ (w i) 1 x = 0) :
    ∃ c : Plane → Ink, (∀ x y, dist x y = 1 → c x ≠ c y) ∧
      ∀ i, NullMeasurableSet (c ⁻¹' {i}) volume := by
  obtain ⟨c, hc⟩ := exists_repaired hm hb hs hz
  exact ⟨c, hc.proper, hc.nullMeasurable⟩

/-- An a.e. zero *sum* of the five defects suffices. -/
theorem exists_proper_coloring_of_sum_zero {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∀ᵐ x ∂volume, w i x ∈ Icc 0 1) (hs : ∀ᵐ x ∂volume, ∑ i, w i x = 1)
    (hz : ∀ᵐ x ∂volume, ∑ i, w i x * circ (w i) 1 x = 0) :
    ∃ c : Plane → Ink, (∀ x y, dist x y = 1 → c x ≠ c y) ∧
      ∀ i, NullMeasurableSet (c ⁻¹' {i}) volume :=
  exists_proper_coloring hm hb hs (component_zero_of_sum_zero hm hb hz)

/-- Equivalent local integral interface; in fact only balls of integer radius at the
origin are needed. See also `zero_defect_iff_integral_closedBall` for closed disks. -/
theorem exists_proper_coloring_of_ball_integrals {w : Ink → Plane → ℝ} (hm : ∀ i, Measurable (w i))
    (hb : ∀ i, ∀ᵐ x ∂volume, w i x ∈ Icc 0 1) (hs : ∀ᵐ x ∂volume, ∑ i, w i x = 1)
    (hz : ∀ (i : Ink) (n : ℕ), (∫ x in ball (0 : Plane) (n : ℝ), w i x * circ (w i) 1 x) = 0) :
    ∃ c : Plane → Ink, (∀ x y, dist x y = 1 → c x ≠ c y) ∧
      ∀ i, NullMeasurableSet (c ⁻¹' {i}) volume :=
  exists_proper_coloring hm hb hs (fun i ↦ zero_defect_of_integral_ball_nat (hm i) (hb i) (hz i))

end HN.Repair
