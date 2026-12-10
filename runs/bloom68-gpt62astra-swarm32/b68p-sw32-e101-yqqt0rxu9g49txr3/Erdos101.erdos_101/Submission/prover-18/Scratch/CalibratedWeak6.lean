import Submission.Calibrated1
import Submission.Scratch.TagWeak6
import Submission.Scratch.RealWindow6

/-! # Weak limits in the calibrated physical lane descriptors

The tag in this file is literally `E101LaneField1.view`. Only genuine names in one
slot enter the sum; the calibration justifies reading the clipped slope as the physical
slope on exactly those names. The spectrum counts tags in the half-open unit strip.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal
namespace Erdos101.CalibratedWeak6
open Ordinary29 E101Calibrated1 E101GlobalBands1 E101LaneField1 KRoster

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Keep name multiplicities: filter the physical model's own **closed** intercept slab. -/
def slotWindow (L : Layout Ω) (j : Fin 4) (r : ℝ) (x : Ω) : Finset ℕ :=
  (L.slab x r).filter (fun i => L.slot x i = j)

@[simp] theorem mem_slotWindow (L : Layout Ω) (j : Fin 4) (r : ℝ) (x : Ω) (i : ℕ) :
    i ∈ slotWindow L j r x ↔ (i ∈ L.line x ∧ L.slot x i = j) ∧ |L.b x i| ≤ r := by
  rw [slotWindow, Finset.mem_filter, L.mem_slab, and_right_comm]

/-- The physical slope component of a compact lane tag. -/
abbrev slope {p : Palette} {k j} (a : Tag p k j) : ℝ := a.1

theorem continuous_slope {p : Palette} {k j} : Continuous (@slope p k j) :=
  continuous_subtype_val.comp continuous_fst

variable [StandardBorelSpace Ω] [AddAction Plane Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {O : OrdinaryModel (AddMonoidHom.id Plane) P} {k : ℕ}
  (S : Domain O) (F : BoundedFrame3.Frame O.layout P k) (p : Palette) (j : Fin 4)

abbrev tag := view S.model.layout p (S.frame F).rows j

theorem tag_meas (i : ℕ) : Measurable (tag S F p j · i) :=
  measurable_view S.model.layout p _ (S.frame F).rows_meas j i

abbrev rows := S.model.slotRows j (tag S F p j) (tag_meas S F p j)

/-- The deterministic unnormalized angular measure `ν_j` of actual slot-`j` names. -/
abbrev spectrum := S.model.slotSpectrum j (tag_meas S F p j)

/-- A full-slot empirical written **without** abstract rows, with f1's native `offset`. -/
def empirical (r : ℝ) (x : S.Space) : FiniteMeasure (Tag p k j × Box 1) :=
  ⟨r.toNNReal⁻¹ • ∑ i ∈ slotWindow S.model.layout j r x,
    Measure.dirac (tag S F p j x i, offset r (S.model.layout.b x i)), inferInstance⟩

theorem empirical_nat (n : ℕ) (x : S.Space) :
    empirical S F p j n x = (rows S F p j).clampedWindowEmpirical
      (fun n x => slotWindow S.model.layout j n x) n x := by
  apply FiniteMeasure.toMeasure_injective
  change (n : ℝ).toNNReal⁻¹ • _ = (n : ℝ≥0)⁻¹ • _
  simp only [Real.toNNReal_natCast]
  rfl

/-- Compact deterministic target. Boxing the offset does not discard either endpoint. -/
def target : FiniteMeasure (Tag p k j × Box 1) := by
  let : IsFiniteMeasure (spectrum S F p j) := S.model.slotSpectrum_finite j _
  exact FiniteMeasure.map (⟨(spectrum S F p j).prod (volume.restrict (Icc (-1 : ℝ) 1)), inferInstance⟩ :
    FiniteMeasure (Tag p k j × ℝ)) Rows.windowClamp

/-- Equivalent spec entirely inside the compact lane: the second factor is actual
Lebesgue measure on the subtype, not its probability normalization. -/
theorem target_compact_spec :
    (target S F p j : Measure (Tag p k j × Box 1)) =
      (spectrum S F p j).prod (volume.comap (Subtype.val : Box 1 → ℝ)) := by
  let : IsFiniteMeasure (spectrum S F p j) := S.model.slotSpectrum_finite j _
  let clamp := projIcc (-1 : ℝ) 1 (by norm_num)
  have hm : Measurable clamp := continuous_projIcc.measurable
  change (((spectrum S F p j).prod (volume.restrict (Icc (-1 : ℝ) 1))).map
    (Prod.map id clamp)) = _
  rw [← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id]
  congr 1
  apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
  rw [Measure.map_map measurable_subtype_coe hm, map_comap_subtype_coe measurableSet_Icc]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num) hx)

variable {S F p} (C : Controller F p S)
include C

theorem slope_tag_eq (x : S.Space) (i : ℕ) (hi : i ∈ S.model.layout.line x)
    (hs : S.model.layout.slot x i = j) : slope (tag S F p j x i) = S.model.layout.m x i := by
  subst j
  exact congrArg Prod.fst (C.view_exact x i hi)

theorem tag_cov (t : Plane) : ∀ᵐ x ∂S.law, S.model.SlotCovAt j (tag S F p j) t x :=
  .of_forall fun x i hi _ => C.view_cov j t x i hi

/-- No inspector proof is required of the consumer. In particular there is no claim
about the slope or transport of unused dummy records. -/
theorem law : StripErgodic.Law S.law (rows S F p j).REAL_KERNEL slope :=
  S.model.slotRows_law j (tag_meas S F p j) continuous_slope (slope_tag_eq j C) (tag_cov j C)

/-- After unboxing only the offset, the target is exactly `ν_j ⊗ Leb|[-1,1]`.
This is not probability normalization (the interval has length two). -/
theorem target_spec :
    (target S F p j : Measure (Tag p k j × Box 1)).map (fun z => (z.1, (z.2 : ℝ))) =
      (spectrum S F p j).prod (volume.restrict (Icc (-1 : ℝ) 1)) :=
  (rows S F p j).map_coe_clampedWindowSpectrum (law j C)

variable [ErgodicVAdd Plane Ω P]

/-- The natural-radius API, as a literal calibrated sum on the original slab. -/
theorem ae_empirical_nat : ∀ᵐ x ∂S.law,
    Tendsto (fun n : ℕ => empirical S F p j n x) atTop (𝓝 (target S F p j)) := by
  have h := S.model.ae_slot_clamped_weak j (tag_meas S F p j) continuous_slope (slope_tag_eq j C)
    (tag_cov j C) (fun n x => slotWindow S.model.layout j n x)
    (fun n x i => mem_slotWindow S.model.layout j n x i)
  simp only [empirical_nat]
  exact h

/-- The same normalized target for positive **real** radii. -/
theorem ae_empirical {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop) :
    ∀ᵐ x ∂S.law, Tendsto (fun n => empirical S F p j (r n) x) atTop (𝓝 (target S F p j)) :=
  (rows S F p j).ae_tendsto_realEmpirical (S.model.slotRows_finite j _) (law j C) hr ht
    (fun n x => slotWindow S.model.layout j (r n) x)
    (fun n x i => mem_slotWindow S.model.layout j (r n) x i)

/-- One event works for all four actual lanes at the chosen real scales and every
subsequent extraction of stages. The laws and descriptors do not depend on it. -/
theorem ae_empirical_four {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop) :
    ∀ᵐ x ∂S.law, ∀ j : Fin 4, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun n => empirical S F p j (r (φ n)) x) atTop (𝓝 (target S F p j)) := by
  filter_upwards [ae_all_iff.mpr fun j => ae_empirical j C hr ht] with x hx j φ hφ
  exact (hx j).comp hφ

end Erdos101.CalibratedWeak6
