import Mathlib
import Submission.HNTemp.EndgameInput3

/-!
# Lifting circle masks to real angles

Lebesgue measure on the *whole real line* pushes forward under `Circle.exp`
to a nonzero, s-finite, rotation-invariant measure. Its null sets are the
Haar null sets; its total mass is not a Haar probability. The inverse image
of an exponential image consists of countably many period translates. These
two facts transfer restricted-measure supports without choosing a branch at
`-1`, a Haar normalization, or a measurable representative of a mask.
-/

noncomputable section

namespace HNMaskCircleLift

open MeasureTheory Measure Set Function
open scoped Topology

/-- The entire saturation of `s` under the exponential is a countable union
of translates, not just the principal-argument copy of `s`. -/
theorem preimage_image_exp (s : Set ℝ) :
    Circle.exp ⁻¹' (Circle.exp '' s) =
      ⋃ n : ℤ, (fun t : ℝ ↦ t + n * (2 * Real.pi)) ⁻¹' s := by
  ext t
  constructor
  · rintro ⟨y, hy, he⟩
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.mp he
    exact mem_iUnion.mpr ⟨n, hy⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact ⟨_, hn, Circle.exp_eq_exp.mpr ⟨n, rfl⟩⟩

section Measure

variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- A Borel set of angles has Borel exponential image. -/
theorem measurableSet_image_exp {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (Circle.exp '' s) := by
  let arg (u : Circle) := (u : ℂ).arg
  have hm : Measurable arg := Complex.measurable_arg.comp
    (show Continuous (fun u : Circle ↦ (u : ℂ)) from continuous_subtype_val).measurable
  have he : Circle.exp '' s = arg ⁻¹' (Circle.exp ⁻¹' (Circle.exp '' s)) := by
    ext u
    change u ∈ Circle.exp '' s ↔ Circle.exp ((u : ℂ).arg) ∈ Circle.exp '' s
    rw [Circle.exp_arg]
  rw [he]
  apply hm
  rw [preimage_image_exp]
  exact MeasurableSet.iUnion fun n ↦ (measurable_id.add_const (n * (2 * Real.pi))) hs

private theorem isMulLeftInvariant_map_exp :
    ((volume : Measure ℝ).map Circle.exp).IsMulLeftInvariant where
  map_mul_left_eq_self u := by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    rw [Measure.map_map (measurable_const_mul _) Circle.exp.continuous.measurable]
    have he : (fun u : Circle ↦ Circle.exp a * u) ∘ Circle.exp =
        Circle.exp ∘ (fun t : ℝ ↦ a + t) := funext fun t ↦ (Circle.exp_add a t).symm
    rw [he, ← Measure.map_map Circle.exp.continuous.measurable (measurable_const_add _),
      map_add_left_eq_self]

variable (μ : Measure Circle) [μ.IsMulLeftInvariant] [SFinite μ]

/-- Every s-finite rotation-invariant measure is absolutely continuous with
respect to the exponential pushforward of unrestricted Lebesgue measure. -/
theorem absolutelyContinuous_map_exp : μ ≪ (volume : Measure ℝ).map Circle.exp := by
  let := isMulLeftInvariant_map_exp
  exact absolutelyContinuous_of_isMulLeftInvariant _ _ <|
    (Measure.map_ne_zero_iff Circle.exp.continuous.measurable.aemeasurable).mpr (NeZero.ne _)

/-- `Circle.exp` sends every Lebesgue-null set to a `μ`-null set; the set
need not be Borel. -/
theorem measure_image_exp_null {s : Set ℝ} (h : volume s = 0) : μ (Circle.exp '' s) = 0 := by
  obtain ⟨T, hsub, hT, h0⟩ := exists_measurable_superset_of_null h
  apply measure_mono_null (image_mono hsub)
  apply absolutelyContinuous_map_exp μ
  rw [Measure.map_apply Circle.exp.continuous.measurable (measurableSet_image_exp hT),
    preimage_image_exp]
  exact measure_iUnion_null fun n ↦ (measure_preimage_add_right volume _ _).trans h0

/-- Every lift of a point supported by `μ` restricted to `A` is supported by
Lebesgue measure restricted to the real-angle lift of `A`. -/
theorem preimage_support_restrict_subset (A : Set Circle) :
    Circle.exp ⁻¹' (μ.restrict A).support ⊆ (volume.restrict (Circle.exp ⁻¹' A)).support := by
  intro t ht
  apply (nhds_basis_opens t).mem_measureSupport.mpr
  rintro U ⟨htU, hU⟩
  rw [Measure.restrict_apply hU.measurableSet, pos_iff_ne_zero]
  intro hz
  have ho := isLocalHomeomorph_circleExp.isOpenMap U hU
  have hp := (Measure.mem_support_iff_forall _).mp (show Circle.exp t ∈ (μ.restrict A).support
    from ht) _ (ho.mem_nhds (mem_image_of_mem _ htU))
  rw [Measure.restrict_apply ho.measurableSet, ← image_inter_preimage] at hp
  exact hp.ne' (measure_image_exp_null μ hz)

/-- Null overlap of the two lifted supports descends to the circle for
arbitrary sets `A` and `B`, without a disjointness or measurability premise. -/
theorem support_inter_null_of_lift (A B : Set Circle)
    (h : volume ((volume.restrict (Circle.exp ⁻¹' A)).support ∩
      (volume.restrict (Circle.exp ⁻¹' B)).support) = 0) :
    μ ((μ.restrict A).support ∩ (μ.restrict B).support) = 0 := by
  apply measure_mono_null _ (measure_image_exp_null μ h)
  intro u hu
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  exact ⟨t, ⟨preimage_support_restrict_subset μ A (a := t) hu.1,
    preimage_support_restrict_subset μ B (a := t) hu.2⟩, rfl⟩

/-- The binary-mask interface. In particular it applies to every Borel mask
and every finite nonzero Haar measure, with no pushforward equation to supply. -/
theorem binary_support_inter_null (b : Circle → Bool)
    (h : volume ((volume.restrict {t : ℝ | b (Circle.exp t) = true}).support ∩
      (volume.restrict {t : ℝ | b (Circle.exp t) = false}).support) = 0) :
    μ ((μ.restrict {u | b u = true}).support ∩ (μ.restrict {u | b u = false}).support) = 0 :=
  support_inter_null_of_lift μ _ _ h

variable [NeZero μ]

/-- For a nonzero invariant measure, exponential preimages of null sets are
null even for unrestricted Lebesgue measure on the covering line. -/
theorem quasiMeasurePreserving_exp : QuasiMeasurePreserving Circle.exp volume μ := by
  let := isMulLeftInvariant_map_exp
  exact ⟨Circle.exp.continuous.measurable, absolutelyContinuous_of_isMulLeftInvariant _ _ (NeZero.ne _)⟩

/-- For nonzero `μ`, supports of restrictions correspond *exactly*, pointwise
at every lift, not just almost everywhere. -/
theorem preimage_support_restrict_eq (A : Set Circle) :
    Circle.exp ⁻¹' (μ.restrict A).support = (volume.restrict (Circle.exp ⁻¹' A)).support := by
  refine Subset.antisymm (preimage_support_restrict_subset μ A) ?_
  intro t ht
  apply (nhds_basis_opens (Circle.exp t)).mem_measureSupport.mpr
  rintro U ⟨htU, hU⟩
  rw [Measure.restrict_apply hU.measurableSet, pos_iff_ne_zero]
  intro hz
  have ho := hU.preimage Circle.exp.continuous
  have hp := (Measure.mem_support_iff_forall _).mp ht _ (ho.mem_nhds htU)
  rw [Measure.restrict_apply ho.measurableSet, ← preimage_inter] at hp
  exact hp.ne' ((quasiMeasurePreserving_exp μ).preimage_null hz)

end Measure

/-- The real-angle representative of a binary circle mask. -/
def lift (b : Circle → Bool) (t : ℝ) : Bool := b (Circle.exp t)

theorem measurable_lift [MeasurableSpace Circle] [BorelSpace Circle] {b : Circle → Bool}
    (hb : Measurable b) : Measurable (lift b) := hb.comp Circle.exp.continuous.measurable

theorem periodic_lift (b : Circle → Bool) : Periodic (lift b) (2 * Real.pi) :=
  Circle.periodic_exp.comp b

/-- Pointwise anti-rotation becomes pointwise anti-translation, including at
all period seams. -/
theorem flip_lift {b : Circle → Bool}
    (h : ∀ u, b (Circle.exp (Real.pi / 3) * u) = !(b u)) (t : ℝ) :
    lift b (t + Real.pi / 3) = !(lift b t) := by
  simpa only [lift, add_comm t, Circle.exp_add] using h (Circle.exp t)

/-- `R16Mask.oppositeSums b` (left, unfolded) is exactly the real-angle
opposite-sum set of `lift b` (right), without discarding any sums. -/
theorem oppositeSums_eq_lift (b : Circle → Bool) :
    {z : ℂ | ∃ u v : Circle, (u : ℂ) + (v : ℂ) = z ∧ b u ≠ b v} =
      {z : ℂ | ∃ s t : ℝ, (Circle.exp s : ℂ) + (Circle.exp t : ℂ) = z ∧
        lift b s ≠ lift b t} := by
  ext z
  constructor
  · rintro ⟨u, v, hz, h⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨t, rfl⟩ := Circle.exp_surjective v
    exact ⟨s, t, hz, h⟩
  · rintro ⟨s, t, hz, h⟩
    exact ⟨Circle.exp s, Circle.exp t, hz, h⟩

end HNMaskCircleLift
