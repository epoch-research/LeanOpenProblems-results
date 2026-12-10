import Submission.E101.Process.WireSource
import Submission.E101.Stationary.ErgComponentZ2

/-! # Active lattice drawings

The base may include randomness or observed profiles besides the geometry.  It is
not identified with its factor `X` of named sites.  This way a mark chosen on an
extension can be read on the same base as the (possibly thinned) fourfolds.
-/
namespace E101.Process
open MeasureTheory Filter Function
open scoped ENNReal

instance Code.instAddAction : AddAction Cell Code where
  vadd := Code.shift
  zero_vadd := Code.shift_zero
  add_vadd := fun g k z => Code.shift_add z g k

instance Code.instMeasurableConstVAdd : MeasurableConstVAdd Cell Code := ⟨Code.measurable_shift⟩

/-- An active record of used names: a code-valued factor, not a system of
independent observations at its four roles. -/
structure IsDrawing {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
    (μ : Measure Ω) (gap : ℝ) (X : Ω → Code) : Prop where
  erg : Stationary.PairErgodic (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) μ
  measurable : Measurable X
  equivariant : ∀ g : Cell, ∀ᵐ z ∂μ, X (g +ᵥ z) = Code.shift g (X z)
  valid : ∀ᵐ z ∂μ, Valid gap (X z)
  liftable : ∀ᵐ z ∂μ, PatchLiftable (X z)
  moment : ∀ M : ℝ, (∫⁻ z, stripCount (X z) M ∂μ) < ∞
  active : 0 < ∫ z, liveAtZero (X z) ∂μ

namespace IsDrawing
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [AddAction Cell Ω] [AddAction Cell Ω']
  {μ : Measure Ω} {ν : Measure Ω'} {gap : ℝ} {X : Ω → Code} (D : IsDrawing μ gap X)
include D

/-- Pass to a law on an extension without losing the exact base law. -/
theorem comap {π : Ω' → Ω} (hπ : MeasurePreserving π ν μ)
    (erg : Stationary.PairErgodic (((1,0) : Cell) +ᵥ ·) (((0,1) : Cell) +ᵥ ·) ν)
    (he : ∀ g : Cell, ∀ᵐ y ∂ν, π (g +ᵥ y) = g +ᵥ π y) : IsDrawing ν gap (X ∘ π) where
  erg := erg
  measurable := D.measurable.comp hπ.measurable
  equivariant g := by
    filter_upwards [he g, hπ.quasiMeasurePreserving.tendsto_ae (D.equivariant g)] with y hy hy'
    exact (congrArg X hy).trans hy'
  valid := hπ.quasiMeasurePreserving.tendsto_ae D.valid
  liftable := hπ.quasiMeasurePreserving.tendsto_ae D.liftable
  moment M := by
    rw [Function.comp_def, hπ.lintegral_comp (f := fun z => stripCount (X z) M) ((measurable_stripCount M).comp D.measurable)]
    exact D.moment M
  active := by
    rw [Function.comp_def, ← integral_map hπ.measurable.aemeasurable (f := fun z => liveAtZero (X z))
      (continuous_liveAtZero.measurable.comp D.measurable).aestronglyMeasurable, hπ.map_eq]
    exact D.active

/-- There are a.s. only finitely many distinct used names in *every*
bounded intercept window, not merely in each fixed finite flag test. -/
theorem locallyFinite : ∀ᵐ z ∂μ, ∀ M : ℝ, {i : Flag | isRep (X z) i ∧ |(X z).off i| < M}.Finite :=
  ae_locallyFinite_reps D.measurable fun n => D.moment n

end IsDrawing

/-- Failure of the finite extremal estimate supplies an actual active,
metrically liftable jointly ergodic drawing. The component strip moments
are finite, not necessarily bounded by the source component's constants. -/
theorem exists_drawing_of_denseFailure (bad : DenseFailure) :
    ∃ gap > 0, ∃ ν : ProbabilityMeasure Code, IsDrawing (ν : Measure Code) gap id := by
  classical
  obtain ⟨gap,hgap,c,hc,B,_,hs⟩ := Restart.unbounded_samples_of_denseFailure bad
  choose S hS using hs
  obtain ⟨s, μ, h⟩ := exists_rootLaw_limit S (tendsto_atTop_mono hS tendsto_id)
  obtain ⟨ν,erg,hscore,hgood,hmom⟩ := h.exists_pairErgodic_wireMoments
    (continuous_liveAtZero.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have H : ∀ᵐ x ∂(ν : Measure Code), Valid gap x ∧ PatchLiftable x := by
    filter_upwards [Measure.support_mem_ae (μ := (ν : Measure Code))] with x hx using hgood x hx
  exact ⟨gap,hgap,ν,erg,measurable_id,fun _ => .of_forall fun _ => rfl,
    H.mono fun _ hz => hz.1, H.mono fun _ hz => hz.2, hmom,
    ((div_pos hc (by norm_num)).trans_le h.live_lower).trans_le hscore⟩

end E101.Process
