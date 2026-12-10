import Mathlib
import Submission.E101.Stationary.ErgComponentProbe

/-!
# A countable invariant code and its typical fibres

Finite intersections of a countable generating sequence determine a finite
measure. Code a point by the mass probes for these intersections. On the
common good set, two stationary laws on a single fibre agree up to scale.
In particular a stationary probability carried by a typical fibre is jointly
ergodic. No intersection over uncountably many invariant events is taken.
-/

namespace E101.Stationary

open MeasureTheory MeasurableSpace Set Filter Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {t y : X → X} {μ : Measure X}

/-- Restriction to an event invariant modulo null sets preserves stationarity. -/
theorem PairInvariant.restrict (hμ : PairInvariant t y μ) {s : Set X} (hs : MeasurableSet s)
    (ht : t ⁻¹' s =ᵐ[μ] s) (hy : y ⁻¹' s =ᵐ[μ] s) : PairInvariant t y (μ.restrict s) :=
  ⟨Measure.restrict_congr_set ht ▸ hμ.time.restrict_preimage hs,
    Measure.restrict_congr_set hy ▸ hμ.space.restrict_preimage hs⟩

/-- Countable real labels; the empty intersection also encodes total mass. -/
abbrev ComponentLabel := Finset ℕ → ℝ

variable [CountablyGenerated X]

private def testSet (X : Type*) [MeasurableSpace X] [CountablyGenerated X] (i : Finset ℕ) : Set X :=
  ⋂ n ∈ i, natGeneratingSequence X n

private theorem measurable_testSet (i : Finset ℕ) : MeasurableSet (testSet X i) :=
  i.measurableSet_biInter fun n _ => measurableSet_natGeneratingSequence n

private theorem measure_ext_testSet {ρ ν : Measure X} [IsFiniteMeasure ρ]
    (h : ∀ i, ρ (testSet X i) = ν (testSet X i)) : ρ = ν := by
  have hgen : ‹MeasurableSpace X› = generateFrom (range (testSet X)) := by
    apply le_antisymm
    · apply (generateFrom_natGeneratingSequence X).symm.le.trans
      apply generateFrom_mono
      rintro _ ⟨n, rfl⟩
      exact ⟨{n}, by simp [testSet]⟩
    · exact generateFrom_le fun _ ⟨i, hi⟩ => hi ▸ measurable_testSet i
  have hpi : IsPiSystem (range (testSet X)) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    refine ⟨i ∪ j, ?_⟩
    ext x
    simp [testSet, or_imp, forall_and]
  exact ext_of_generate_finite _ hgen hpi (fun _ ⟨i, hi⟩ => hi ▸ h i) (by simpa [testSet] using h ∅)

namespace PairInvariant

variable [IsFiniteMeasure μ] (hμ : PairInvariant t y μ)

private noncomputable def probe (i : Finset ℕ) : MassProbe t y μ (testSet X i) :=
  Classical.choice <| exists_massProbe hμ (measurable_testSet i)

/-- Observable used for disintegration; only countably many probes. -/
noncomputable def componentCode (x : X) : ComponentLabel := fun i => (hμ.probe i).value x

theorem measurable_componentCode : Measurable hμ.componentCode :=
  measurable_pi_lambda _ fun i => (hμ.probe i).measurable

theorem componentCode_time : hμ.componentCode ∘ t =ᵐ[μ] hμ.componentCode := by
  filter_upwards [ae_all_iff.2 fun i => (hμ.probe i).time_eq] with x hx using funext hx

theorem componentCode_space : hμ.componentCode ∘ y =ᵐ[μ] hμ.componentCode := by
  filter_upwards [ae_all_iff.2 fun i => (hμ.probe i).space_eq] with x hx using funext hx

/-- The exceptional set for convergence is removed *before* slicing by code. -/
def commonGood : Set X := ⋂ i, (hμ.probe i).good

theorem measurableSet_commonGood : MeasurableSet hμ.commonGood :=
  MeasurableSet.iInter fun i => (hμ.probe i).measurable_good

theorem ae_commonGood : ∀ᵐ x ∂μ, x ∈ hμ.commonGood := by
  simpa only [commonGood, mem_iInter] using ae_all_iff.2 fun i => (hμ.probe i).ae_good

/-- A Borel fibre on which masses can be read. It need not have positive `μ`-mass. -/
def typicalFiber (c : ComponentLabel) : Set X := hμ.commonGood ∩ hμ.componentCode ⁻¹' {c}

theorem measurableSet_typicalFiber (c : ComponentLabel) : MeasurableSet (hμ.typicalFiber c) :=
  hμ.measurableSet_commonGood.inter (hμ.measurable_componentCode (measurableSet_singleton c))

private theorem read_mass {ρ : Measure X} [IsFiniteMeasure ρ] (hρ : PairInvariant t y ρ)
    {c : ComponentLabel} (hG : ∀ᵐ x ∂ρ, x ∈ hμ.typicalFiber c) (i : Finset ℕ) :
    ρ.real (testSet X i) = ρ.real univ * c i := by
  have h₁ : ∀ᵐ x ∂ρ, x ∈ (hμ.probe i).good := hG.mono fun _ hx => mem_iInter.mp hx.1 i
  have h₂ : (hμ.probe i).value =ᵐ[ρ] fun _ => c i := hG.mono fun _ hx => congrFun hx.2 i
  rw [← (hμ.probe i).read ρ hρ h₁, integral_congr_ae h₂, integral_const, smul_eq_mul]

/-- All finite invariant measures carried by a typical fibre are proportional.
This is a simultaneous statement about measures, not just a zero-one law for
each fixed Borel event on an event-dependent conull set of labels. -/
theorem eq_smul_of_typicalFiber {ρ ν : Measure X} [IsFiniteMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : PairInvariant t y ρ) (hν : PairInvariant t y ν) {c : ComponentLabel}
    (hGρ : ∀ᵐ x ∂ρ, x ∈ hμ.typicalFiber c) (hGν : ∀ᵐ x ∂ν, x ∈ hμ.typicalFiber c) :
    ρ = (ρ univ) • ν := by
  apply measure_ext_testSet
  intro i
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) ?_).mp ?_
  · exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  · rw [measureReal_ennreal_smul_apply, hμ.read_mass hρ hGρ, hμ.read_mass hν hGν,
      probReal_univ (μ := ν), one_mul, measureReal_def]

/-- A stationary probability carried by a typical fibre is ergodic. -/
theorem ergodic_of_typicalFiber {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : PairInvariant t y ν) {c : ComponentLabel} (hGν : ∀ᵐ x ∂ν, x ∈ hμ.typicalFiber c) :
    PairErgodic t y ν := by
  refine ⟨hν, fun s hs ht hy => ?_⟩
  have he := hμ.eq_smul_of_typicalFiber (hν.restrict hs ht hy) hν (ae_restrict_of_ae hGν) hGν
  have hz := congrArg (fun ρ : Measure X => ρ sᶜ) he
  have hz' : ν s * ν sᶜ = 0 := by
    simpa [Measure.restrict_apply hs.compl] using hz.symm
  exact mul_eq_zero.mp hz'

end PairInvariant
end E101.Stationary
