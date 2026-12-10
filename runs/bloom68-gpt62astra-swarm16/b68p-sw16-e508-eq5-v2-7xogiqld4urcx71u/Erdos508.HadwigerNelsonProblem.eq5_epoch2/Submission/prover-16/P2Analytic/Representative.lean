import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Submission.HN12.Radial

/-!
# Jointly measurable representatives of continuous real `Lp` families

The exceptional null set may depend on the parameter. No countability assumption on the
measurable space carrying `μ` is needed.
-/

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

namespace P2Analytic

/-- A continuous family of real `Lp` classes on a separable parameter space has a representative
measurable for the product σ-algebra that represents the class at **every** parameter. -/
theorem exists_jointlyMeasurable_Lp_rep {X Ω : Type*} [TopologicalSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (F : X → Lp ℝ p μ) (hF : Continuous F) :
    ∃ g : X × Ω → ℝ, Measurable g ∧ ∀ z, (fun ω ↦ g (z, ω)) =ᵐ[μ] F z := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ ↦ 0, measurable_const, fun z ↦ isEmptyElim z⟩
  let D (k : ℕ) := F (denseSeq X k)
  let ε (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ n
  have cover (n : ℕ) (z : X) : ∃ k, edist (D k) (F z) < ε n :=
    (denseRange_denseSeq X).exists_mem_open (s := F ⁻¹' Metric.eball (F z) (ε n))
      (Metric.isOpen_eball.preimage hF) ⟨z, Metric.mem_eball_self (ENNReal.pow_pos (by simp) _)⟩
  -- Select the first grid point giving this accuracy, so the index depends measurably on `z`.
  let I (n : ℕ) (z : X) := Nat.find (cover n z)
  have hI (n : ℕ) : Measurable (I n) :=
    measurable_find (cover n) fun k ↦
      (isOpen_lt (continuous_const.edist hF) continuous_const).measurableSet
  let a (n : ℕ) (w : X × Ω) : ℝ := D (I n w.1) w.2
  have hD : Measurable (fun w : ℕ × Ω ↦ D w.1 w.2) :=
    measurable_from_prod_countable_right fun k ↦ (Lp.stronglyMeasurable (D k)).measurable
  have ha (n : ℕ) : Measurable (a n) :=
    hD.comp (((hI n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun w ↦ limsup (fun n ↦ a n w) atTop, Measurable.limsup ha, ?_⟩
  intro z
  -- On this fiber the errors have summable Lp norms, hence summable pointwise norms a.e.
  let err (n : ℕ) : Ω → ℝ := ⇑(D (I n z)) - ⇑(F z)
  have herr (n : ℕ) : AEStronglyMeasurable (err n) μ :=
    (Lp.aestronglyMeasurable (D (I n z))).sub (Lp.aestronglyMeasurable (F z))
  have hn (n : ℕ) : eLpNorm (err n) p μ ≤ ε n := by
    change eLpNorm (⇑(D (I n z)) - ⇑(F z)) p μ ≤ ε n
    rw [← Lp.edist_def]
    exact (Nat.find_spec (cover n z)).le
  have hsum : ∑' n, eLpNorm (err n) p μ ≠ ∞ :=
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum hn) (by simp [ε])).ne
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top Fact.out herr hsum] with ω hω
  apply Tendsto.limsup_eq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hω.tendsto_atTop_zero

/-- Plane-parameterized `L²` specialization, in particular for any probability measure `μ`. -/
theorem exists_jointlyMeasurable_L2_rep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : ℂ → Lp ℝ 2 μ) (hF : Continuous F) :
    ∃ g : ℂ × Ω → ℝ, Measurable g ∧ ∀ z, (fun ω ↦ g (z, ω)) =ᵐ[μ] F z :=
  exists_jointlyMeasurable_Lp_rep F hF

end P2Analytic
