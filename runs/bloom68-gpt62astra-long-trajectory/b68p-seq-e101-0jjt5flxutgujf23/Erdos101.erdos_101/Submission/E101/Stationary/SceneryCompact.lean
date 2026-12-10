import Submission.E101.Stationary.Stable

/-! # Tools for compactness with an empirical microscopic marginal

Only the **spatial** coordinate has a fixed marginal (after interpolation).
A compatible compact presentation of a standard Borel microscopic base is a
proof device; no rerooting or reading is assumed continuous in this topology.
-/

namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology Function
open scoped ProbabilityTheory BoundedContinuousFunction ENNReal
noncomputable section

private theorem presentation_of_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [BorelSpace Y] [CompactSpace Y] [MetrizableSpace Y] (e : X ≃ᵐ Y) :
    ∃ _ : TopologicalSpace X, BorelSpace X ∧ CompactSpace X ∧ MetrizableSpace X := by
  let : TopologicalSpace X := .induced e inferInstance
  have hi : IsInducing e := ⟨rfl⟩
  exact ⟨inferInstance, e.measurableEmbedding.borelSpace hi,
    (e.toEquiv.toHomeomorphOfIsInducing hi).symm.compactSpace, (show IsEmbedding e from ⟨hi, e.injective⟩).metrizableSpace⟩

/-- This does not assert that any given topology is compact. Countably infinite
bases use `ℕ∞`, uncountable ones use Cantor space. -/
theorem compactPresentation (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    ∃ _ : TopologicalSpace X, BorelSpace X ∧ CompactSpace X ∧ MetrizableSpace X := by
  by_cases hc : Countable X
  · rcases finite_or_infinite X with h | h
    · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
      exact presentation_of_equiv (PolishSpace.Equiv.measurableEquiv e)
    · borelize ℕ∞
      exact presentation_of_equiv (PolishSpace.Equiv.measurableEquiv (nonempty_equiv_of_countable (α := X) (β := ℕ∞)).some)
  · exact presentation_of_equiv (PolishSpace.measurableEquivNatBoolOfNotCountable hc)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- A fixed countable determining list (in a compact presentation), used for
marginal identification and, with its specified pullbacks, for stationarity. -/
theorem ext_dense_tests {p r : Measure Y} [IsFiniteMeasure p] [IsFiniteMeasure r]
    (h : ∀ i, ∫ y, denseSeq C(Y, ℝ) i y ∂p = ∫ y, denseSeq C(Y, ℝ) i y ∂r) : p = r := by
  have hc (m : Measure Y) [IsFiniteMeasure m] : Continuous (fun f : C(Y, ℝ) => ∫ y, f y ∂m) := by
    have ht := (continuous_integral (μ := m) (G := ℝ)).comp (ContinuousMap.toLp 1 m ℝ).continuous
    exact ht.congr fun f => integral_congr_ae (ContinuousMap.coeFn_toLp m f)
  have hh := (denseRange_denseSeq C(Y, ℝ)).equalizer (hc p) (hc r) (funext h)
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => congrFun hh f.toContinuousMap

/-- Compact marked graphs on an entire s-finite spatial base. One kernel and
one extraction work on all finite restrictions. This uses the RN derivative of
the restriction relative to an equivalent probability; it is not an extraction
performed separately in each window. -/
theorem exists_spatial_kernel_subseq {Q : Type*} [MeasurableSpace Q] [StandardBorelSpace Q]
    (dq : Measure Q) [SFinite dq] [NeZero dq] [Nonempty Y] (u : ℕ → Q → Y) (hu : ∀ n, Measurable (u n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Q Y, IsMarkovKernel κ ∧
      ∀ (v : Measure Q) [IsFiniteMeasure v], v ≪ dq → ∀ F : Q → C(Y, ℝ), Integrable F v →
        Tendsto (fun n => ∫ q, F q (u (s n) q) ∂v) atTop (𝓝 (∫ q, ∫ y, F q y ∂κ q ∂v)) := by
  let k n := Kernel.deterministic (u n) (hu n)
  have (n : ℕ) : IsMarkovKernel (k n) := inferInstanceAs (IsMarkovKernel (Kernel.deterministic ..))
  obtain ⟨s, hs, κ, hκ, h⟩ := exists_stableLimit_kernel_subseq dq.toFinite k
  refine ⟨s, hs, κ, hκ, fun v _ hv F hF => ?_⟩
  have hv' := hv.trans (absolutelyContinuous_toFinite dq)
  have hi := (integrable_rnDeriv_smul_iff (f := F) hv').mpr hF
  have ht := h.tendsto_kernelIntegral (κ := fun n => k (s n)) hi
  simpa only [k, Kernel.deterministic_apply, integral_dirac, ContinuousMap.smul_apply,
    smul_eq_mul, integral_const_mul, integral_toReal_rnDeriv_mul hv'] using ht

end
end E101.Stationary.Scenery
