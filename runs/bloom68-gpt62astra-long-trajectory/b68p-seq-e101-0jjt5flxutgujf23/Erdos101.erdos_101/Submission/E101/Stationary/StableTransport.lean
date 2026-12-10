import Submission.E101.Stationary.StableMap

/-!
# Kernel form of rerooting invariance

For an invertible measurable change of base the disintegration of the
pushforward can be written explicitly. Equality of joint laws yields equality
of the *measures* in the fibers almost everywhere, not just equality against a
particular test. A countable collection of rerootings uses one conull set.
-/

namespace E101.Stationary

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ProbabilityTheory

variable {X Y K L : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [TopologicalSpace L] [MetrizableSpace L] [MeasurableSpace L] [BorelSpace L]

/-- Transport a Markov kernel along an invertible base map and a family of
continuous maps on the fibers. The value at `y` is pushed from `b.symm y`. -/
noncomputable def transportKernel (κ : Kernel X K) [IsMarkovKernel κ] (b : X ≃ᵐ Y)
    (T : X → C(K, L)) (hT : ∀ c, Measurable fun x ↦ T x c) : Kernel Y L where
  toFun y := (κ (b.symm y)).map (T (b.symm y))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [Measure.map_apply (ContinuousMap.measurable _) hs]
    exact (Kernel.measurable_kernel_prodMk_left (κ := κ)
      ((measurable_skewMap b.measurable hT).snd hs)).comp b.symm.measurable

@[simp] theorem transportKernel_apply (κ : Kernel X K) [IsMarkovKernel κ] (b : X ≃ᵐ Y)
    (T : X → C(K, L)) (hT) (y : Y) :
    transportKernel κ b T hT y = (κ (b.symm y)).map (T (b.symm y)) := rfl

instance (κ : Kernel X K) [IsMarkovKernel κ] (b : X ≃ᵐ Y) (T : X → C(K, L)) (hT) :
    IsMarkovKernel (transportKernel κ b T hT) :=
  ⟨fun y ↦ Measure.isProbabilityMeasure_map (T (b.symm y)).measurable.aemeasurable⟩

/-- Transporting the joint law transports its disintegration as claimed. -/
theorem map_compProd_skewMap (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X K) [IsMarkovKernel κ]
    (b : X ≃ᵐ Y) (T : X → C(K, L)) (hT : ∀ c, Measurable fun x ↦ T x c) :
    (μ ⊗ₘ κ).map (skewMap b T) = (μ.map b) ⊗ₘ transportKernel κ b T hT := by
  have hm := measurable_skewMap b.measurable hT
  ext s hs
  rw [Measure.map_apply hm hs, Measure.compProd_apply (hm hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) b.measurable]
  apply lintegral_congr
  intro x
  rw [transportKernel_apply, b.symm_apply_apply, Measure.map_apply (T x).measurable
    (measurable_prodMk_left hs)]
  rfl

/-- Joint stationarity implies fiberwise equivariance a.e. for an invertible rerooting. -/
theorem ae_map_kernel_of_skewInvariant {μ : Measure X} [IsFiniteMeasure μ] (κ : Kernel X K)
    [IsMarkovKernel κ] (b : X ≃ᵐ X) (hb : MeasurePreserving b μ μ) (T : X → C(K, K))
    (hT : ∀ c, Measurable fun x ↦ T x c)
    (hinv : MeasurePreserving (skewMap b T) (μ ⊗ₘ κ) (μ ⊗ₘ κ)) :
    ∀ᵐ x ∂μ, (κ x).map (T x) = κ (b x) := by
  have heq := (map_compProd_skewMap μ κ b T hT).symm.trans hinv.map_eq
  rw [hb.map_eq] at heq
  have h := hb.quasiMeasurePreserving.tendsto_ae.eventually (Kernel.ae_eq_of_compProd_eq heq)
  filter_upwards [h] with x hx
  simpa only [transportKernel_apply, b.symm_apply_apply] using hx

/-- One conull set for all elements of a countable family of rerootings. -/
theorem ae_forall_map_kernel_of_skewInvariant {I : Type*} [Countable I] {μ : Measure X}
    [IsFiniteMeasure μ] (κ : Kernel X K) [IsMarkovKernel κ] (b : I → X ≃ᵐ X)
    (hb : ∀ i, MeasurePreserving (b i) μ μ) (T : I → X → C(K, K))
    (hT : ∀ i c, Measurable fun x ↦ T i x c)
    (hinv : ∀ i, MeasurePreserving (skewMap (b i) (T i)) (μ ⊗ₘ κ) (μ ⊗ₘ κ)) :
    ∀ᵐ x ∂μ, ∀ i, (κ x).map (T i x) = κ (b i x) :=
  ae_all_iff.mpr fun i ↦ ae_map_kernel_of_skewInvariant κ (b i) (hb i) (T i) (hT i) (hinv i)

end E101.Stationary
