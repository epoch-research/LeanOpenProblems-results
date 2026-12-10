import Submission.E101.Stationary.SceneryInvariant

/-! # Standard Borel interface; the compact presentation is chosen in the proof -/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
noncomputable section
variable {X A K J : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [AddAction Site X] [MeasurableConstVAdd Site X]
  [TopologicalSpace A] [MetrizableSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]

/-- Topology-free varying-marginal compactness. The conull set precedes the
entire sequence of seed choices, which need not be measurable in the sample. -/
theorem exists_frozen_scenery [Countable J] (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicVAdd Site X μ]
    (T : Cocycle X K) (a : C(Plane,A)) (F : J → X → C(A × K,ℝ)) (hF : ∀ i, Integrable (F i) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) : ∀ᵐ x ∂μ, ∀ seed : ℕ → K,
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (X × K), IsMarkovKernel κ ∧ StationaryOver κ μ T ∧
        Passes R (fun n => T.frozen x (seed n)) s κ a F := by
  obtain ⟨t,hb,hc,hm⟩ := compactPresentation X
  filter_upwards [exists_frozen_compact μ ((pairErgodic_iff_z2 μ).mpr inferInstance) T a F hF hR] with x hx seed
  obtain ⟨s,hs,κ,hκ,hinv,-,hp⟩ := hx seed
  exact ⟨s,hs,κ,hκ,hinv,hp⟩

end
end E101.Stationary.Scenery
