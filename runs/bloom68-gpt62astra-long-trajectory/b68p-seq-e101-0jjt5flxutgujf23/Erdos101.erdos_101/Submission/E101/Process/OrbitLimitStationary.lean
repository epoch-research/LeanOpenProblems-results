import Submission.E101.Process.OrbitLimitCompact
import Submission.E101.Stationary.ErgComponent

/-! # Interface to stationary and ergodic lattice laws -/

namespace E101.Process.IsOrbitLimit
open MeasureTheory Filter TopologicalSpace
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {shift : (ℤ × ℤ) → X → X} {W : ℕ → Finset (ℤ × ℤ)} {hW : ∀ n, (W n).Nonempty}
  {x : ℕ → X} {s : ℕ → ℕ} {μ : ProbabilityMeasure X} (h : IsOrbitLimit shift W hW x s μ)

include h

/-- Both generator invariances for the *same* law. -/
theorem pairInvariant : Stationary.PairInvariant (shift (1, 0)) (shift (0, 1)) (μ : Measure X) :=
  ⟨h.invariant (1, 0), h.invariant (0, 1)⟩

/-- Optional ergodic selection, **after** weak extraction. One score can be
kept at least as large, and all tail hulls and finiteness of countably many
moments are retained. The component need not itself be a weak limit of the
orbit laws, and need not retain every numerical moment bound. -/
theorem exists_pairErgodic [MetrizableSpace X] [StandardBorelSpace X]
    {ι : Type*} [Countable ι] {count : ι → X → ℝ≥0∞} (hm : ∀ i, Measurable (count i))
    (hfin : ∀ i, ∫⁻ z, count i z ∂(μ : Measure X) < ∞) {score : X → ℝ}
    (hf : Integrable score (μ : Measure X)) :
    ∃ ν : ProbabilityMeasure X, Stationary.PairErgodic (shift (1, 0)) (shift (0, 1)) (ν : Measure X) ∧
      (∫ z, score z ∂(μ : Measure X)) ≤ (∫ z, score z ∂(ν : Measure X)) ∧
      (∀ N, (ν : Measure X).support ⊆ orbitTailClosure shift W x N) ∧
      (∀ i, ∫⁻ z, count i z ∂(ν : Measure X) < ∞) := by
  let H := h.pairInvariant
  have hulls := ae_all_iff.2 (fun N ↦ H.ae_component_of_ae (h.ae_mem_orbitTailClosure N))
  obtain ⟨c, ⟨he, hsrc, hcnt⟩, _, hscore⟩ := H.exists_component_ge_of_ae hf
    (H.ae_component_ergodic.and (hulls.and (H.ae_component_lintegral_lt_top hm hfin)))
  exact ⟨⟨H.componentKernel c, inferInstance⟩, he, hscore,
    fun N ↦ Measure.support_subset_of_isClosed isClosed_closure (hsrc N), hcnt⟩

end E101.Process.IsOrbitLimit
