import Mathlib

/-!
# Weak compactness at fixed first marginal

Give the base a compatible Polish topology. The family of all joint probabilities with
first marginal `μ` is closed (continuous projection) and tight: the first marginals
form a tight singleton and the second marginals live on a compact space. We use the
weak topology of `ProbabilityMeasure`, not a topology of pointwise kernel convergence.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Set Filter Function

variable {X K : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- The entire fixed-marginal family is compact in the weak topology. -/
theorem isCompact_fixedMarginal (μ : Measure X) [IsProbabilityMeasure μ] :
    IsCompact {p : ProbabilityMeasure (X × K) | (p : Measure (X × K)).fst = μ} := by
  let S := {p : ProbabilityMeasure (X × K) | (p : Measure (X × K)).fst = μ}
  have hclosed : IsClosed S := by
    let m : ProbabilityMeasure X := ⟨μ, inferInstance⟩
    have eqS : S = {p : ProbabilityMeasure (X × K) |
        p.map measurable_fst.aemeasurable = m} := by
      ext p
      change ((p.map measurable_fst.aemeasurable : ProbabilityMeasure X) : Measure X) =
        (m : Measure X) ↔ _
      exact ProbabilityMeasure.toMeasure_injective.eq_iff
    rw [eqS]
    exact isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  change IsCompact S
  rw [← hclosed.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk _ IsTightMeasureSet.of_compactSpace
  apply (isTightMeasureSet_singleton (μ := μ)).subset
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  exact hp

/-- Weakly convergent subsequence with its original first marginal. For the version
without a chosen topology on `X` and with measurable-in-base tests, see
`exists_stableLimit_subseq`. -/
theorem exists_weak_subseq_fixedMarginal (μ : Measure X) [IsProbabilityMeasure μ]
    (p : ℕ → ProbabilityMeasure (X × K)) (hp : ∀ n, (p n : Measure (X × K)).fst = μ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ q : ProbabilityMeasure (X × K),
      (q : Measure (X × K)).fst = μ ∧ Tendsto (p ∘ s) atTop (𝓝 q) := by
  obtain ⟨q, hq, s, hs, hlim⟩ := (isCompact_fixedMarginal (K := K) μ).tendsto_subseq hp
  exact ⟨s, hs, q, hq, hlim⟩

end E101.Stationary
