import Submission.E101.Stationary.StableMap

/-!
# Identification and invariance of stable limits

Bounded stable tests already separate finite joint laws. A useful consequence
is that vanishing rerooting defects pass to exact invariance, even when the
rerooting is not continuous on the product in a chosen Polish presentation.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Filter Function
open scoped BoundedContinuousFunction

variable {X K ι : Type*} [MeasurableSpace X] [StandardBorelSpace X] [TopologicalSpace K]
  [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Bounded strongly measurable fiber tests determine the *joint measure*. -/
theorem eq_of_bounded_stableIntegral_eq {q r : Measure (X × K)} [IsFiniteMeasure q] [IsFiniteMeasure r]
    (heq : ∀ F : X → C(K, ℝ), StronglyMeasurable F → (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) →
      stableIntegral q F = stableIntegral r F) : q = r := by
  let := upgradeStandardBorel X
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F := f.toContinuousMap.curry
  exact heq F F.continuous.stronglyMeasurable ⟨‖f‖, fun x ↦
    ((F x).norm_le (norm_nonneg f)).mpr fun c ↦ f.norm_coe_le_norm (x, c)⟩

variable {μ : Measure X} [IsFiniteMeasure μ] {p : ι → Measure (X × K)} {q r : Measure (X × K)}
  {l : Filter ι} [l.NeBot] [IsFiniteMeasure q]

/-- Stable limits of finite laws on a nontrivial filter are unique. -/
theorem StableLimit.unique [IsFiniteMeasure r] (hq : StableLimit μ p l q) (hr : StableLimit μ p l r) :
    q = r := by
  apply eq_of_bounded_stableIntegral_eq
  rintro F hm ⟨M, hM⟩
  have hF := (integrable_const (μ := μ) M).mono' hm.aestronglyMeasurable (ae_of_all _ hM)
  exact tendsto_nhds_unique (hq.tendsto_integral F hF) (hr.tendsto_integral F hF)

/-- To prove invariance of the limit it suffices to bound the rerooting defect
of the approximants on bounded tests. Apply this theorem separately to each
group element; no further subsequence is taken. -/
theorem StableLimit.measurePreserving_of_tendsto_defect [Nonempty K] (h : StableLimit μ p l q)
    {b : X → X} (hb : MeasurePreserving b μ μ) {T : X → C(K, K)}
    (hT : ∀ c, Measurable fun x ↦ T x c)
    (hdef : ∀ F : X → C(K, ℝ), StronglyMeasurable F → (∃ M : ℝ, ∀ x, ‖F x‖ ≤ M) →
      Tendsto (fun i ↦ stableIntegral ((p i).map (skewMap b T)) F - stableIntegral (p i) F)
        l (𝓝 0)) : MeasurePreserving (skewMap b T) q q := by
  have hm := h.map hb.measurable hT
  rw [hb.map_eq] at hm
  refine ⟨measurable_skewMap hb.measurable hT, eq_of_bounded_stableIntegral_eq ?_⟩
  rintro F hF ⟨M, hM⟩
  have hi := (integrable_const (μ := μ) M).mono' hF.aestronglyMeasurable (ae_of_all _ hM)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hm.tendsto_integral F hi).sub (h.tendsto_integral F hi))
    (hdef F hF ⟨M, hM⟩))

end E101.Stationary
