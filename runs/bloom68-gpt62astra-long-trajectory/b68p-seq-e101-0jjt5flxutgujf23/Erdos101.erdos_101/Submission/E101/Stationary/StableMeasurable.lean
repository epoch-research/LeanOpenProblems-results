import Submission.E101.Stationary.StableTest

/-!
# From Carathéodory tests to continuous-function-valued tests

On a nonempty compact metrizable domain, evaluations on a dense sequence distinguish
continuous maps. For Polish targets this gives a measurable embedding of the function
space into a countable product. In particular measurability in the base can be checked
one fiber argument at a time.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Filter Function

variable {X K L ι : Type*} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
  [MetrizableSpace K] [Nonempty K]

/-- A pointwise measurable family of continuous maps on a compact metric domain
is strongly measurable for the compact-open topology. -/
theorem stronglyMeasurable_fiberMap [TopologicalSpace L] [PolishSpace L] [MeasurableSpace L]
    [BorelSpace L] {T : X → C(K, L)} (hT : ∀ k, Measurable fun x ↦ T x k) :
    StronglyMeasurable T := by
  let := upgradeIsCompletelyMetrizable L
  borelize C(K, L)
  let e : C(K, L) → (ℕ → L) := fun f n ↦ f (denseSeq K n)
  have he : MeasurableEmbedding e := by
    apply Measurable.measurableEmbedding
    · exact measurable_pi_lambda _ fun n ↦ (continuous_eval_const (denseSeq K n)).measurable
    · intro f g h
      exact DFunLike.coe_injective ((denseRange_denseSeq K).equalizer f.continuous g.continuous h)
  exact (he.measurable_comp_iff.mp (measurable_pi_lambda _ fun n ↦ hT (denseSeq K n))).stronglyMeasurable

variable [MeasurableSpace K] {μ : Measure X} {p : ι → Measure (X × K)} {q : Measure (X × K)}
  {l : Filter ι}

/-- Unbundled test interface. Measurable in `x` for each `c`, continuous in `c` for
each `x`, and one integrable majorant, uniform in `c` for almost every `x`. -/
theorem StableLimit.tendsto_caratheodory (h : StableLimit μ p l q) {f : X → K → ℝ}
    (hm : ∀ c, Measurable fun x ↦ f x c) (hc : ∀ x, Continuous (f x))
    {b : X → ℝ} (hb : Integrable b μ) (hbd : ∀ᵐ x ∂μ, ∀ c, ‖f x c‖ ≤ b x) :
    Tendsto (fun i ↦ ∫ z, f z.1 z.2 ∂p i) l (𝓝 (∫ z, f z.1 z.2 ∂q)) := by
  let F : X → C(K, ℝ) := fun x ↦ ⟨f x, hc x⟩
  apply h.tendsto_integral F
  refine hb.mono (stronglyMeasurable_fiberMap (T := F) hm).aestronglyMeasurable ?_
  filter_upwards [hbd] with x hx
  exact ((F x).norm_le (norm_nonneg _)).mpr fun c ↦ (hx c).trans (le_abs_self _)

end E101.Stationary
