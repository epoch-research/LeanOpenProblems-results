import Submission.E101.Stationary.StableWeak

/-!
# Stable tests for laws over a fixed base

`StableLimit μ p l q` records both first marginals and convergence for **every**
Bochner-integrable `F : X → C(K, ℝ)` under `μ`. This uses the uniform norm on
`C(K, ℝ)`; no continuity in `X` is required. The proof estimates the error of
replacing `F` by a bounded continuous `G` by the same `L¹(μ)` error for every
joint law, including the limit.
-/

namespace E101.Stationary

open MeasureTheory Topology TopologicalSpace Filter Function
open scoped BoundedContinuousFunction

variable {X K ι : Type*} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K]

/-- Integral of the evaluation of a fiber test against a joint law. -/
noncomputable def stableIntegral (p : Measure (X × K)) (F : X → C(K, ℝ)) : ℝ :=
  ∫ z, F z.1 z.2 ∂p

/-- Fixed-first-marginal stable convergence. All tests use the **same** filter and limit law. -/
structure StableLimit (μ : Measure X) (p : ι → Measure (X × K)) (l : Filter ι)
    (q : Measure (X × K)) : Prop where
  fst_eq : ∀ i, (p i).fst = μ
  fst_limit : q.fst = μ
  tendsto_integral : ∀ F : X → C(K, ℝ), Integrable F μ →
    Tendsto (fun i ↦ stableIntegral (p i) F) l (𝓝 (stableIntegral q F))

/-- An a.e. strongly measurable test with a base-integrable uniform majorant suffices. -/
theorem StableLimit.tendsto_integral_of_dominated {μ : Measure X} {p : ι → Measure (X × K)}
    {q : Measure (X × K)} {l : Filter ι} (h : StableLimit μ p l q) {F : X → C(K, ℝ)}
    (hm : AEStronglyMeasurable F μ) {b : X → ℝ} (hb : Integrable b μ)
    (hbd : ∀ᵐ x ∂μ, ‖F x‖ ≤ b x) :
    Tendsto (fun i ↦ ∫ z, F z.1 z.2 ∂p i) l (𝓝 (∫ z, F z.1 z.2 ∂q)) :=
  h.tendsto_integral F (hb.mono' hm hbd)

variable [MetrizableSpace K] [BorelSpace K] {μ : Measure X} {p : Measure (X × K)}

/-- In particular the Bochner integral used by `stableIntegral` is not the default
value for a nonintegrable function: integrability of the fiber test suffices. -/
theorem integrable_eval_of_fst {F : X → C(K, ℝ)} (hF : Integrable F μ) (hp : p.fst = μ) :
    Integrable (fun z : X × K ↦ F z.1 z.2) p := by
  have hπ : MeasurePreserving Prod.fst p μ := ⟨measurable_fst, hp⟩
  apply (hπ.integrable_comp_of_integrable hF.norm).mono'
  · exact continuous_eval.comp_aestronglyMeasurable
      ((hF.aestronglyMeasurable.comp_measurePreserving hπ).prodMk
        measurable_snd.aestronglyMeasurable)
  · exact ae_of_all _ fun z ↦ (F z.1).norm_coe_le_norm z.2

/-- A closed-fiber constraint described by a nonnegative continuous penalty is
preserved if its expected violation tends to zero. No discontinuous indicator
test is needed. -/
theorem StableLimit.ae_zero_of_tendsto_penalty {r : ι → Measure (X × K)} {l : Filter ι} [l.NeBot]
    (h : StableLimit μ r l p) {F : X → C(K, ℝ)} (hF : Integrable F μ)
    (hn : ∀ x c, 0 ≤ F x c) (hz : Tendsto (fun i ↦ stableIntegral (r i) F) l (𝓝 0)) :
    ∀ᵐ z ∂p, F z.1 z.2 = 0 :=
  (integral_eq_zero_iff_of_nonneg (fun z : X × K ↦ hn z.1 z.2)
    (integrable_eval_of_fst hF h.fst_limit)).mp (tendsto_nhds_unique (h.tendsto_integral F hF) hz)

/-- The approximation estimate uniform in *all* laws with the given marginal. -/
theorem dist_stableIntegral_le {F G : X → C(K, ℝ)} (hF : Integrable F μ) (hG : Integrable G μ)
    (hp : p.fst = μ) : dist (stableIntegral p F) (stableIntegral p G) ≤ ∫ x, ‖F x - G x‖ ∂μ := by
  have hπ : MeasurePreserving Prod.fst p μ := ⟨measurable_fst, hp⟩
  have hsub := (integrable_eval_of_fst hF hp).sub (integrable_eval_of_fst hG hp)
  rw [dist_eq_norm, stableIntegral, stableIntegral, ← integral_sub (integrable_eval_of_fst hF hp)
    (integrable_eval_of_fst hG hp)]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, ‖F z.1 - G z.1‖ ∂p := integral_mono hsub.norm
      (hπ.integrable_comp_of_integrable (hF.sub hG).norm) fun z ↦
        (F z.1 - G z.1).norm_coe_le_norm z.2
    _ = _ := by
      have h := (hF.sub hG).norm.aestronglyMeasurable
      rw [← hπ.map_eq] at h ⊢
      exact (integral_map measurable_fst.aemeasurable h).symm

/-- Weak convergence on a compatible Polish product upgrades to stable convergence
when the first marginals are fixed. The filter need not be sequential. -/
theorem stableLimit_of_tendsto [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
    [IsFiniteMeasure μ] {l : Filter ι} {r : ι → ProbabilityMeasure (X × K)}
    {q : ProbabilityMeasure (X × K)} (hr : ∀ i, (r i : Measure (X × K)).fst = μ)
    (hq : (q : Measure (X × K)).fst = μ) (hw : Tendsto r l (𝓝 q)) :
    StableLimit μ (fun i ↦ (r i : Measure (X × K))) l (q : Measure (X × K)) := by
  refine ⟨hr, hq, fun F hF ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨G, herr, hG⟩ := hF.exists_boundedContinuous_integral_sub_le
    (show 0 < ε / 3 by positivity)
  let g : (X × K) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : X × K ↦ G z.1 z.2)
    (continuous_eval.comp ((G.continuous.comp continuous_fst).prodMk continuous_snd))
    ‖G‖ fun z ↦ ((G z.1).norm_coe_le_norm z.2).trans (G.norm_coe_le_norm z.1)
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)] with i hi
  change dist (stableIntegral (r i) G) (stableIntegral q G) < ε / 3 at hi
  refine (dist_triangle4_right _ _ (stableIntegral (r i) G) (stableIntegral q G)).trans_lt ?_
  have hi' := (dist_stableIntegral_le hF hG (hr i)).trans herr
  have hq' := (dist_stableIntegral_le hF hG hq).trans herr
  linarith

end E101.Stationary
