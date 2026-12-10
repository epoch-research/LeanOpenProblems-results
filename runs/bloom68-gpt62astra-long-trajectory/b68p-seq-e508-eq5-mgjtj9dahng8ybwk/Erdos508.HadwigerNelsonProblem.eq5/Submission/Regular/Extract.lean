import Submission.Regular.Basic

/-! # Subsequence extraction for the five spatial masks

We first use a finite measure equivalent to area. The bits are uniformly bounded in its
separable real `L²`, so a single subsequence converges weakly there for all five names.
Indicator tests detect the simplex constraints, and the uniform bound on the masks
extends convergence from `L²` tests to `L¹` tests.
-/

namespace Erdos508.Regular
open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

private theorem measurable_bit {c : Coloring} (hc : Measurable c) (i : Name) :
    Measurable (bit c i) :=
  Measurable.ite (measurableSet_eq_fun hc measurable_const) measurable_const measurable_const

private theorem bit_bounds (c : Coloring) (i : Name) (x : ℂ) : bit c i x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : c x = i <;> simp [bit, h]

private theorem norm_bit_le (c : Coloring) (i : Name) (x : ℂ) : ‖bit c i x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (bit_bounds c i x).1]
  exact (bit_bounds c i x).2

private theorem sum_bit (c : Coloring) (x : ℂ) : ∑ i : Name, bit c i x = 1 := by simp [bit]

/-- Apply sequential compactness in the product of the weak-star balls, using Riesz
representation to recover the five weak Hilbert-space limits. -/
private theorem hilbert_subsequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (u : ℕ → Name → H) (R : ℝ) (hu : ∀ n i, ‖u n i‖ ≤ R) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : Name → H, ∀ i g,
      Tendsto (fun n => ⟪u (s n) i, g⟫_ℝ) atTop (𝓝 ⟪v i, g⟫_ℝ) := by
  let K : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 R
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ H K hK
  let d : ℕ → Name → K := fun n i => ⟨StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ H) (u n i)),
    by simpa [K, Metric.mem_closedBall] using hu n i⟩
  obtain ⟨l, s, hs, hl⟩ := CompactSpace.tendsto_subseq d
  refine ⟨s, hs, fun i => (InnerProductSpace.toDual ℝ H).symm (l i).val.toStrongDual, ?_⟩
  intro i g
  rw [InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous g).comp continuous_subtype_val).continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp hl i)

/-- On a finite measure the Hilbert-space limit is represented by measurable functions
and can already be tested against every square-integrable function. -/
private theorem extract_L2 (μ : Measure ℂ) [IsFiniteMeasure μ]
    (c : ℕ → Coloring) (hc : ∀ n, Measurable (c n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ v : Name → Lp ℝ 2 μ, ∀ i (g : ℂ → ℝ), MemLp g 2 μ →
      Tendsto (fun n => ∫ x, g x * bit (c (s n)) i x ∂μ) atTop (𝓝 (∫ x, g x * v i x ∂μ)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have hm n i : MemLp (bit (c n) i) 2 μ :=
    MemLp.of_bound (measurable_bit (hc n) i).aestronglyMeasurable 1 (.of_forall (norm_bit_le _ _))
  let u n i := (hm n i).toLp (bit (c n) i)
  have hu n i : ∀ᵐ x ∂μ, ‖u n i x‖ ≤ 1 := by
    filter_upwards [(hm n i).coeFn_toLp] with x hx using hx ▸ norm_bit_le _ _ x
  obtain ⟨s, hs, v, hv⟩ := hilbert_subsequence u _
    (fun n i => Lp.norm_le_of_ae_bound zero_le_one (hu n i))
  refine ⟨s, hs, v, ?_⟩
  intro i g hg
  have hpair (w : Lp ℝ 2 μ) : ⟪w, hg.toLp g⟫_ℝ = ∫ x, g x * w x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [Real.inner_apply, hx, mul_comm]
  have hbits n : (∫ x, g x * u n i x ∂μ) = ∫ x, g x * bit (c n) i x ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hm n i).coeFn_toLp] with x hx using congrArg (g x * ·) hx
  simpa only [hpair, hbits] using hv i (hg.toLp g)

/-- Testing on measurable sets passes positivity, the upper bound, and the partition
identity to the weak limit. -/
private theorem limit_constraints {μ : Measure ℂ} [IsFiniteMeasure μ] {c : ℕ → Coloring}
    (hc : ∀ n, Measurable (c n)) {v : Name → Lp ℝ 2 μ}
    (hv : ∀ i (g : ℂ → ℝ), MemLp g 2 μ →
      Tendsto (fun n => ∫ x, g x * bit (c n) i x ∂μ) atTop (𝓝 (∫ x, g x * v i x ∂μ))) :
    (∀ i, ∀ᵐ x ∂μ, v i x ∈ Icc (0 : ℝ) 1) ∧ (∀ᵐ x ∂μ, ∑ i : Name, v i x = 1) := by
  have hs i (t : Set ℂ) (ht : MeasurableSet t) : Tendsto (fun n => ∫ x in t, bit (c n) i x ∂μ)
      atTop (𝓝 (∫ x in t, v i x ∂μ)) := by
    simpa only [← Set.indicator_mul_left, one_mul, integral_indicator ht] using
      hv i _ ((memLp_const (1 : ℝ)).indicator ht)
  have hi i : Integrable (fun x => v i x) μ := (Lp.memLp _).integrable (by norm_num)
  have hb n i : Integrable (bit (c n) i) μ := memLp_one_iff_integrable.mp <|
    MemLp.of_bound (measurable_bit (hc n) i).aestronglyMeasurable 1 (.of_forall (norm_bit_le _ _))
  constructor
  · intro i
    have hlo : 0 ≤ᵐ[μ] (fun x => v i x) :=
      ae_nonneg_of_forall_setIntegral_nonneg (hi i) fun t ht _ => ge_of_tendsto (hs i t ht)
        (.of_forall fun n => integral_nonneg fun x => (bit_bounds (c n) i x).1)
    have hhi : (fun x => v i x) ≤ᵐ[μ] (fun _ => 1) :=
      ae_le_of_forall_setIntegral_le (hi i) (integrable_const 1) fun t ht _ =>
        le_of_tendsto (hs i t ht) (.of_forall fun n =>
          integral_mono (hb n i).restrict (integrable_const 1) fun x => (bit_bounds (c n) i x).2)
    exact hlo.and hhi
  · apply Integrable.ae_eq_of_forall_setIntegral_eq (fun x => ∑ i : Name, v i x) (fun _ => (1 : ℝ))
      (integrable_finsetSum _ fun i _ => hi i) (integrable_const 1)
    intro t ht _
    rw [integral_finsetSum _ fun i _ => (hi i).restrict]
    have hsum n : (∑ i : Name, ∫ x in t, bit (c n) i x ∂μ) = ∫ _ in t, (1 : ℝ) ∂μ := by
      rw [← integral_finsetSum _ fun i _ => (hb n i).restrict]
      simp_rw [sum_bit]
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ => hs i t ht)
      (by simp only [hsum]; exact tendsto_const_nhds)

/-- Pairing with any mask of absolute value at most one is 1-Lipschitz on `L¹`. -/
private theorem lipschitz_pair {μ : Measure ℂ} {w : ℂ → ℝ} (hw : Measurable w)
    (hb : ∀ x, ‖w x‖ ≤ 1) : LipschitzWith 1 (fun f : Lp ℝ 1 μ => ∫ x, f x * w x ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  have h (a : Lp ℝ 1 μ) := (L1.integrable_coeFn a).mul_bdd hw.aestronglyMeasurable (.of_forall hb)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, L1.dist_eq_integral_dist, ← integral_sub (h f) (h g)]
  refine abs_integral_le_integral_abs.trans (integral_mono ((h f).sub (h g)).abs
    ((L1.integrable_coeFn f).sub (L1.integrable_coeFn g)).abs fun x => ?_)
  rw [← sub_mul, abs_mul, Real.dist_eq]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

/-- The convergence set is closed in `L¹` by uniform equicontinuity, and it contains
all simple functions, since the underlying measure is finite. -/
private theorem extend_L1 {μ : Measure ℂ} [IsFiniteMeasure μ] {w : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hw : ∀ n, Measurable (w n)) (hb : ∀ n x, ‖w n x‖ ≤ 1)
    (hv : Measurable v) (hbv : ∀ x, ‖v x‖ ≤ 1)
    (h2 : ∀ (g : ℂ → ℝ), MemLp g 2 μ →
      Tendsto (fun n => ∫ x, g x * w n x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ)))
    (g : ℂ → ℝ) (hg : Integrable g μ) :
    Tendsto (fun n => ∫ x, g x * w n x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ)) := by
  let A (n : ℕ) (f : Lp ℝ 1 μ) := ∫ x, f x * w n x ∂μ
  let B (f : Lp ℝ 1 μ) := ∫ x, f x * v x ∂μ
  have heq : Equicontinuous A := (LipschitzWith.uniformEquicontinuous A 1
    (fun n => lipschitz_pair (hw n) (hb n))).equicontinuous
  have hclosed := heq.isClosed_setOfPred_tendsto (l := atTop) (f := B) (lipschitz_pair hv hbv).continuous
  have hl : Tendsto (fun n => A n (hg.toL1 g)) atTop (𝓝 (B (hg.toL1 g))) := by
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 1) ENNReal.one_ne_top).induction_on
      (p := fun f => Tendsto (fun n => A n f) atTop (𝓝 (B f))) (hg.toL1 g) hclosed ?_
    intro f
    exact h2 _ (((Lp.simpleFunc.toSimpleFunc f).memLp_of_isFiniteMeasure 2 μ).ae_eq
      (Lp.simpleFunc.toSimpleFunc_eq_toFun f))
  have he (a : ℂ → ℝ) : (∫ x, hg.toL1 g x * a x ∂μ) = ∫ x, g x * a x ∂μ :=
    integral_congr_ae (hg.coeFn_toL1.mono fun x hx => congrArg (· * a x) hx)
  simpa only [A, B, he] using hl

/-- Every sequence of Borel colorings has a subsequence whose five bits converge
against every `L¹(volume)` test to Borel, pointwise unit-bounded masks. -/
theorem extract_masks (c : ℕ → Coloring) (hc : ∀ n, Measurable (c n)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ F : Masks, UnitMasks F ∧ Weak (fun n => bit (c (s n))) F := by
  let μ := (volume : Measure ℂ).toFinite
  obtain ⟨s, hs, v, hv⟩ := extract_L2 μ c hc
  obtain ⟨hb, ht⟩ := limit_constraints (fun n => hc (s n)) hv
  -- The `L²` representatives only satisfy the bounds a.e.; clip them everywhere.
  let F : Masks := fun i x => max 0 (min 1 (v i x))
  have hm i : Measurable (F i) :=
    measurable_const.max (measurable_const.min (Lp.stronglyMeasurable (v i)).measurable)
  have hF i x : F i x ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have heq i : F i =ᵐ[μ] fun x => v i x := by
    filter_upwards [hb i] with x hx
    simp only [F, min_eq_right hx.2, max_eq_right hx.1]
  have htotal : ∀ᵐ x ∂μ, ∑ i : Name, F i x = 1 := by
    filter_upwards [ae_all_iff.mpr heq, ht] with x hx htx
    exact (Finset.sum_congr rfl fun i _ => hx i).trans htx
  refine ⟨s, hs, F, ⟨hm, hF, by simpa only [μ, ae_toFinite] using htotal⟩, ?_⟩
  intro i g hg
  have h2 (a : ℂ → ℝ) (ha : MemLp a 2 μ) :
      Tendsto (fun n => ∫ x, a x * bit (c (s n)) i x ∂μ) atTop (𝓝 (∫ x, a x * F i x ∂μ)) := by
    have he : (∫ x, a x * F i x ∂μ) = ∫ x, a x * v i x ∂μ :=
      integral_congr_ae ((heq i).mono fun x hx => congrArg (a x * ·) hx)
    rw [he]
    exact hv i a ha
  have hbF x : ‖F i x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF i x).1]
    exact (hF i x).2
  -- Absorb the Radon–Nikodym derivative into the test to return to area measure.
  have hac : (volume : Measure ℂ) ≪ μ := absolutelyContinuous_toFinite _
  have h := extend_L1 (fun n => measurable_bit (hc (s n)) i) (fun n => norm_bit_le (c (s n)) i)
    (hm i) hbF h2 _ ((integrable_toReal_rnDeriv_mul_iff hac).mpr hg)
  simpa only [mul_assoc, integral_toReal_rnDeriv_mul hac] using h

end Erdos508.Regular
