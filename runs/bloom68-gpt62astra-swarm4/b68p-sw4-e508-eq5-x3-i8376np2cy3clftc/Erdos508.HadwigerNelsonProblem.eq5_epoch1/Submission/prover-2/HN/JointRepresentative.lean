import Mathlib

/-! # Joint representatives for continuous real-valued `Lᵖ` families

The parameter space need only be separable with measurable open sets. Neither the sample
space nor its `Lᵖ` space is assumed separable. Agreement holds a.e. in the sample variable
**for each** parameter, not just for almost every parameter for a particular base measure.
-/

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

noncomputable section
namespace HNFormal.O5

variable {X : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Choose the first member of a fixed dense sequence whose image approximates `F x`.
The index is measurable even if the whole target space is not separable. -/
theorem exists_measurable_index {Y : Type*} [PseudoMetricSpace Y]
    {F : X → Y} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : X → ℕ, Measurable j ∧ ∀ x, dist (F (denseSeq X (j x))) (F x) < ε := by
  classical
  have H (x : X) : ∃ j, dist (F (denseSeq X j)) (F x) < ε :=
    (denseRange_denseSeq X).exists_mem_open (s := F ⁻¹' Metric.ball (F x) ε)
      (Metric.isOpen_ball.preimage hF) ⟨x, Metric.mem_ball_self hε⟩
  refine ⟨fun x ↦ Nat.find (H x), measurable_find H (fun j ↦ ?_), fun x ↦ Nat.find_spec (H x)⟩
  exact (isOpen_lt (continuous_const.dist hF) continuous_const).measurableSet

/-- A continuous family in real `Lᵖ`, for `1 ≤ p ≤ ∞`, has a jointly measurable
representative. The exceptional null set in the sample space may depend on the parameter. -/
theorem exists_joint_representative {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] {F : X → Lp ℝ p ν} (hF : Continuous F) :
    ∃ f : X × Ω → ℝ, Measurable f ∧ ∀ x, (fun ω ↦ f (x, ω)) =ᵐ[ν] ⇑(F x) := by
  classical
  choose j hj hjdist using fun n : ℕ ↦ exists_measurable_index hF
    (show 0 < ((1:ℝ)/2)^n by positivity)
  let v : ℕ → Lp ℝ p ν := fun m ↦ F (denseSeq X m)
  let a (n : ℕ) (z : X × Ω) : ℝ := v (j n z.1) z.2
  have M : Measurable (fun z : ℕ × Ω ↦ v z.1 z.2) :=
    measurable_from_prod_countable_right (fun m ↦ (Lp.stronglyMeasurable (v m)).measurable)
  have ma (n : ℕ) : Measurable (a n) :=
    M.comp (((hj n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun z ↦ liminf (fun n ↦ a n z) atTop, Measurable.liminf ma, fun x ↦ ?_⟩
  let d (n : ℕ) : Ω → ℝ := ⇑(v (j n x)) - ⇑(F x)
  have hd (n : ℕ) : AEStronglyMeasurable (d n) ν :=
    (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
  have hsum : ∑' n, eLpNorm (d n) p ν ≠ ∞ := by
    apply ne_of_lt
    calc ∑' n, eLpNorm (d n) p ν
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (((1:ℝ)/2)^n) := ENNReal.tsum_le_tsum fun n ↦ by
        change eLpNorm (⇑(v (j n x)) - ⇑(F x)) p ν ≤ _
        rw [← Lp.edist_def, edist_dist]
        exact ENNReal.ofReal_le_ofReal (hjdist n x).le
      _ < ∞ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          summable_geometric_two]; exact ENNReal.ofReal_lt_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp.out hd hsum] with ω hω
  apply Tendsto.liminf_eq
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm, d, a, Pi.sub_apply] using hω.tendsto_atTop_zero

end HNFormal.O5
