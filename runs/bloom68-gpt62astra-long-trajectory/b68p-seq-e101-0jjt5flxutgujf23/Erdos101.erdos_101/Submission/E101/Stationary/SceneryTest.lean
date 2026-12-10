import Submission.E101.Stationary.StableMeasurable

/-! # Specified stable tests with varying first marginals

Choose continuous approximants in the *uniform fiber norm* before choosing a
good sample. The countably many scalar approximation errors are ordinary L¹
base observations. They need not be continuous or bounded. No conclusion for
tests chosen after seeing the path is intended.
-/
namespace E101.Stationary.Scenery
open MeasureTheory Filter Topology TopologicalSpace Function
open scoped BoundedContinuousFunction ENNReal
noncomputable section
variable {X K J : Type*} [MeasurableSpace X] [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K]

/-- Package an unbundled Carathéodory test with a possibly unbounded L¹ majorant. -/
theorem integrable_test_of_envelope [Nonempty K] {μ : Measure X} (F : X → C(K, ℝ))
    (hm : ∀ c, Measurable fun x => F x c) {b : X → ℝ} (hb : Integrable b μ)
    (hbd : ∀ᵐ x ∂μ, ∀ c, ‖F x c‖ ≤ b x) : Integrable F μ := by
  refine hb.mono (stronglyMeasurable_fiberMap hm).aestronglyMeasurable ?_
  filter_upwards [hbd] with x hx
  exact ((F x).norm_le (norm_nonneg _)).mpr fun c => (hx c).trans (le_abs_self _)

variable [TopologicalSpace X] [BorelSpace X] [PolishSpace X]
  [MeasurableSpace K] [BorelSpace K]

/-- A sufficiency criterion *uniform in the sequences of laws*, not in the
reading. The errors `D` may be included in a countable list for the ergodic
subsequence theorem. `v` is the area of the window (not necessarily one). -/
theorem exists_goodBaseErrors (μ : Measure X) [IsFiniteMeasure μ] (F : J → X → C(K, ℝ))
    (hF : ∀ i, Integrable (F i) μ) :
    ∃ D : J → ℕ → X → ℝ, (∀ i m, Integrable (D i m) μ) ∧
      ∀ (p : ℕ → Measure (X × K)) [∀ n, IsFiniteMeasure (p n)] (r : Measure (X × K))
        [IsFiniteMeasure r] (v : ℝ≥0∞), v ≠ ∞ → r.fst = v • μ →
        (∀ f : (X × K) →ᵇ ℝ, Tendsto (fun n => ∫ z, f z ∂p n) atTop (𝓝 (∫ z, f z ∂r))) →
        (∀ i n, Integrable (F i) (p n).fst) →
        (∀ i m, Tendsto (fun n => ∫ x, D i m x ∂(p n).fst) atTop (𝓝 (v.toReal * ∫ x, D i m x ∂μ))) →
        ∀ i, Tendsto (fun n => stableIntegral (p n) (F i)) atTop (𝓝 (stableIntegral r (F i))) := by
  borelize C(K, ℝ)
  let δ (m : ℕ) := 1 / ((m : ℝ) + 1)
  have hδ (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  choose G herr hG using fun i m => (hF i).exists_boundedContinuous_integral_sub_le (hδ m)
  let D i m x := ‖F i x - G i m x‖
  refine ⟨D, fun i m => ((hF i).sub (hG i m)).norm, ?_⟩
  intro p _ r _ v hv hr hw hp he i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun m => v.toReal * δ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul v.toReal
  obtain ⟨m, hm⟩ := (ht.eventually_lt_const (show 0 < ε / 4 by positivity)).exists
  have hsmall : v.toReal * ∫ x, D i m x ∂μ < ε / 4 :=
    (mul_le_mul_of_nonneg_left (herr i m) ENNReal.toReal_nonneg).trans_lt hm
  let g : (X × K) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => G i m z.1 z.2)
    (continuous_eval.comp (((G i m).continuous.comp continuous_fst).prodMk continuous_snd))
    ‖G i m‖ fun z => ((G i m z.1).norm_coe_le_norm z.2).trans ((G i m).norm_coe_le_norm z.1)
  have hg := hw g
  change Tendsto (fun n => stableIntegral (p n) (G i m)) _ (𝓝 (stableIntegral r (G i m))) at hg
  filter_upwards [(he i m).eventually_lt_const hsmall, (Metric.tendsto_nhds.mp hg) (ε / 4) (by positivity)] with n hn hn'
  have h₁ := dist_stableIntegral_le (hp i n) ((G i m).integrable (p n).fst) (p := p n) rfl
  have hiF : Integrable (F i) (v • μ) := (hF i).smul_measure (ε := C(K, ℝ)) hv
  have hiG : Integrable (G i m) (v • μ) := (hG i m).smul_measure (ε := C(K, ℝ)) hv
  have h₂ := dist_stableIntegral_le (F := F i) (G := G i m) hiF hiG hr
  rw [integral_smul_measure, smul_eq_mul] at h₂
  change dist _ _ ≤ v.toReal * ∫ x, D i m x ∂μ at h₂
  exact (dist_triangle4_right _ _ (stableIntegral (p n) (G i m)) (stableIntegral r (G i m))).trans_lt
    (by linarith [h₁.trans_lt hn, h₂.trans_lt hsmall])

end
end E101.Stationary.Scenery
