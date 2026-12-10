import Submission.HNWork.MicroGrid

/-! # Bounded mixtures converge weakly to Gaussian-tower Haar (§4)

`mixture_tendsto_haar` uses only that the input probability gives `Phys` measure
zero. `mixture` is the uniform mixture of the pushforwards by `P (t n k)`;
the finite sample spaces and their multipliers are independent of the law.
`norm_t_le_two` and `P_unit_chord` apply to every sample, not just almost surely.
-/

noncomputable section
open Function Set Filter MeasureTheory Topology
open scoped BigOperators NNReal ENNReal
namespace HNWork.Micro
open HNWork.Stationary HNWork.Dual HNWork.GaussianTower

/-- The marginal at one multiplier. -/
def projectedLaw (μ : ProbabilityMeasure YΩ) (a : Ω) : ProbabilityMeasure (X B) :=
  μ.map (continuous_P a).measurable.aemeasurable

@[simp] theorem projectedLaw_toMeasure (μ : ProbabilityMeasure YΩ) (a : Ω) :
    (projectedLaw μ a : Measure (X B)) = (μ : Measure YΩ).map (P a) := rfl

/-- Used only if rotation invariance is separately available: both endpoints
of `P_unit_chord` then have exactly the marginal at `1`. -/
theorem map_P_unit (μ : Measure YΩ) (u : U) (hu : MeasurePreserving (dualRotate u) μ μ) :
    μ.map (P (u : Ω)) = μ.map (P 1) := by
  rw [show ⇑(P (u : Ω)) = P 1 ∘ dualRotate u from funext (P_unit u),
    ← Measure.map_map (continuous_P 1).measurable hu.measurable, hu.map_eq]

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- An actual finite probability mixture, allowing repeated scalings. -/
def uniformMixture (μ : ProbabilityMeasure YΩ) (a : ι → Ω) : ProbabilityMeasure (X B) :=
  ⟨(Fintype.card ι : ℝ≥0)⁻¹ • ∑ i, (projectedLaw μ (a i) : Measure (X B)), ⟨by
    simp only [Measure.smul_apply, Measure.finsetSum_apply, measure_univ, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ENNReal.smul_def, smul_eq_mul]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_one]⟩⟩

theorem uniformMixture_apply (μ : ProbabilityMeasure YΩ) (a : ι → Ω) {F : Set (X B)}
    (hF : MeasurableSet F) :
    (uniformMixture μ a : Measure (X B)) F =
      (Fintype.card ι : ℝ≥0)⁻¹ • ∑ i, (μ : Measure YΩ) (P (a i) ⁻¹' F) := by
  change (_ • ∑ i, (projectedLaw μ (a i) : Measure (X B))) F = _
  simp only [Measure.smul_apply, Measure.finsetSum_apply, projectedLaw_toMeasure,
    Measure.map_apply (continuous_P _).measurable hF]

theorem coeff_uniformMixture (μ : ProbabilityMeasure YΩ) (a : ι → Ω) (z : B) :
    coeff (uniformMixture μ a) z = ∫ x, 𝔼 i, e z (P (a i) x) ∂μ := by
  change (∫ y, e z y ∂((Fintype.card ι : ℝ≥0)⁻¹ • ∑ i, (projectedLaw μ (a i) : Measure (X B)))) = _
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure (fun i _ ↦
    (e z).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have he (i : ι) : (∫ y, e z y ∂(projectedLaw μ (a i))) = ∫ x, e z (P (a i) x) ∂μ :=
    integral_map (continuous_P _).measurable.aemeasurable (e z).continuous.aestronglyMeasurable
  simp_rw [he, Fintype.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum (f := fun i (x : YΩ) ↦ e z (P (a i) x)) Finset.univ
    (fun i _ ↦ ((e z).continuous.comp (continuous_P (a i))).integrable_of_hasCompactSupport
      (.of_compactSpace _))]
  simp [NNReal.smul_def, Complex.real_smul, div_eq_inv_mul]

def mixture (μ : ProbabilityMeasure YΩ) (n : ℕ) : ProbabilityMeasure (X B) := uniformMixture μ (t n)

/-- The pointwise integrand at a Gaussian frequency. -/
def projectedAverage (n : ℕ) (z : B) (x : YΩ) : ℂ := 𝔼 k : Sample n, e z (P (t n k) x)

@[fun_prop] theorem continuous_projectedAverage (n : ℕ) (z : B) : Continuous (projectedAverage n z) := by
  unfold projectedAverage
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ fun _ _ ↦ (e z).continuous.comp (continuous_P _)).div_const _

theorem projectedAverage_eq (n : ℕ) (z : B) (x : YΩ) :
    projectedAverage n z x = average n (scale (asΩ z) x) := by
  rw [average_eq]; apply Finset.expect_congr rfl; intro k _
  change e (t n k * asΩ z) x = e (asΩ z * t n k) x
  rw [mul_comm]

theorem projectedAverage_tendsto_zero (z : B) (hz : z ≠ 0) (x : YΩ) (hx : x ∉ Phys) :
    Tendsto (fun n ↦ projectedAverage n z x) atTop (𝓝 0) := by
  simp_rw [projectedAverage_eq]
  have hne : asΩ z ≠ 0 := fun h ↦ hz (asΩ_injective (h.trans (map_zero asΩ).symm))
  exact average_tendsto_zero _ (fun hc ↦ hx ((scale_mem_Phys_iff hne x).mp hc))

theorem coeff_mixture_tendsto_zero (μ : ProbabilityMeasure YΩ) (hμ : (μ : Measure YΩ) Phys = 0)
    (z : B) (hz : z ≠ 0) : Tendsto (fun n ↦ coeff (mixture μ n) z) atTop (𝓝 0) := by
  have hnp : ∀ᵐ x ∂(μ : Measure YΩ), x ∉ Phys := ae_iff.mpr (by simpa using hμ)
  have hd := tendsto_integral_of_dominated_convergence (μ := (μ : Measure YΩ))
    (F := fun n ↦ projectedAverage n z) (f := fun _ ↦ (0:ℂ)) (fun _ ↦ (1:ℝ))
    (fun n ↦ (continuous_projectedAverage n z).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun x ↦ by rw [projectedAverage_eq]; exact norm_average_le ..)
    (hnp.mono fun x hx ↦ projectedAverage_tendsto_zero z hz x hx)
  simpa only [mixture, coeff_uniformMixture, projectedAverage, integral_zero] using hd

/-- Fourier uniqueness (proved by Stone–Weierstrass in `Dual`) and compactness
make the coefficient map a topological embedding of probability measures. -/
theorem tendsto_of_coeff_tendsto {G : Type*} [AddCommGroup G] [Countable G]
    {J : Type*} {l : Filter J} {ρ : J → ProbabilityMeasure (X G)} {ν : ProbabilityMeasure (X G)}
    (h : ∀ g, Tendsto (fun j ↦ coeff (ρ j : Measure (X G)) g) l (𝓝 (coeff (ν : Measure (X G)) g))) : Tendsto ρ l (𝓝 ν) := by
  let f : ProbabilityMeasure (X G) → G → ℂ := fun p ↦ coeff (p : Measure (X G))
  have hc : Continuous f := continuous_pi fun g ↦ continuous_coeff_probability g
  have hi : Injective f := fun _ _ he ↦ ProbabilityMeasure.toMeasure_injective
    (Dual.measure_ext (fun g ↦ congrFun he g))
  exact (hc.isClosedEmbedding hi).isInducing.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr h)

/-- The target in the weak topology on probability measures is normalized Haar. -/
def haarB : ProbabilityMeasure (X B) := ⟨haar B, inferInstance⟩

/-- **Bounded micro-averaging**. No invariance of `μ` is assumed. -/
theorem mixture_tendsto_haar (μ : ProbabilityMeasure YΩ) (hμ : (μ : Measure YΩ) Phys = 0) :
    Tendsto (mixture μ) atTop (𝓝 haarB) := by
  apply tendsto_of_coeff_tendsto; intro z
  by_cases hz : z = 0
  · subst z; simp
  · change Tendsto _ _ (𝓝 (coeff (haar B) z))
    rw [coeff_haar_eq_zero_of_exists (exists_e_ne_one hz)]
    exact coeff_mixture_tendsto_zero μ hμ z hz

theorem limsup_mixture_closed_le (μ : ProbabilityMeasure YΩ) (hμ : (μ : Measure YΩ) Phys = 0)
    {F : Set (X B)} (hF : IsClosed F) :
    atTop.limsup (fun n ↦ (mixture μ n : Measure (X B)) F) ≤ haar B F :=
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (mixture_tendsto_haar μ hμ) hF

theorem eventually_mixture_closed_lt (μ : ProbabilityMeasure YΩ) (hμ : (μ : Measure YΩ) Phys = 0)
    {F : Set (X B)} (hF : IsClosed F) {c : ℝ≥0∞} (hc : haar B F < c) :
    ∀ᶠ n in atTop, (mixture μ n : Measure (X B)) F < c :=
  eventually_lt_of_limsup_lt ((limsup_mixture_closed_le μ hμ hF).trans_lt hc)

/-- Closed-event form with a *single* scaling at each sufficiently late stage.
The selected scaling may depend on the event. -/
theorem eventually_exists_projection_closed_lt (μ : ProbabilityMeasure YΩ)
    (hμ : (μ : Measure YΩ) Phys = 0) {F : Set (X B)} (hF : IsClosed F)
    {c : ℝ≥0∞} (hc : haar B F < c) :
    ∀ᶠ n in atTop, ∃ k : Sample n, (μ : Measure YΩ) (P (t n k) ⁻¹' F) < c := by
  filter_upwards [eventually_mixture_closed_lt μ hμ hF hc] with n hn
  by_contra! hall
  let N := Fintype.card (Sample n)
  have hsum : (N : ℝ≥0∞) * c ≤ ∑ k : Sample n, (μ : Measure YΩ) (P (t n k) ⁻¹' F) := by
    simpa [N, nsmul_eq_mul] using (Finset.sum_le_sum (s := Finset.univ) (fun k _ ↦ hall k))
  rw [mixture, uniformMixture_apply μ (t n) hF.measurableSet] at hn
  apply hn.not_ge
  calc c = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0∞) * c) := by
         rw [ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
           inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_one, one_mul]
       _ ≤ _ := by
         simp only [ENNReal.smul_def, smul_eq_mul]
         exact mul_le_mul_of_nonneg_left hsum zero_le

end HNWork.Micro
