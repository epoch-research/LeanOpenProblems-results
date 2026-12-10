import Submission.HNWork.ReconstructAverage

/-! # A continuous stationary simplex-valued field in the coloring Hilbert space -/
noncomputable section
open Set Filter Function MeasureTheory Topology
open scoped ENNReal ComplexConjugate ComplexOrder InnerProductSpace BigOperators
namespace HNWork.Reconstruct
open HNWork.Stationary HNWork.Dual HNWork.Micro

private theorem continuous_cut (ν : Measure (X Ω)) [IsFiniteMeasure ν] : Continuous (cut ν) := by
  apply continuous_iff_seqContinuous.mpr
  intro s a hs
  have he := ae_all_iff.mpr fun n ↦ cut_ae ν (s n)
  apply l2_bounded _ _ _ 2
  · intro n; filter_upwards [he, cut_ae ν a] with χ hx ha
    simp only [Function.comp_apply,hx,ha]; by_cases h : χ ∈ Phys
    · simpa [h, ← one_add_one_eq_two] using norm_sub_le (e (s n) χ) (e a χ)
    · simp [h]
  · filter_upwards [he, cut_ae ν a] with χ hx ha
    simp only [Function.comp_apply,hx,ha]; by_cases h : χ ∈ Phys
    · simp only [indicator_of_mem h]
      exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp h)).continuousAt.tendsto.comp hs
    · simp [h]

private theorem dist_cut (ν : Measure (X Ω)) [IsFiniteMeasure ν] (a b : Ω) :
    dist (cut ν a) (cut ν b) = dist (cut ν (a-b)) (cut ν 0) := by
  simp only [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), L2.inner_def]
  congr 2
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (cut ν a) (cut ν b), Lp.coeFn_sub (cut ν (a-b)) (cut ν 0),
    cut_ae ν a, cut_ae ν b, cut_ae ν (a-b), cut_ae ν 0] with χ hl hr ha hb hd hz
  simp only [hl,hr, Pi.sub_apply, ha,hb,hd,hz]
  by_cases h : χ ∈ Phys
  · simp only [indicator_of_mem h, inner_self_eq_norm_sq_to_K, e_zero, ContinuousMap.one_apply]
    have he : e a χ - e b χ = (e (a-b) χ - 1) * e b χ := by
      rw [sub_mul, one_mul, ← ContinuousMap.mul_apply, ← e_add, sub_add_cancel]
    rw [he,norm_mul,norm_e,mul_one]
  · simp [h]

theorem uniformContinuous_cut (ν : Measure (X Ω)) [IsFiniteMeasure ν] : UniformContinuous (cut ν) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp ((continuous_cut ν).continuousAt (x := 0)) ε hε
  exact ⟨δ,hδ,fun a b hab ↦ by rw [dist_cut]; apply h; simpa [dist_eq_norm] using hab⟩

/-- Away from the diagonal, cutting away Haar leaves the Gram kernel unchanged. -/
theorem inner_cut_of_ne (ν : Measure (X Ω)) [IsFiniteMeasure ν] (hs : Split ν) {a b : Ω} (hab : b ≠ a) :
    ⟪cut ν a, cut ν b⟫_ℂ = coeff ν (b-a) := by
  classical
  obtain ⟨c,ρ,hν,hρ⟩ := hs
  have hh : (haar Ω).restrict Phys = 0 := Measure.restrict_eq_zero.mpr (by simpa using ae_iff.mp haar_ae_nonphys)
  have hr : ν.restrict Phys = ρ := by
    rw [hν,Measure.restrict_add, Measure.restrict_smul, hh, smul_zero, zero_add]
    exact Measure.restrict_eq_self_of_ae_mem hρ
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le ν (by rw [hν]; exact Measure.le_add_left le_rfl)
  have : IsFiniteMeasure (c • haar Ω) := isFiniteMeasure_of_le ν (by rw [hν]; exact Measure.le_add_right le_rfl)
  calc
    ⟪cut ν a, cut ν b⟫_ℂ = ∫ χ, Phys.indicator (e (b-a)) χ ∂ν := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [cut_ae ν a,cut_ae ν b] with χ ha hb
      rw [ha,hb]; by_cases h : χ ∈ Phys
      · simp only [indicator_of_mem h, e_sub_apply]; rfl
      · simp [h]
    _ = coeff ρ (b-a) := by rw [integral_indicator measurableSet_Phys,hr]; rfl
    _ = coeff ν (b-a) := by
      rw [hν, coeff, coeff, integral_add_measure, integral_smul_measure]
      · have he := coeff_haar (b-a); rw [if_neg (sub_ne_zero.mpr hab)] at he
        change (∫ x, e (b-a) x ∂ρ) = c.toReal • coeff (haar Ω) (b-a) + _
        simp [he]
      all_goals exact (e (b-a)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Algebraic sites are dense in the physical plane. -/
theorem dense_sites : Dense (↑(algebraicClosure ℚ ℂ) : Set ℂ) := by
  let S := closure (↑(algebraicClosure ℚ ℂ) : Set ℂ)
  have h (s t : ℝ) : (s:ℂ)+(t:ℂ)*Complex.I ∈ S := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun v ↦ (v:ℂ)+(t:ℂ)*Complex.I ∈ S) s
      (isClosed_closure.preimage (by fun_prop)); intro q
    apply (Rat.denseRange_cast (𝕜 := ℝ)).induction_on (p := fun v ↦ ((q:ℝ):ℂ)+(v:ℂ)*Complex.I ∈ S) t
      (isClosed_closure.preimage (by fun_prop)); intro r
    apply subset_closure; push_cast
    exact (algebraicClosure ℚ ℂ).add_mem ((algebraicClosure ℚ ℂ).algebraMap_mem q)
      ((algebraicClosure ℚ ℂ).mul_mem ((algebraicClosure ℚ ℂ).algebraMap_mem r) algClosure_I)
  intro z; simpa only [Complex.re_add_im] using h z.re z.im

def indicatorColor {k : ℕ} (i j : Fin k) : ℂ := if j = i then 1 else 0

def SplitIndicators {k : ℕ} {μ : ProbabilityMeasure (Coloring k)} (hμ : IsStationary μ) : Prop :=
  ∀ i : Fin k, Split (oneSiteSpectralMeasure hμ (indicatorColor i))

theorem SpectralClassification.indicators (hc : SpectralClassification) {k : ℕ}
    {μ : ProbabilityMeasure (Coloring k)} (hμ : IsStationary μ) : SplitIndicators hμ :=
  fun i ↦ hc _ (oneSiteSpectralMeasure_rotation hμ (indicatorColor i))

variable {k : ℕ} {μ : ProbabilityMeasure (Coloring k)}

/-- Common positive average, expressed by the actual continuous functions on the sample space. -/
def colorWindow (i : Fin k) (a : Ω) (n : ℕ) : C(Coloring k, ℂ) :=
  𝔼 j ∈ Finset.range (n+1), readSite (indicatorColor i) (a + tiny (n+j))

abbrev unitVector (μ : ProbabilityMeasure (Coloring k)) : ColorL2 μ :=
  ContinuousMap.toLp 2 (μ : Measure _) ℂ (1 : C(Coloring k, ℂ))

private lemma colorWindow_nonneg (i : Fin k) (a : Ω) (n : ℕ) :
    0 ≤ ContinuousMap.toLp 2 (μ : Measure _) ℂ (colorWindow i a n) := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [(colorWindow i a n).coeFn_toLp (p := 2) (𝕜 := ℂ) (μ : Measure _)] with c hc
  rw [Pi.zero_apply,hc]; unfold colorWindow
  simp only [Finset.expect, ContinuousMap.smul_apply, ContinuousMap.sum_apply, readSite, ContinuousMap.coe_mk]
  apply smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ ?_)
  simp only [indicatorColor]; split <;> norm_num

private lemma sum_colorWindow (a : Ω) (n : ℕ) : ∑ i : Fin k, colorWindow i a n = 1 := by
  classical
  simp only [colorWindow, ← Finset.expect_sum_comm]
  have he (z : Ω) : ∑ i : Fin k, readSite (indicatorColor i) z = 1 := by
    ext c; simp [ContinuousMap.sum_apply,readSite,indicatorColor]
  simp only [he]; exact Finset.expect_const ⟨0,by simp⟩ _

/-- The algebraic field and its actual cyclic model. -/
private theorem oneField (hμ : IsStationary μ) (hs : SplitIndicators hμ) (i : Fin k)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hw : ∀ᵐ χ ∂haar Ω, Tendsto (fun n ↦ windowPoly 0 (φ n) χ) atTop (𝓝 0)) :
    ∃ p : Ω → ColorL2 μ, UniformContinuous p ∧
      (∀ a, Tendsto (fun n ↦ ContinuousMap.toLp 2 (μ : Measure _) ℂ (colorWindow i a (φ n)))
        atTop (𝓝 (p a))) ∧ ∀ a (u : U), ⟪p a, p (a+u)⟫_ℂ = 0 := by
  let ν : Measure (X Ω) := oneSiteSpectralMeasure hμ (indicatorColor i)
  obtain ⟨W,hW⟩ := stationary_cyclicModel hμ (oneSiteVector μ (indicatorColor i))
  let I : Lp ℂ 2 ν →ₗᵢ[ℂ] ColorL2 μ := (Submodule.subtypeₗᵢ _).comp W.toLinearIsometry
  have hI (a : Ω) : I (ContinuousMap.toLp 2 ν ℂ (e a)) =
      ContinuousMap.toLp 2 (μ : Measure _) ℂ (readSite (indicatorColor i) a) :=
    (hW a).trans (shiftL2_oneSiteVector ..)
  refine ⟨fun a ↦ I (cut ν a), I.isometry.uniformContinuous.comp (uniformContinuous_cut ν), ?_, ?_⟩
  · intro a
    have he (n : ℕ) : I (ContinuousMap.toLp 2 ν ℂ (windowPoly a n)) =
        ContinuousMap.toLp 2 (μ : Measure _) ℂ (colorWindow i a n) := by
      change I (ContinuousMap.toLp 2 ν ℂ (𝔼 j ∈ Finset.range (n+1), e (a+tiny (n+j)))) = _
      simp only [colorWindow, Finset.expect, ← NNRat.cast_smul_eq_nnqsmul ℂ, map_smul, map_sum, hI]
    simpa only [Function.comp_def, he] using
      I.continuous.continuousAt.tendsto.comp (windows_cut ν (hs i) hφ hw a)
  · intro a u
    rw [I.inner_map_map, inner_cut_of_ne ν (hs i), add_sub_cancel_left]
    · exact coeff_colorIndicator_unit hμ i u
    · intro he
      have hu : (u:Ω) = 0 := add_eq_left.mp he
      have := unit_norm u; simp [hu] at this

/-- The continuous extension has a probability vector of weights at each physical site
(in the `L²` order), and zero inner product for every algebraic unit displacement. -/
theorem exists_field (hμ : IsStationary μ) (hs : SplitIndicators hμ) :
    ∃ p : Fin k → C(ℂ, ColorL2 μ), (∀ i x, 0 ≤ p i x) ∧
      (∀ x, ∑ i, p i x = unitVector μ) ∧ ∀ i x (u : U), ⟪p i x, p i (x+((u:Ω):ℂ))⟫_ℂ = 0 := by
  obtain ⟨φ,hφ,hw⟩ := exists_windows
  choose q hq ht hunit using fun i ↦ oneField hμ hs i hφ hw
  let p (i : Fin k) : C(ℂ, ColorL2 μ) :=
    ⟨dense_sites.extend (q i), (dense_sites.uniformContinuous_extend (hq i)).continuous⟩
  have he (i : Fin k) (a : Ω) : p i a = q i a := dense_sites.extend_of_ind (hq i) a
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i x
    apply dense_sites.denseRange_val.induction_on (p := fun z ↦ 0 ≤ p i z) x
      (isClosed_le continuous_const (p i).continuous)
    intro a; rw [he]; exact ge_of_tendsto' (ht i a) (fun n ↦ colorWindow_nonneg ..)
  · intro x
    apply dense_sites.denseRange_val.induction_on (p := fun z ↦ ∑ i, p i z = unitVector μ) x
      (isClosed_eq (by fun_prop) continuous_const)
    intro a; simp only [he]
    have ht' := tendsto_finsetSum Finset.univ fun i _ ↦ ht i a
    simp only [← map_sum, sum_colorWindow] at ht'
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  · intro i x u
    apply dense_sites.denseRange_val.induction_on (p := fun z ↦ ⟪p i z, p i (z+((u:Ω):ℂ))⟫_ℂ = 0) x
      (isClosed_eq (by fun_prop) continuous_const)
    intro a; change ⟪p i (a:ℂ), p i ((a+(u:Ω) : Ω):ℂ)⟫_ℂ = 0
    rw [he,he]; exact hunit i a u

end HNWork.Reconstruct
