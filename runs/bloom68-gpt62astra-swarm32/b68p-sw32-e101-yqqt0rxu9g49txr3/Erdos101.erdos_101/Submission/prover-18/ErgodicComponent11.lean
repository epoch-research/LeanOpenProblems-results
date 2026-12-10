import Submission.InvKernel11
import Submission.OrbitMean11
import Submission.ErgodicDense11

/-!
# An ergodic conditional distribution for countable groups and real translations

No pointwise ergodic theorem or amenability is required for the countable group result:
use the least-norm point in the `L²` convex hull of each generating indicator orbit.
The corresponding finite convex averages converge almost everywhere; the invariant kernel
pins the invariant limits to constants. Testing the restricted integral of an invariant
set on a countable generating class then proves ergodicity of almost every conditional law.
-/

namespace EC11

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal ProbabilityTheory

variable {X G : Type*} [mX : MeasurableSpace X]

private theorem restrict_real_eq_of_means (T : G → X → X)
    (μ : Measure X) [IsFiniteMeasure μ] (hp : ∀ g, MeasurePreserving (T g) μ μ)
    {s : Set X} (hs : MeasurableSet s) {r : ℝ}
    (q : ℕ → Finset G) (w : ℕ → G → ℝ) (hw₀ : ∀ n, ∀ g ∈ q n, 0 ≤ w n g)
    (hw₁ : ∀ n, ∑ g ∈ q n, w n g = 1)
    (hconv : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ∑ g ∈ q n, w n g *
        s.indicator (fun _ : X ↦ (1 : ℝ)) (T g x)) atTop (𝓝 r))
    {u : Set X} (hu : MeasurableSet u) (hi : ∀ g, T g ⁻¹' u =ᵐ[μ] u) :
    (μ.restrict u).real s = μ.real u * r := by
  classical
  let ρ := μ.restrict u
  have hρ (g : G) : MeasurePreserving (T g) ρ ρ := by
    simpa only [ρ, Measure.restrict_congr_set (hi g)] using (hp g).restrict_preimage hu
  let z (g : G) := (T g ⁻¹' s).indicator (fun _ : X ↦ (1 : ℝ))
  have hz (g : G) (x : X) : z g x = s.indicator (fun _ : X ↦ (1 : ℝ)) (T g x) := by
    by_cases hx : T g x ∈ s <;> simp [z, indicator, hx]
  have hmeas (g : G) : Measurable (z g) :=
    measurable_const.indicator ((hp g).measurable hs)
  have hint (g : G) : Integrable (z g) ρ :=
    (integrable_const _).indicator ((hp g).measurable hs)
  have heval (g : G) : ∫ x, z g x ∂ρ = ρ.real s := by
    simp [z, integral_indicator ((hp g).measurable hs), measureReal_def,
      (hρ g).measure_preimage hs.nullMeasurableSet]
  let f (n : ℕ) (x : X) := ∑ g ∈ q n, w n g * z g x
  have hb (n : ℕ) (x : X) : ‖f n x‖ ≤ 1 := by
    have hz01 (g : G) : 0 ≤ z g x ∧ z g x ≤ 1 := by
      by_cases hx : T g x ∈ s <;> simp [hz, indicator, hx]
    have hn : 0 ≤ f n x := Finset.sum_nonneg fun g hg ↦ mul_nonneg (hw₀ n g hg) (hz01 g).1
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc f n x ≤ ∑ g ∈ q n, w n g := Finset.sum_le_sum fun g hg ↦
          mul_le_of_le_one_right (hw₀ n g hg) (hz01 g).2
      _ = 1 := hw₁ _
  have hfi (n : ℕ) : ∫ x, f n x ∂ρ = ρ.real s := by
    simp only [f, integral_finsetSum (q n) (fun g _ ↦ (hint g).const_mul _),
      integral_const_mul, heval, ← Finset.sum_mul, hw₁, one_mul]
  have htend : Tendsto (fun n ↦ ∫ x, f n x ∂ρ) atTop (𝓝 (∫ _x : X, r ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    · intro n
      exact (Finset.measurable_fun_sum _ fun g _ ↦ measurable_const.mul (hmeas g)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n ↦ ae_of_all _ (hb n)
    · filter_upwards [ae_restrict_of_ae (s := u) hconv] with x hx
      simpa only [f, hz] using hx
  simpa [ρ, hfi, integral_const, smul_eq_mul] using
    (tendsto_nhds_unique (f := fun n ↦ ∫ x, f n x ∂ρ) (by simpa only [hfi] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ.real s) atTop (𝓝 (ρ.real s)))) htend)

/-- Almost every conditional law is an ergodic pmp probability for the countable action. -/
theorem ae_ergodic_components [Group G] [Countable G] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X → X)
    (h1 : ∀ x, T 1 x = x) (hmul : ∀ g h x, T g (T h x) = T (g*h) x)
    (hp : ∀ g, MeasurePreserving (T g) μ μ) :
    ∀ᵐ x ∂μ, (∀ g, MeasurePreserving (T g) (invKernel T μ x) (invKernel T μ x)) ∧
      AEActionErgodic T (invKernel T μ x) := by
  classical
  obtain ⟨C,hCc,hCπ,hCgen⟩ := exists_countable_generating_pi (Ω := X)
  have hCm (s : Set X) (hs : s ∈ C) : MeasurableSet s :=
    hCgen.ge _ (MeasurableSpace.measurableSet_generateFrom hs)
  have htests : ∀ᵐ x ∂μ, ∀ s ∈ C, ∀ u, MeasurableSet u →
      (∀ g, T g ⁻¹' u =ᵐ[invKernel T μ x] u) →
      ((invKernel T μ x).restrict u).real s =
        (invKernel T μ x).real u * (invKernel T μ x).real s := by
    apply (ae_ball_iff hCc).2
    intro s hs
    obtain ⟨h, hh, hi, q, w, hw₀, hw₁, hconv⟩ :=
      exists_invariant_orbit_mean μ T h1 hmul hp (hCm s hs)
    filter_upwards [ae_preserves T μ hp, ae_pinned T μ hh hi,
      ae_transfer T μ hconv] with x hx hpx hcx
    have havg := hcx.mp (hpx.mono fun y hy hc ↦ hy ▸ hc)
    have hval := restrict_real_eq_of_means T (invKernel T μ x) hx (hCm s hs)
      q w hw₀ hw₁ havg (u := univ) .univ (fun _ ↦ by simp)
    rw [Measure.restrict_univ, show (invKernel T μ x).real univ = 1 by simp [measureReal_def], one_mul] at hval
    intro u hu hui
    rw [hval]
    exact restrict_real_eq_of_means T _ hx (hCm s hs) q w hw₀ hw₁ havg hu hui
  filter_upwards [ae_preserves T μ hp, htests] with x hx hxt
  refine ⟨hx, ?_⟩
  let ρ := invKernel T μ x
  intro u hu hui
  have hres : ρ.restrict u = ρ u • ρ := by
    apply MeasureTheory.ext_of_generate_finite C hCgen hCπ
    · intro s hs
      apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (by
        rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).1
      simpa [ρ, measureReal_def, Measure.smul_apply, ENNReal.toReal_mul] using hxt s hs u hu hui
    · simp
  have hm := congrArg (fun ν : Measure X ↦ ν u) hres
  simp only [Measure.restrict_apply hu, inter_self, Measure.smul_apply, smul_eq_mul] at hm
  by_cases hu₀ : ρ u = 0
  · exact Or.inl hu₀
  · exact Or.inr ((prob_compl_eq_zero_iff hu).2
      ((ENNReal.mul_eq_left hu₀ (measure_ne_top _ _)).1 hm.symm))

/-- Additively written version, useful for translation actions. -/
theorem ae_ergodic_components_add [AddGroup G] [Countable G] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X → X)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ g h x, T (g+h) x = T g (T h x))
    (hp : ∀ g, MeasurePreserving (T g) μ μ) :
    ∀ᵐ x ∂μ, (∀ g, MeasurePreserving (T g) (invKernel T μ x) (invKernel T μ x)) ∧
      AEActionErgodic T (invKernel T μ x) := by
  let : Countable (Multiplicative G) := (inferInstance : Countable G)
  exact ae_ergodic_components μ (fun g : Multiplicative G ↦ T g.toAdd) h0
    (fun g h x ↦ (hadd g.toAdd h.toAdd x).symm) hp

/-- Conditional law for translations, conditioned only on the countable rational subgroup. -/
noncomputable abbrev planeKernel [StandardBorelSpace X] (T : ℝ × ℝ → X → X)
    (μ : Measure X) [IsFiniteMeasure μ] := invKernel (fun q : ℚ × ℚ ↦ T (q.1, q.2)) μ

/-- Full Euclidean translation ergodic decomposition for jointly Borel actions;
no prior choice of a Polish action model or ergodicity under the lattice is necessary. -/
theorem ae_plane_components [StandardBorelSpace X] (T : ℝ × ℝ → X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] (hm : Measurable T.uncurry)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a + b) x = T a (T b x))
    (hp : ∀ q : ℚ × ℚ, MeasurePreserving (T (q.1, q.2)) μ μ) :
    ∀ᵐ x ∂μ, (∀ t, MeasurePreserving (T t) (planeKernel T μ x) (planeKernel T μ x)) ∧
      AEActionErgodic T (planeKernel T μ x) := by
  let R (q : ℚ × ℚ) := T (q.1, q.2)
  have hR0 : ∀ x, R 0 x = x := by intro x; simpa [R] using (show T ((0 : ℝ), (0 : ℝ)) x = x from h0 x)
  have hRadd (a b : ℚ × ℚ) (x) : R (a+b) x = R a (R b x) := by
    simpa [R] using hadd ((a.1 : ℝ), (a.2 : ℝ)) (b.1, b.2) x
  filter_upwards [ae_ergodic_components_add μ R hR0 hRadd hp] with x hx
  exact pmp_ergodic_realPlane_borel hm h0 hadd hx.1 hx.2

/-- Barycenter formula under the original (not trimmed) base law. -/
theorem lintegral_invKernel [StandardBorelSpace X] (T : G → X → X) (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, f y ∂(invKernel T μ x) ∂μ = ∫⁻ y, f y ∂μ := by
  have hm : Measurable[invSigma T μ] (fun x ↦ ∫⁻ y, f y ∂invKernel T μ x) :=
    hf.lintegral_kernel
  rw [← lintegral_trim (invSigma_le T μ) hm,
    ← Measure.lintegral_bind (invKernel T μ).aemeasurable hf.aemeasurable,
    ProbabilityTheory.condExpKernel_comp_trim (invSigma_le T μ)]

/-- Strict test-mass selection on an arbitrary conull set. -/
theorem exists_invKernel_test [StandardBorelSpace X] (T : G → X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x)
    (f : X → ℝ≥0∞) (hf : Measurable f) {c : ℝ≥0∞} (hc : c < ∫⁻ y, f y ∂μ) :
    ∃ x, P x ∧ c < ∫⁻ y, f y ∂invKernel T μ x := by
  by_contra! h
  apply (not_le_of_gt hc)
  rw [← lintegral_invKernel T μ f hf]
  exact (lintegral_mono_ae (hP.mono h)).trans (by simp)

/-- Select an actual full stationary ergodic probability retaining a strict intensity bound,
a prescribed a.e. sample condition, and countably many integrable observable bounds. -/
theorem exists_ergodic_plane [StandardBorelSpace X] (T : ℝ × ℝ → X → X) (μ : Measure X)
    [IsProbabilityMeasure μ] (hm : Measurable T.uncurry)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ a b x, T (a+b) x = T a (T b x))
    (hp : ∀ t, MeasurePreserving (T t) μ μ) (f : X → ℝ≥0∞) (hf : Measurable f)
    {c : ℝ≥0∞} (hc : c < ∫⁻ y, f y ∂μ) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x)
    {ι : Type*} [Countable ι] (z : ι → X → ℝ) (hz : ∀ i, Integrable (z i) μ) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ (∀ t, MeasurePreserving (T t) ν ν) ∧
      AEActionErgodic T ν ∧ (∀ᵐ x ∂ν, P x) ∧ (∀ i, Integrable (z i) ν) ∧ c < ∫⁻ y, f y ∂ν := by
  let R (q : ℚ × ℚ) := T (q.1, q.2)
  have hall : ∀ᵐ x ∂μ, ∀ i, Integrable (z i) (invKernel R μ x) :=
    ae_all_iff.2 (fun i ↦ (hz i).condExpKernel_ae)
  obtain ⟨x, ⟨⟨hp', he⟩, hP', hI⟩, hmass⟩ := exists_invKernel_test R μ
    ((ae_plane_components T μ hm h0 hadd fun q ↦ hp _).and ((ae_transfer R μ hP).and hall))
    f hf hc
  exact ⟨planeKernel T μ x, inferInstance, hp', he, hP', hI, hmass⟩

end EC11
