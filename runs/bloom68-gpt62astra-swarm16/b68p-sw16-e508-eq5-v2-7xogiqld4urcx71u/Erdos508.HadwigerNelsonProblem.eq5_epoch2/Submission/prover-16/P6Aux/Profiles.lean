import Mathlib
import Submission.R5Match

/-! Weak-limit profiles for bounded color indicators, on ordinary measure spaces. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal MeasureTheory InnerProductSpace Topology

namespace HNProfile
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Weak-* test convergence against every `L¹` density; the weights live on the right. -/
def Tests (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ w : α → ℝ, Integrable w μ →
    Tendsto (fun n ↦ ∫ x, f n x * w x ∂μ) atTop (𝓝 (∫ x, g x * w x ∂μ))

/-- A color weight, including fractional weights that occur as weak limits. -/
structure UnitMass (μ : Measure α) (f : α → ℝ) : Prop where
  meas : AEStronglyMeasurable f μ
  range : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1

theorem UnitMass.bdd {f : α → ℝ} (hf : UnitMass μ f) : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 := by
  filter_upwards [hf.range] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

theorem UnitMass.test_integrable {f w : α → ℝ} (hf : UnitMass μ f) (hw : Integrable w μ) :
    Integrable (fun x ↦ f x * w x) μ := hw.bdd_mul hf.meas hf.bdd

theorem UnitMass.memLp [IsFiniteMeasure μ] {f : α → ℝ} (hf : UnitMass μ f) (p : ℝ≥0∞) :
    MemLp f p μ := MemLp.of_bound hf.meas 1 hf.bdd

theorem Tests.subseq {f : ℕ → α → ℝ} {g : α → ℝ} (h : Tests μ f g) {v : ℕ → ℕ}
    (hv : StrictMono v) : Tests μ (f ∘ v) g := fun w hw ↦ (h w hw).comp hv.tendsto_atTop

/-- A common weakly convergent subsequence in countably many Hilbert spaces. The spaces may
be different and the norm bounds need not be uniform across the spaces. -/
theorem weak_subseq {I : Type*} [Countable I] (E : I → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, TopologicalSpace.SeparableSpace (E i)]
    (a : (i : I) → ℕ → E i) (C : I → ℝ) (hb : ∀ i n, ‖a i n‖ ≤ C i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : (i : I) → E i, ∀ i, ‖b i‖ ≤ C i ∧
      ∀ v : E i, Tendsto (fun n ↦ ⟪a i (φ n), v⟫_ℝ) atTop (𝓝 ⟪b i, v⟫_ℝ) := by
  let K (i : I) : Set (WeakDual ℝ (E i)) := WeakDual.toStrongDual ⁻¹'
    Metric.closedBall (0 : StrongDual ℝ (E i)) (C i)
  have hK (i : I) : IsCompact (K i) := WeakDual.isCompact_closedBall _ _
  let (i : I) : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
  let (i : I) : TopologicalSpace.MetrizableSpace (K i) :=
    WeakDual.metrizable_of_isCompact ℝ (E i) (K i) (hK i)
  let u (n : ℕ) (i : I) : K i := ⟨StrongDual.toWeakDual (InnerProductSpace.toDual ℝ _ (a i n)), by
    change dist _ 0 ≤ C i
    simpa using hb i n⟩
  obtain ⟨b, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq u
  refine ⟨φ, hφ, fun i ↦ (InnerProductSpace.toDual ℝ _).symm (WeakDual.toStrongDual (b i).val), ?_⟩
  intro i
  constructor
  · have hb' := (b i).2
    change dist (WeakDual.toStrongDual (b i).val) 0 ≤ C i at hb'
    simpa using hb'
  · intro v
    have h := (WeakDual.eval_continuous (𝕜 := ℝ) v).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp ht) i))
    simpa [u, Function.comp_def, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_symm_apply] using h

/-- Truncation of an `L¹` test by bounded `L²` tests. -/
theorem exists_L2_test [IsFiniteMeasure μ] {w : α → ℝ} (hw : Integrable w μ)
    {ε : ℝ} (hε : 0 < ε) : ∃ v : α → ℝ, MemLp v 2 μ ∧ ∫ x, |w x - v x| ∂μ < ε := by
  let v (n : ℕ) (x : α) := max (-(n:ℝ)) (min (n:ℝ) (w x))
  have hm (n) : AEStronglyMeasurable (v n) μ := (aemeasurable_const.max
    (aemeasurable_const.min hw.1.aemeasurable)).aestronglyMeasurable
  have hb (n : ℕ) : MemLp (v n) 2 μ := by
    apply MemLp.of_bound (hm n) n
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left .., max_le (by simp) (min_le_left ..)⟩
  have hlim : Tendsto (fun n ↦ ∫ x, |w x - v n x| ∂μ) atTop (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x ↦ |w x|)
    · exact fun n ↦ (hw.1.sub (hm n)).norm
    · exact hw.norm
    · intro n; apply ae_of_all; intro x
      rw [Real.norm_eq_abs, abs_abs]
      dsimp [v]; have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      grind [abs_le', abs_of_nonneg, abs_of_nonpos]
    · apply ae_of_all; intro x
      have he : ∀ᶠ n : ℕ in atTop, |w x| ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      apply tendsto_const_nhds.congr' ; filter_upwards [he] with n hn
      obtain ⟨h₁,h₂⟩ := abs_le.mp hn
      simp [v,min_eq_right h₂,max_eq_right h₁]
  simp only [integral_zero] at hlim
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  exact ⟨v n, hb n, hn⟩

/-- Changing the `L¹` test has a uniform effect on all the bounded weights. -/
theorem UnitMass.pair_dist_le {f v w : α → ℝ} (hf : UnitMass μ f)
    (hv : Integrable v μ) (hw : Integrable w μ) :
    dist (∫ x, f x * v x ∂μ) (∫ x, f x * w x ∂μ) ≤ ∫ x, |v x - w x| ∂μ := by
  rw [Real.dist_eq, ← integral_sub (hf.test_integrable hv) (hf.test_integrable hw)]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((hf.test_integrable hv).sub (hf.test_integrable hw)).norm (hv.sub hw).norm ?_)
  filter_upwards [hf.range] with x hx
  change |f x * v x - f x * w x| ≤ _
  simpa only [← mul_sub, abs_mul, abs_of_nonneg hx.1] using
    (show |f x * v x - f x * w x| ≤ |v x - w x| from by
      rw [← mul_sub, abs_mul, abs_of_nonneg hx.1]; exact mul_le_of_le_one_left (abs_nonneg _) hx.2)

/-- On the `L∞` unit interval it suffices to test on the Hilbert space. -/
theorem tests_of_L2 [IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, UnitMass μ (f n)) (hg : UnitMass μ g)
    (ht : ∀ v : α → ℝ, MemLp v 2 μ → Tendsto (fun n ↦ ∫ x, f n x * v x ∂μ) atTop
      (𝓝 (∫ x, g x * v x ∂μ))) : Tests μ f g := by
  intro w hw
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨v,hv,herr⟩ := exists_L2_test hw (show 0 < ε/3 by positivity)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (ht v hv) (ε/3) (by positivity)
  have hvi := hv.integrable (by norm_num)
  refine ⟨N, fun n hn ↦ ?_⟩
  calc
    _ ≤ dist _ (∫ x, f n x * v x ∂μ) + dist _ _ := dist_triangle _ _ _
    _ ≤ _ + (dist _ (∫ x, g x * v x ∂μ) + dist _ _) := add_le_add_right (dist_triangle ..) _
    _ < ε := by
      have h₁ := (hf n).pair_dist_le hw hvi
      have h₂ := hg.pair_dist_le hw hvi
      rw [dist_comm] at h₂
      linarith [hN n hn]

/-- A real raw-function version of the `L²` pairing with one input in `Lp`. -/
lemma pair_toLp {f : α → ℝ} (hf : MemLp f 2 μ) (b : Lp ℝ 2 μ) :
    ⟪hf.toLp f, b⟫_ℝ = ∫ x, f x * b x ∂μ := by
  rw [L2.inner_def]; apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, mul_comm]

/-- The closed inequalities `0 ≤ f ≤ 1` pass to weak `L²` limits. -/
theorem unitMass_of_weak_limit [IsFiniteMeasure μ] {f : ℕ → α → ℝ}
    (hf : ∀ n, UnitMass μ (f n)) (g : Lp ℝ 2 μ)
    (h : ∀ v : Lp ℝ 2 μ, Tendsto (fun n ↦ ⟪((hf n).memLp 2).toLp (f n), v⟫_ℝ) atTop
      (𝓝 ⟪g, v⟫_ℝ)) : UnitMass μ g := by
  have hint (s : Set α) (hs : MeasurableSet s) : Tendsto (fun n ↦ ∫ x in s, f n x ∂μ)
      atTop (𝓝 (∫ x in s, g x ∂μ)) := by
    specialize h (indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ))
    simp only [real_inner_comm (indicatorConstLp ..) _, L2.inner_indicatorConstLp_one hs] at h
    apply h.congr; intro n
    exact setIntegral_congr_ae hs (((hf n).memLp 2).coeFn_toLp.mono (fun _ h _ ↦ h))
  have hpos : 0 ≤ᵐ[μ] (g : α → ℝ) := ae_nonneg_of_forall_setIntegral_nonneg
    ((Lp.memLp g).integrable (by norm_num)) fun s hs _ ↦ ge_of_tendsto (hint s hs)
      (.of_forall fun n ↦ setIntegral_nonneg_of_ae ((hf n).range.mono (fun _ hx ↦ hx.1)))
  have hupp : (g : α → ℝ) ≤ᵐ[μ] fun _ ↦ 1 := ae_le_of_forall_setIntegral_le
    ((Lp.memLp g).integrable (by norm_num)) (integrable_const 1) fun s hs _ ↦ le_of_tendsto (hint s hs)
      (.of_forall fun n ↦ integral_mono_ae (((hf n).memLp 1).integrable le_rfl).integrableOn
        (integrable_const 1).integrableOn (ae_restrict_of_ae ((hf n).range.mono (fun _ hx ↦ hx.2))))
  exact ⟨Lp.aestronglyMeasurable g, hpos.and hupp⟩

/-- Extract simultaneous profiles on finitely or countably many finite-measure domains. In
particular `I` may index both local windows and color labels. For ordinary Euclidean Borel
domains `IsSeparable (μ i)` follows from the countably generated σ-algebra. -/
theorem exists_tests_subseq {I : Type*} [Countable I] (X : I → Type*)
    [∀ i, MeasurableSpace (X i)] (μ : (i : I) → Measure (X i))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsSeparable (μ i)]
    (f : (i : I) → ℕ → X i → ℝ) (hf : ∀ i n, UnitMass (μ i) (f i n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : (i : I) → X i → ℝ,
      ∀ i, UnitMass (μ i) (b i) ∧ Tests (μ i) (f i ∘ φ) (b i) := by
  classical
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let E (i : I) := Lp ℝ 2 (μ i)
  let a (i : I) (n : ℕ) : E i := ((hf i n).memLp 2).toLp (f i n)
  let C (i : I) := (eLpNorm (fun _ : X i ↦ (1 : ℝ)) 2 (μ i)).toReal
  have hb (i n) : ‖a i n‖ ≤ C i := by
    rw [show ‖a i n‖ = (eLpNorm (f i n) 2 (μ i)).toReal from Lp.norm_toLp ..]
    apply ENNReal.toReal_mono (memLp_const (μ := μ i) (p := 2) (1:ℝ)).2.ne
    apply eLpNorm_mono_ae; simpa using (hf i n).bdd
  obtain ⟨φ, hφ, g, hg⟩ := weak_subseq (fun i ↦ Lp ℝ 2 (μ i)) (fun i n ↦ ((hf i n).memLp 2).toLp (f i n)) C hb
  refine ⟨φ, hφ, fun i ↦ (g i : X i → ℝ), fun i ↦ ?_⟩
  have gg : UnitMass (μ i) (g i) := unitMass_of_weak_limit (fun n ↦ hf i (φ n)) _ (hg i).2
  refine ⟨gg, tests_of_L2 (fun n ↦ hf i (φ n)) gg (fun v hv ↦ ?_)⟩
  have hw := (hg i).2 (hv.toLp v)
  have hh (u : E i) : ⟪u, hv.toLp v⟫_ℝ = ∫ x, u x * v x ∂(μ i) := by
    rw [real_inner_comm, pair_toLp]; simp only [mul_comm]
  simp only [hh] at hw
  refine hw.congr (fun n ↦ integral_congr_ae ?_)
  exact ((hf i (φ n)).memLp 2).coeFn_toLp.mono fun x hx ↦ congrArg (· * v x) hx

lemma Tests.setIntegral {f : ℕ → α → ℝ} {g : α → ℝ} (h : Tests μ f g) {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    Tendsto (fun n ↦ ∫ x in s, f n x ∂μ) atTop (𝓝 (∫ x in s, g x ∂μ)) := by
  specialize h (s.indicator (fun _ ↦ 1)) ((integrableOn_const hμs).integrable_indicator hs)
  simpa only [← Set.indicator_mul_right, mul_one, integral_indicator hs] using h

/-- If all finite-vector approximants have total mass one a.e., so does their simultaneous
limit. This also applies when the original functions are subsequenced. -/
theorem sum_eq_one_of_tests [Fintype ι] [IsFiniteMeasure μ] {f : ι → ℕ → α → ℝ}
    {g : ι → α → ℝ} (hf : ∀ i n, UnitMass μ (f i n)) (hg : ∀ i, UnitMass μ (g i))
    (ht : ∀ i, Tests μ (f i) (g i)) (hpart : ∀ n, ∀ᵐ x ∂μ, ∑ i, f i n x = 1) :
    ∀ᵐ x ∂μ, ∑ i, g i x = 1 := by
  classical
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun _ ↦ 1) (integrable_finsetSum _
    (fun i _ ↦ ((hg i).memLp 1).integrable le_rfl)) (integrable_const 1) fun s hs hm ↦ ?_
  rw [integral_finsetSum _ (fun i _ ↦ (((hg i).memLp 1).integrable le_rfl).integrableOn)]
  have h₁ := tendsto_finsetSum Finset.univ (fun i _ ↦ (ht i).setIntegral hs hm.ne)
  refine tendsto_nhds_unique h₁ (tendsto_const_nhds.congr (fun n ↦ ?_))
  rw [← integral_finsetSum _ (fun i _ ↦ (((hf i n).memLp 1).integrable le_rfl).integrableOn)]
  exact setIntegral_congr_ae hs ((hpart n).mono (fun _ hx _ ↦ hx.symm))

end HNProfile
