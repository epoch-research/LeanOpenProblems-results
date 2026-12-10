import Submission.HNWork.Dual
import Submission.HNWork.Stationary

/-!
# Discrete spectral measures and stationary one-site correlations

We use polynomial windows rather than construct a combinatorial Følner sequence.
For a polynomial `p`, the positive-definite quadratic form gives a nonnegative
trigonometric density. Its coefficient at `a` is `f a` times the coefficient of
`|p|² dm`. The cone of representable coefficient families is closed (compactness
of probability measures). Stone–Weierstrass therefore allows arbitrary continuous
windows. Windows of integral one supported near the trivial character remove the
extra factor. No regularity of the kernel in a physical topology is required.
-/

noncomputable section
open Function Set Filter MeasureTheory Topology
open scoped NNReal ENNReal ComplexConjugate ComplexOrder InnerProductSpace

namespace HNWork.Dual

variable {A : Type*} [AddCommGroup A]

/-- The complex order here means real and nonnegative, not just nonnegative real part. -/
def IsPositiveDefinite (f : A → ℂ) : Prop :=
  ∀ (s : Finset A) (c : A → ℂ), 0 ≤ ∑ i ∈ s, ∑ j ∈ s, conj (c i) * c j * f (j - i)

/-- A stationary Gram matrix gives a positive-definite function, without any
completeness or countability assumption. -/
theorem isPositiveDefinite_of_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f : A → ℂ} (v : A → H) (hv : ∀ i j, ⟪v i, v j⟫_ℂ = f (j-i)) : IsPositiveDefinite f := by
  intro s c
  have h : 0 ≤ ⟪∑ i ∈ s, c i • v i, ∑ j ∈ s, c j • v j⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; positivity
  rw [sum_inner] at h
  simp_rw [inner_sum] at h
  simpa only [inner_smul_left, inner_smul_right, ← mul_assoc, mul_comm (c _) (conj _), hv] using h

/-- Coefficient families of finite positive Borel measures. -/
def Represented (f : A → ℂ) : Prop := ∃ μ : FiniteMeasure (X A), ∀ a, coeff μ a = f a

@[fun_prop] theorem continuous_coeff_probability (a : A) :
    Continuous fun μ : ProbabilityMeasure (X A) ↦ coeff μ a := by
  rw [continuous_iff_continuousAt]; intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp tendsto_id
    (BoundedContinuousFunction.mkOfCompact (e a))

private theorem coeff_smul (r : ℝ≥0) (μ : Measure (X A)) (a : A) :
    coeff (r • μ) a = (r : ℂ) * coeff μ a := by
  rw [coeff, integral_smul_nnreal_measure]
  exact Complex.real_smul

private lemma represented_iff (f : A → ℂ) : Represented f ↔
    ∃ ν : ProbabilityMeasure (X A), ∀ a, ((f 0).re.toNNReal : ℂ) * coeff ν a = f a := by
  constructor
  · rintro ⟨μ, hμ⟩
    have hm : (f 0).re.toNNReal = μ.mass := by
      rw [← hμ, coeff_zero, Complex.ofReal_re]; exact ENNReal.toNNReal_toReal_eq _
    refine ⟨μ.normalize, fun a ↦ ?_⟩
    rw [hm, ← coeff_smul, ← hμ]
    exact congrArg (fun m : FiniteMeasure (X A) ↦ coeff m a) μ.self_eq_mass_smul_normalize.symm
  · rintro ⟨ν,hν⟩
    exact ⟨(f 0).re.toNNReal • ν.toFiniteMeasure, fun a ↦ (coeff_smul _ _ _).trans (hν a)⟩

/-- Closedness in the topology of pointwise convergence (no prescribed common mass).
Normalization is harmless also for the zero measure. -/
theorem isClosed_represented : IsClosed {f : A → ℂ | Represented f} := by
  let K := {p : (A → ℂ) × ProbabilityMeasure (X A) | ∀ a,
    ((p.1 0).re.toNNReal : ℂ) * coeff p.2 a = p.1 a}
  have hK : IsClosed K := by
    simp only [K, ofPred_forall]; apply isClosed_iInter; intro a
    apply isClosed_eq _ (by fun_prop)
    exact Continuous.mul (by fun_prop) ((continuous_coeff_probability a).comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace K hK using 1
  ext f; simp [K, represented_iff]

/-- Fourier density for a finite polynomial window; signs match the positive-phase `coeff`. -/
private def kernelPoly (f : A → ℂ) (s : Finset A) (c : A → ℂ) : C(X A, ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j) * f (j-i)) • e (i-j)

private theorem kernelPoly_nonneg {f : A → ℂ} (hf : IsPositiveDefinite f) (s : Finset A)
    (c : A → ℂ) (x : X A) : 0 ≤ kernelPoly f s c x := by
  convert hf s (fun i ↦ conj (c i * e i x)) using 1
  simp only [kernelPoly, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    e_sub_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private theorem kernelPoly_one (s : Finset A) (c : A → ℂ) :
    kernelPoly 1 s c = (∑ i ∈ s, c i • e i) * star (∑ i ∈ s, c i • e i) := by
  ext x
  simp only [kernelPoly, Pi.one_apply, mul_one, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.star_apply, smul_eq_mul, e_sub_apply, star_sum,
    star_mul', Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

private theorem integral_kernelPoly (f : A → ℂ) (s : Finset A) (c : A → ℂ) (a : A) :
    integralCLM (haar A) (e a * kernelPoly f s c) =
      f a * integralCLM (haar A) (e a * kernelPoly 1 s c) := by
  classical
  simp only [kernelPoly, Finset.mul_sum, mul_smul_comm, ← e_add, map_sum, map_smul,
    Pi.one_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have he : integralCLM (haar A) (e (a + (i-j))) = if a+(i-j) = 0 then 1 else 0 :=
    (integralCLM_apply ..).trans (coeff_haar _)
  rw [he]; split_ifs with h
  · have hij : j-i = a := by abel_nf at *; grind
    rw [hij]; ring
  · ring

/-- Multiplication by a continuous nonnegative density, expressed using the same
complex-linear integral that occurs in the polynomial calculation. -/
private theorem represented_density (p : C(X A, ℂ)) (hp : ∀ x, 0 ≤ p x) :
    Represented fun a ↦ integralCLM (haar A) (e a * p) := by
  let d := fun x ↦ ENNReal.ofReal (p x).re
  have : IsFiniteMeasure ((haar A).withDensity d) := isFiniteMeasure_withDensity_ofReal
    ((Complex.continuous_re.comp p.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  refine ⟨⟨(haar A).withDensity d, inferInstance⟩, fun a ↦ ?_⟩
  change (∫ x, e a x ∂(haar A).withDensity d) = integralCLM (haar A) (e a * p)
  rw [integral_withDensity_eq_integral_toReal_smul (f := d) (by dsimp [d]; fun_prop)
    (.of_forall fun x ↦ ENNReal.ofReal_lt_top) _, integralCLM_apply]
  apply integral_congr_ae; filter_upwards with x
  have hx := Complex.nonneg_iff.mp (hp x)
  have hr : ((p x).re : ℂ) = p x := Complex.ext rfl hx.2
  simp [d, hx.1, Complex.real_smul, hr, mul_comm]

private theorem represented_window {f : A → ℂ} (hf : IsPositiveDefinite f)
    (p : C(X A, ℂ)) : Represented (fun a ↦ f a * integralCLM (haar A) (e a * (p * star p))) := by
  let F (q : C(X A, ℂ)) (a : A) := f a * integralCLM (haar A) (e a * (q * star q))
  have hF : Continuous F := continuous_pi fun a ↦ by dsimp [F]; fun_prop
  have hs : (Submodule.span ℂ (range (e (A := A))) : Set C(X A, ℂ)) ⊆ {q | Represented (F q)} := by
    intro q hq
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
    change ∑ i ∈ c.support, c i • e i = q at hc
    obtain ⟨μ, hμ⟩ := represented_density _ (kernelPoly_nonneg hf c.support c)
    refine ⟨μ, fun a ↦ ?_⟩
    exact (hμ a).trans (by dsimp only [F]; rw [integral_kernelPoly, kernelPoly_one, hc])
  exact (isClosed_represented.preimage hF).closure_subset_iff.mpr hs <|
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_e_closure) p

/-- Positive continuous windows follow by uniform approximation to their square roots. -/
private theorem represented_weight {f : A → ℂ} (hf : IsPositiveDefinite f)
    (g : C(X A, ℝ)) (hg : ∀ x, 0 ≤ g x) : Represented fun a ↦ f a *
      ∫ x, (g x : ℂ) * e a x ∂haar A := by
  let p : C(X A, ℂ) := ⟨fun x ↦ (Real.sqrt (g x) : ℂ), by fun_prop⟩
  refine (represented_window hf p).imp fun μ hμ a ↦ (hμ a).trans ?_
  dsimp only; rw [integralCLM_apply]; congr 1
  apply integral_congr_ae; filter_upwards with x
  simp [p, RCLike.star_def, ← Complex.ofReal_mul, Real.mul_self_sqrt (hg x), mul_comm]

private abbrev Nhd (A : Type*) [AddCommGroup A] := TopologicalSpace.OpenNhdsOf (0 : X A)

private theorem exists_window (U : Nhd A) : ∃ w : C(X A, ℝ), (∀ x, 0 ≤ w x) ∧
    (∀ x ∉ U, w x = 0) ∧ ∫ x, w x ∂haar A = 1 := by
  obtain ⟨g, hg1, hg0, hgc, hg⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (0 : X A))) U.isOpen.isClosed_compl
    (Set.disjoint_singleton_left.mpr (not_not.mpr U.mem))
  have hi : 0 < ∫ x, g x ∂haar A := g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hgc (fun x ↦ (hg x).1) (by simp [hg1 (mem_singleton (0 : X A))] : g 0 ≠ 0)
  let b := (∫ x, g x ∂haar A)⁻¹
  refine ⟨b • g, fun x ↦ mul_nonneg (inv_nonneg.mpr hi.le) (hg x).1, fun x hx ↦ ?_, ?_⟩
  · change b * g x = 0; rw [hg0 hx]; exact mul_zero _
  · change ∫ x, b * g x ∂haar A = _
    rw [integral_const_mul]; exact inv_mul_cancel₀ hi.ne'

/-- On shrinking open neighborhoods of `0`, continuous probability densities form
an approximate identity for every phase. No countable basis is required. -/
private theorem window_tendsto (w : Nhd A → C(X A, ℝ))
    (hw : ∀ U, (∀ x, 0 ≤ w U x) ∧ (∀ x ∉ U, w U x = 0) ∧ ∫ x, w U x ∂haar A = 1)
    (a : A) : Tendsto (fun U ↦ ∫ x, (w U x : ℂ) * e a x ∂haar A) atBot (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr; intro ε hε
  let V : Nhd A := ⟨⟨(e a) ⁻¹' Metric.ball 1 (ε/2), Metric.isOpen_ball.preimage (e a).continuous⟩,
    by simp [Metric.mem_ball, half_pos hε]⟩
  filter_upwards [eventually_le_atBot V] with U hU
  obtain ⟨hn,hz,hi⟩ := hw U
  rw [dist_eq_norm]
  have int (v : X A → ℂ) (hv : Continuous v) : Integrable v (haar A) :=
    hv.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi' : ∫ x, (w U x : ℂ) ∂haar A = 1 := by rw [integral_complex_ofReal, hi, Complex.ofReal_one]
  calc
    ‖(∫ x, (w U x : ℂ) * e a x ∂haar A) - 1‖
      = ‖∫ x, (w U x : ℂ) * (e a x - 1) ∂haar A‖ := by
        conv_lhs => rw [← hi', ← integral_sub (int _ (by fun_prop)) (int _ (by fun_prop))]
        simp only [mul_sub, mul_one]
    _ ≤ ∫ x, w U x * (ε/2) ∂haar A := by
      apply norm_integral_le_of_norm_le
        ((show Continuous (fun x ↦ w U x * (ε/2)) by fun_prop).integrable_of_hasCompactSupport
          (.of_compactSpace _))
      filter_upwards with x
      by_cases hx : x ∈ U
      · have he := hU hx
        change dist (e a x) 1 < ε/2 at he
        simpa [norm_mul, abs_of_nonneg (hn x)] using mul_le_mul_of_nonneg_left
          (show ‖e a x - 1‖ ≤ ε/2 from (dist_eq_norm (e a x) (1 : ℂ) ▸ he).le) (hn x)
      · simp [hz x hx]
    _ < ε := by rw [integral_mul_const, hi, one_mul]; exact half_lt_self hε

/-- Discrete Bochner on an abelian group, including unnormalized and zero kernels. -/
theorem IsPositiveDefinite.represented {f : A → ℂ} (hf : IsPositiveDefinite f) :
    Represented f := by
  choose w hw using (exists_window (A := A))
  apply isClosed_represented.mem_of_tendsto (f := fun U a ↦ f a * ∫ x, (w U x : ℂ) * e a x ∂haar A)
    (x := f) (b := atBot) _ <| .of_forall fun U ↦ represented_weight hf (w U) (hw U).1
  apply tendsto_pi_nhds.mpr; intro a
  simpa only [mul_one] using (window_tendsto w hw a).const_mul (f a)

/-- The converse is just the Gram identity for the phases in `L²(μ)`. -/
theorem isPositiveDefinite_coeff (μ : Measure (X A)) [IsFiniteMeasure μ] :
    IsPositiveDefinite (coeff μ) := by
  apply isPositiveDefinite_of_gram (fun a ↦ ContinuousMap.toLp 2 μ ℂ (e a))
  intro i j; rw [MeasureTheory.ContinuousMap.inner_toLp]; simp [coeff, e_sub_apply]

theorem isPositiveDefinite_iff_represented (f : A → ℂ) :
    IsPositiveDefinite f ↔ Represented f := by
  refine ⟨IsPositiveDefinite.represented, ?_⟩
  rintro ⟨μ,hμ⟩; rw [← funext hμ]; exact isPositiveDefinite_coeff _

/-- Even for an uncountable site group we can and do take a regular representative. -/
theorem IsPositiveDefinite.exists_regular {f : A → ℂ} (hf : IsPositiveDefinite f) :
    ∃ μ : FiniteMeasure (X A), (μ : Measure (X A)).Regular ∧ ∀ a, coeff μ a = f a := by
  obtain ⟨μ, hμ⟩ := hf.represented
  obtain ⟨ν, hreg, hfin, he⟩ := Measure.exists_regular_eq_of_compactSpace (μ : Measure (X A))
  let ν' : FiniteMeasure (X A) := ⟨ν, hfin⟩
  -- The real test functions in RMK suffice also for complex moments.
  have ht : Tendsto (fun _ : Unit ↦ μ) (pure ()) (𝓝 ν') := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g; exact (he g) ▸ tendsto_const_nhds
  refine ⟨ν', hreg, fun a ↦ ?_⟩
  have ha : Tendsto (fun _ : Unit ↦ coeff μ a) (pure ()) (𝓝 (coeff ν' a)) :=
    (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
      (BoundedContinuousFunction.mkOfCompact (e a))
  exact (tendsto_nhds_unique ha tendsto_const_nhds).trans (hμ a)

/-- The finite positive regular spectral measure in the positive-phase convention. -/
def spectralMeasure {f : A → ℂ} (hf : IsPositiveDefinite f) : FiniteMeasure (X A) :=
  hf.exists_regular.choose

instance regular_spectralMeasure {f : A → ℂ} (hf : IsPositiveDefinite f) :
    (spectralMeasure hf : Measure (X A)).Regular := hf.exists_regular.choose_spec.1

@[simp] theorem coeff_spectralMeasure {f : A → ℂ} (hf : IsPositiveDefinite f) (a : A) :
    coeff (spectralMeasure hf) a = f a := hf.exists_regular.choose_spec.2 a

theorem spectralMeasure_unique {f : A → ℂ} (hf : IsPositiveDefinite f)
    (μ : Measure (X A)) [IsFiniteMeasure μ] [μ.Regular] (hμ : ∀ a, coeff μ a = f a) :
    μ = spectralMeasure hf := measure_ext fun a ↦ (hμ a).trans (coeff_spectralMeasure hf a).symm

theorem spectralMeasure_mass {f : A → ℂ} (hf : IsPositiveDefinite f) :
    ((spectralMeasure hf).mass : ℝ) = (f 0).re := by
  simpa [coeff_zero] using congrArg Complex.re (coeff_spectralMeasure hf 0)

theorem isProbabilityMeasure_spectralMeasure {f : A → ℂ} (hf : IsPositiveDefinite f) (h0 : f 0 = 1) :
    IsProbabilityMeasure (spectralMeasure hf : Measure (X A)) := by
  have hm : (spectralMeasure hf).mass = 1 := NNReal.eq <| by simpa [h0] using spectralMeasure_mass hf
  exact ⟨by rw [← FiniteMeasure.ennreal_mass, hm, ENNReal.coe_one]⟩

theorem spectralMeasure_invariant {f : A → ℂ} (hf : IsPositiveDefinite f)
    (r : A →+ A) (hr : ∀ a, f (r a) = f a) :
    MeasurePreserving (precomp r) (spectralMeasure hf : Measure (X A)) (spectralMeasure hf) :=
  measurePreserving_precomp _ _ fun a ↦ by simpa only [coeff_spectralMeasure] using hr a

/-- Scalar matrix coefficients of an isometric representation. -/
theorem isPositiveDefinite_matrixCoeff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : A → H →ₗᵢ[ℂ] H) (hS : ∀ a b v, S a (S b v) = S (a+b) v) (h : H) :
    IsPositiveDefinite (fun a ↦ ⟪h, S a h⟫_ℂ) := by
  apply isPositiveDefinite_of_gram (fun i ↦ S i h); intro i j
  simpa [hS, add_sub_cancel] using (S i).inner_map_map h (S (j-i) h)

/-- The cyclic spectral model from its Gram matrix. The equivalence is oriented from
`L²(μ)` to the closed cyclic span; it sends each individual phase to its orbit vector. -/
theorem exists_cyclicIsometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (μ : Measure (X A)) [IsFiniteMeasure μ] [μ.WeaklyRegular] (v : A → H)
    (hv : ∀ i j, ⟪v i, v j⟫_ℂ = coeff μ (j-i)) :
    ∃ W : Lp ℂ 2 μ ≃ₗᵢ[ℂ] (Submodule.span ℂ (range v)).topologicalClosure,
      ∀ a, (W (ContinuousMap.toLp 2 μ ℂ (e a)) : H) = v a := by
  let u (a : A) := ContinuousMap.toLp 2 μ ℂ (e a)
  have hu (i j : A) : ⟪u i, u j⟫_ℂ = coeff μ (j-i) := by
    dsimp only [u]; rw [MeasureTheory.ContinuousMap.inner_toLp]; simp [coeff, e_sub_apply]
  let J := Finsupp.linearCombination ℂ u
  let K := Finsupp.linearCombination ℂ v
  have hd : DenseRange J := by
    change Dense (range J); rw [← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_eLp_closure μ)
  have hN (c) : ‖K c‖ = ‖J c‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (J c)]
    simp only [J, K, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, hv, hu]
  let L := K.extendOfNorm J
  have hL (c) : L (J c) = K c := LinearMap.extendOfNorm_eq hd ⟨1, fun c ↦ by simp [hN c]⟩ c
  let V : Lp ℂ 2 μ →ₗᵢ[ℂ] H := { L.toLinearMap with
    norm_map' := fun y ↦ hd.induction_on y (isClosed_eq L.continuous.norm continuous_norm)
      fun c ↦ (congrArg norm (hL c)).trans (hN c) }
  have hV (a : A) : V (u a) = v a := by simpa [V, J, K] using hL (Finsupp.single a 1)
  let S := Submodule.span ℂ (range v)
  have hr : V.toLinearMap.range = S.topologicalClosure := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      refine hd.induction_on y (S.isClosed_topologicalClosure.preimage V.continuous) fun c ↦ ?_
      change L (J c) ∈ S.topologicalClosure
      apply S.le_topologicalClosure; rw [hL, show S = K.range from (Finsupp.range_linearCombination ..).symm]
      exact LinearMap.mem_range_self K c
    · apply S.topologicalClosure_minimal _ V.isometry.isClosedEmbedding.isClosed_range
      exact Submodule.span_le.mpr <| by rintro _ ⟨a,rfl⟩; exact ⟨u a, hV a⟩
  exact ⟨V.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hr), hV⟩

section Stationary
open HNWork.Stationary
variable {k : ℕ} {μ : ProbabilityMeasure (Coloring k)}

/-- The actual Hilbert space of the stationary coloring law. -/
abbrev ColorL2 (μ : ProbabilityMeasure (Coloring k)) := Lp ℂ 2 (μ : Measure (Coloring k))

/-- Pullback by `c ↦ shift a c`. This is an isometry on equivalence classes, not
a pointwise choice of representatives. -/
def shiftL2 (hμ : IsStationary μ) (a : Ω) : ColorL2 μ →ₗᵢ[ℂ] ColorL2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (shift a) (hμ.1 a)

def rotateL2 (hμ : IsStationary μ) (u : U) : ColorL2 μ →ₗᵢ[ℂ] ColorL2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (rotate u) (hμ.2 u)

private theorem pull_congr {F G : Coloring k → Coloring k} (hF : MeasurePreserving F (μ : Measure _) μ)
    (hG : MeasurePreserving G (μ : Measure _) μ) (he : ∀ c, F c = G c) (h : ColorL2 μ) :
    Lp.compMeasurePreserving F hF h = Lp.compMeasurePreserving G hG h := by
  obtain rfl := funext he; rfl

@[simp] theorem shiftL2_zero (hμ : IsStationary μ) (h : ColorL2 μ) : shiftL2 hμ 0 h = h :=
  (pull_congr (hμ.1 0) (MeasurePreserving.id _) shift_zero h).trans (Lp.compMeasurePreserving_id_apply h)

theorem shiftL2_add (hμ : IsStationary μ) (a b : Ω) (h : ColorL2 μ) :
    shiftL2 hμ a (shiftL2 hμ b h) = shiftL2 hμ (a+b) h :=
  (Lp.compMeasurePreserving_comp_apply h (hμ.1 b) (hμ.1 a)).symm.trans
    (pull_congr _ _ (fun c ↦ (shift_shift b a c).trans (by rw [add_comm])) h)

theorem rotateL2_shiftL2 (hμ : IsStationary μ) (u : U) (a : Ω) (h : ColorL2 μ) :
    rotateL2 hμ u (shiftL2 hμ a h) = shiftL2 hμ ((u : Ω)*a) (rotateL2 hμ u h) :=
  (Lp.compMeasurePreserving_comp_apply h (hμ.1 a) (hμ.2 u)).symm.trans
    ((pull_congr _ _ (shift_rotate a u) h).trans
      (Lp.compMeasurePreserving_comp_apply h (hμ.2 u) (hμ.1 ((u : Ω)*a))))

/-- Spectral measure of **any** vector in the stationary `L²`, before any symmetry assumption. -/
def stationarySpectralMeasure (hμ : IsStationary μ) (h : ColorL2 μ) : FiniteMeasure (X Ω) :=
  spectralMeasure (isPositiveDefinite_matrixCoeff (shiftL2 hμ) (shiftL2_add hμ) h)

@[simp] theorem coeff_stationarySpectralMeasure (hμ : IsStationary μ) (h : ColorL2 μ) (a : Ω) :
    coeff (stationarySpectralMeasure hμ h) a = ⟪h, shiftL2 hμ a h⟫_ℂ := coeff_spectralMeasure ..

theorem mass_stationarySpectralMeasure (hμ : IsStationary μ) (h : ColorL2 μ) :
    ((stationarySpectralMeasure hμ h : Measure (X Ω)).real univ) = ‖h‖^2 := by
  have h0 := congrArg Complex.re (coeff_stationarySpectralMeasure hμ h 0)
  rw [coeff_zero, Complex.ofReal_re, shiftL2_zero] at h0
  exact h0.trans (inner_self_eq_norm_sq (𝕜 := ℂ) h)

/-- Cyclic model specialized to the stationary translation orbit. -/
theorem stationary_cyclicModel (hμ : IsStationary μ) (h : ColorL2 μ) :
    let ν : Measure (X Ω) := stationarySpectralMeasure hμ h
    ∃ W : Lp ℂ 2 ν ≃ₗᵢ[ℂ] (Submodule.span ℂ (range (fun a ↦ shiftL2 hμ a h))).topologicalClosure,
      ∀ a, (W (ContinuousMap.toLp 2 ν ℂ (e a)) : ColorL2 μ) = shiftL2 hμ a h := by
  dsimp only
  apply exists_cyclicIsometry
  intro i j; rw [coeff_stationarySpectralMeasure]
  simpa only [shiftL2_add, add_sub_cancel] using (shiftL2 hμ i).inner_map_map h (shiftL2 hμ (j-i) h)

/-- Dual action of multiplication by a norm-one algebraic site. -/
def dualRotate (u : U) : X Ω →+ X Ω := precomp (AddMonoidHom.mulLeft (u : Ω))

@[simp] theorem dualRotate_apply (u : U) (x : X Ω) (a : Ω) :
    (dualRotate u x).val a = x.val ((u : Ω)*a) := rfl

@[fun_prop] theorem continuous_dualRotate (u : U) : Continuous (dualRotate u) := continuous_precomp _

/-- Symmetry transfers by Fourier uniqueness. A vector need only be fixed by the
particular rotation in question. -/
theorem stationarySpectralMeasure_rotation (hμ : IsStationary μ) (h : ColorL2 μ) (u : U)
    (hu : rotateL2 hμ u h = h) : MeasurePreserving (dualRotate u)
      (stationarySpectralMeasure hμ h : Measure (X Ω)) (stationarySpectralMeasure hμ h) := by
  apply spectralMeasure_invariant
  intro a
  change ⟪h, shiftL2 hμ ((u : Ω)*a) h⟫_ℂ = _
  simpa only [rotateL2_shiftL2, hu] using
    (rotateL2 hμ u).inner_map_map h (shiftL2 hμ a h)

/-- Read any complex-valued one-site observable; every map out of the finite palette is continuous. -/
def readSite (b : Fin k → ℂ) (z : Ω) : C(Coloring k, ℂ) :=
  ⟨fun c ↦ b (colorAt z c), continuous_of_discreteTopology.comp (continuous_colorAt z)⟩

def oneSiteVector (μ : ProbabilityMeasure (Coloring k)) (b : Fin k → ℂ) : ColorL2 μ :=
  ContinuousMap.toLp 2 (μ : Measure _) ℂ (readSite b 0)

private theorem pull_read (F : Coloring k ≃ₜ Coloring k) (hF : MeasurePreserving F (μ : Measure _) μ)
    (g : C(Coloring k, ℂ)) :
    Lp.compMeasurePreserving F hF (ContinuousMap.toLp 2 (μ : Measure _) ℂ g) =
      ContinuousMap.toLp 2 (μ : Measure _) ℂ (g.comp ⟨F, F.continuous⟩) := by
  apply Lp.ext
  let gF : C(Coloring k, ℂ) := g.comp ⟨F, F.continuous⟩
  have hg := g.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ : Measure _)
  have hgF := gF.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ : Measure _)
  exact ((Lp.coeFn_compMeasurePreserving _ hF).trans (hF.quasiMeasurePreserving.ae_eq_comp hg)).trans hgF.symm

theorem shiftL2_oneSiteVector (hμ : IsStationary μ) (b : Fin k → ℂ) (a : Ω) :
    shiftL2 hμ a (oneSiteVector μ b) = ContinuousMap.toLp 2 (μ : Measure _) ℂ (readSite b a) := by
  refine (pull_read (shift a) (hμ.1 a) (readSite b 0)).trans ?_
  congr 1; ext c; simp [readSite, colorAt]

@[simp] theorem rotateL2_oneSiteVector (hμ : IsStationary μ) (b : Fin k → ℂ) (u : U) :
    rotateL2 hμ u (oneSiteVector μ b) = oneSiteVector μ b := by
  refine (pull_read (rotate u) (hμ.2 u) (readSite b 0)).trans ?_
  unfold oneSiteVector; congr 1; ext c; simp [readSite, colorAt]

/-- The measure used in §5 for any observable of the color at the origin. -/
abbrev oneSiteSpectralMeasure (hμ : IsStationary μ) (b : Fin k → ℂ) : FiniteMeasure (X Ω) :=
  stationarySpectralMeasure hμ (oneSiteVector μ b)

theorem coeff_oneSiteSpectralMeasure (hμ : IsStationary μ) (b : Fin k → ℂ) (a : Ω) :
    coeff (oneSiteSpectralMeasure hμ b) a = ∫ c, b (colorAt a c) * conj (b (colorAt 0 c)) ∂μ := by
  rw [coeff_stationarySpectralMeasure, shiftL2_oneSiteVector, oneSiteVector,
    MeasureTheory.ContinuousMap.inner_toLp]; rfl

theorem oneSiteSpectralMeasure_rotation (hμ : IsStationary μ) (b : Fin k → ℂ) (u : U) :
    MeasurePreserving (dualRotate u) (oneSiteSpectralMeasure hμ b : Measure (X Ω))
      (oneSiteSpectralMeasure hμ b) :=
  stationarySpectralMeasure_rotation hμ _ u (rotateL2_oneSiteVector hμ b u)

/-- At a unit edge, the coefficient for a single color is exactly zero, not just small. -/
theorem coeff_colorIndicator_unit (hμ : IsStationary μ) (i : Fin k) (u : U) :
    coeff (oneSiteSpectralMeasure hμ (fun j ↦ if j = i then 1 else 0)) (u : Ω) = 0 := by
  rw [coeff_oneSiteSpectralMeasure]; apply integral_eq_zero_of_ae
  filter_upwards with c
  have hne : colorAt 0 c ≠ colorAt (u : Ω) c := by simpa using colorAt_ne_add_unit c 0 u
  by_cases hi : colorAt 0 c = i
  · simp [hi, show colorAt (u : Ω) c ≠ i by simpa [hi] using hne.symm]
  · simp [hi]

end Stationary
end HNWork.Dual
