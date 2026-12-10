import FormalConjecturesUtil

/-!
# Finite witnesses, residual velocities, and weak empirical limits

The velocity interface uses ordinary pairs of reals. Plugs may coincide and the model
modes need not be independent. `eventually_exists_strip_residual` constructs normalized
projective residuals. `no_ae_model_strip` rules out an a.e. common model in the weak limit
of their marked strip laws; `no_ae_model_uniform_of_strip` is the probability version.
Compactness is required of the **joint** mark space (including both velocity coordinates),
not of an unbounded coefficient space.
-/

open Filter MeasureTheory
open scoped BigOperators Topology NNReal

noncomputable section

namespace FlexResidual

section Witness

variable {K Θ V ι : Type*} [DivisionRing K] [AddCommGroup Θ] [Module K Θ]
  [FiniteDimensional K Θ] [AddCommGroup V] [Module K V]

/-- Finitely many labels already detect the joint kernel of a family of evaluations. -/
theorem exists_detecting_finset (e : ι → Θ →ₗ[K] V) :
    ∃ t : Finset ι, ∀ x : Θ, (∀ i ∈ t, e i x = 0) → ∀ i, e i x = 0 := by
  classical
  let S (t : Finset ι) : Submodule K Θ := ⨅ i ∈ t, LinearMap.ker (e i)
  have mem {t : Finset ι} {x : Θ} : x ∈ S t ↔ ∀ i ∈ t, e i x = 0 := by
    simp [S, Submodule.mem_iInf, LinearMap.mem_ker]
  let t := Function.argmin S
  refine ⟨t, fun x hx i => ?_⟩
  have hle : S (insert i t) ≤ S t := fun _ hz =>
    mem.mpr fun j hj => mem.mp hz j (Finset.mem_insert_of_mem hj)
  have heq : S (insert i t) = S t :=
    hle.eq_of_not_lt (Function.not_lt_argmin S (insert i t))
  have hx' : x ∈ S (insert i t) := heq ▸ mem.mpr hx
  exact mem.mp hx' i (Finset.mem_insert_self i t)

/-- Failure to fit one common parameter (even on an infinite index set) has a finite witness. -/
theorem exists_nonmodel_finset (e : ι → Θ →ₗ[K] V) (y : ι → V)
    (hn : ¬ ∃ θ, ∀ i, e i θ = y i) :
    ∃ t : Finset ι, ¬ ∃ θ, ∀ i ∈ t, e i θ = y i := by
  classical
  by_contra! hfit
  obtain ⟨t, ht⟩ := exists_detecting_finset e
  obtain ⟨θ, hθ⟩ := hfit t
  refine hn ⟨θ, fun i => ?_⟩
  obtain ⟨φ, hφ⟩ := hfit (insert i t)
  have h := ht (θ - φ) (fun j hj => by
    rw [map_sub, hθ j hj, hφ j (Finset.mem_insert_of_mem hj), sub_self]) i
  exact (sub_eq_zero.mp ((e i).map_sub θ φ ▸ h)).trans (hφ i (Finset.mem_insert_self i t))

/-- Windows need not be nested: eventual retention of each label suffices. -/
theorem eventually_nonmodel (e : ι → Θ →ₗ[K] V) (y : ι → V)
    (hn : ¬ ∃ θ, ∀ i, e i θ = y i) {J : Type*} {l : Filter J}
    (window : J → Set ι) (hgood : ∀ i, ∀ᶠ n in l, i ∈ window n) :
    ∀ᶠ n in l, ¬ ∃ θ, ∀ i ∈ window n, e i θ = y i := by
  obtain ⟨t, ht⟩ := exists_nonmodel_finset e y hn
  filter_upwards [(eventually_all_finset t).2 (fun i _ => hgood i)] with n hn'
  exact fun ⟨θ, hθ⟩ => ht ⟨θ, fun i hi => hθ i (hn' i hi)⟩

end Witness

abbrev Vel := ℝ × ℝ

/-- The Euclidean scalar product, without a normed-product type synonym in the interface. -/
def dot (a b : Vel) : ℝ := a.1 * b.1 + a.2 * b.2

def energy (a : Vel) : ℝ := a.1 ^ 2 + a.2 ^ 2

@[simp] theorem dot_self (a : Vel) : dot a a = energy a := by simp [dot, energy, sq]

theorem continuous_dot {X : Type*} [TopologicalSpace X] (u v : C(X, Vel)) :
    Continuous fun z => dot (u z) (v z) := by
  unfold dot
  fun_prop

theorem continuous_energy {X : Type*} [TopologicalSpace X] (u : C(X, Vel)) :
    Continuous fun z => energy (u z) := by
  unfold energy
  fun_prop

section Residual

variable {ι Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]

/-- Subtract the model with coefficients `θ`, then multiply by a single global scalar. -/
def residual (e : ι → Θ →ₗ[ℝ] Vel) (y : ι → Vel) (θ : Θ) (c : ℝ) : ι → Vel :=
  c • (y - fun i => e i θ)

theorem residual_apply (e : ι → Θ →ₗ[ℝ] Vel) (y : ι → Vel) (θ : Θ) (c : ℝ) (i : ι) :
    residual e y θ c i = c • (y i - e i θ) := rfl

/-- Transport a linear row (or a whole family of rows at once) through subtraction and scaling. -/
theorem row_residual {V : Type*} [AddCommGroup V] [Module ℝ V] (row : (ι → Vel) →ₗ[ℝ] V)
    (e : ι → Θ →ₗ[ℝ] Vel) (y : ι → Vel) (θ : Θ) (c : ℝ) :
    row (residual e y θ c) = c • (row y - row (fun i => e i θ)) := by
  rw [residual, map_smul, map_sub]

theorem row_residual_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (row : (ι → Vel) →ₗ[ℝ] V) (e : ι → Θ →ₗ[ℝ] Vel) (y : ι → Vel) (θ : Θ) (c : ℝ)
    (hy : row y = 0) (he : row (fun i => e i θ) = 0) : row (residual e y θ c) = 0 := by
  simp [row_residual, hy, he]

private theorem project_normalize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : Θ →ₗ[ℝ] E) (x : E) (hn : x ∉ A.range) {R : ℝ} (hR : 0 < R) :
    ∃ (θ : Θ) (c : ℝ), 0 < c ∧ (∀ φ, inner ℝ (c • (x - A θ)) (A φ) = 0) ∧
      ‖c • (x - A θ)‖ ^ 2 = R := by
  let S := A.range
  obtain ⟨θ, hθ⟩ : ∃ θ, A θ = S.starProjection x := S.starProjection_apply_mem x
  have hd : 0 < ‖x - A θ‖ := norm_pos_iff.mpr fun h => hn ⟨θ, (sub_eq_zero.mp h).symm⟩
  let c := √R / ‖x - A θ‖
  have hc : 0 < c := div_pos (Real.sqrt_pos.2 hR) hd
  refine ⟨θ, c, hc, fun φ => ?_, ?_⟩
  · rw [real_inner_smul_left, hθ, S.starProjection_inner_eq_zero x (A φ) ⟨φ, rfl⟩, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_cancel₀ _ hd.ne', Real.sq_sqrt hR.le]

private def pack (w : ι → ℝ) : (ι → Vel) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun x := WithLp.toLp 2 (Sum.elim (fun i => √(w i) * (x i).1) (fun i => √(w i) * (x i).2))
  map_add' x y := by ext (i | i) <;> simp [mul_add]
  map_smul' c x := by ext (i | i) <;> simp [mul_left_comm]

private theorem eq_of_pack_eq (w : ι → ℝ) {x y : ι → Vel} (h : pack w x = pack w y)
    (i : ι) (hi : 0 < w i) : x i = y i := by
  apply Prod.ext
  · exact mul_left_cancel₀ (Real.sqrt_pos.2 hi).ne'
      (congrArg (fun z : EuclideanSpace ℝ (ι ⊕ ι) => z (Sum.inl i)) h)
  · exact mul_left_cancel₀ (Real.sqrt_pos.2 hi).ne'
      (congrArg (fun z : EuclideanSpace ℝ (ι ⊕ ι) => z (Sum.inr i)) h)

variable [Fintype ι]

private theorem inner_pack (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (x y : ι → Vel) :
    inner ℝ (pack w x) (pack w y) = ∑ i, w i * dot (x i) (y i) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pack, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr,
    Real.inner_apply, dot]
  linear_combination ((x i).1 * (y i).1 + (x i).2 * (y i).2) * Real.sq_sqrt (hw i)

/-- Masked or nonuniform samples: nonfit must be visible on the positive-weight labels.
The model is subtracted from the *whole* array, so homogeneous row equations on it persist. -/
theorem exists_residual_on_support (e : ι → Θ →ₗ[ℝ] Vel) (y : ι → Vel) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ¬ ∃ θ, ∀ i, 0 < w i → e i θ = y i) {R : ℝ} (hR : 0 < R) :
    ∃ (θ : Θ) (c : ℝ), 0 < c ∧ (∀ φ, ∑ i, w i * dot (residual e y θ c i) (e i φ) = 0) ∧
      ∑ i, w i * energy (residual e y θ c i) = R := by
  let A := (pack w).comp (LinearMap.pi e)
  have hn' : pack w y ∉ A.range := fun ⟨θ, hθ⟩ =>
    hn ⟨θ, eq_of_pack_eq w hθ⟩
  obtain ⟨θ, c, hc, ho, hnorm⟩ := project_normalize A (pack w y) hn' hR
  let r := residual e y θ c
  have hr : pack w r = c • (pack w y - A θ) := by
    change pack w (c • (y - (LinearMap.pi e) θ)) = _
    rw [map_smul, map_sub]; rfl
  refine ⟨θ, c, hc, fun φ => ?_, ?_⟩
  · rw [← inner_pack w hw r (fun i => e i φ), hr]
    exact ho φ
  · calc
      ∑ i, w i * energy (r i) = inner ℝ (pack w r) (pack w r) := by
        simp only [inner_pack w hw, dot_self]
      _ = R := by rw [real_inner_self_eq_norm_sq, hr, hnorm]

/-- For arbitrary strictly positive weights, nonfit on the full window is enough. There is
no rank assumption on the family; the coefficients of a projection may be nonunique. Take
`w = 1`, target `R`, or `w = 1/R`, target `1` for strip normalization. -/
theorem exists_orthogonal_residual (e : ι → Θ →ₗ[ℝ] Vel) (y : ι → Vel)
    (hn : ¬ ∃ θ, ∀ i, e i θ = y i) (w : ι → ℝ) (hw : ∀ i, 0 < w i) {R : ℝ} (hR : 0 < R) :
    ∃ (θ : Θ) (c : ℝ), 0 < c ∧ (∀ φ, ∑ i, w i * dot (residual e y θ c i) (e i φ) = 0) ∧
      ∑ i, w i * energy (residual e y θ c i) = R :=
  exists_residual_on_support e y w (fun i => (hw i).le)
    (fun ⟨θ, hθ⟩ => hn ⟨θ, fun i => hθ i (hw i)⟩) hR

end Residual

section Projective

variable {G : Type*} [AddCommGroup G] [Module ℝ G]

/-- Coefficients `(L, N, H, d₀, d₁)`. `H` is the linear form in the constant term of `V`. -/
abbrev Coeff (G : Type*) [AddCommGroup G] [Module ℝ G] :=
  Module.Dual ℝ G × Module.Dual ℝ G × Module.Dual ℝ G × ℝ × ℝ

/-- The two true model modes, as a linear map in the five coefficient blocks. -/
def projectiveAt (m : ℝ) (g : G) (s : ℝ) : Coeff G →ₗ[ℝ] Vel where
  toFun := fun ⟨L, N, H, d₀, d₁⟩ =>
    (L g + m * N g + (d₀ + d₁ * m) * s, H g + s * N g + d₁ * s ^ 2)
  map_add' := by
    rintro ⟨L, N, H, a, b⟩ ⟨L', N', H', a', b'⟩
    ext <;> simp <;> ring
  map_smul' := by
    rintro c ⟨L, N, H, a, b⟩
    ext <;> simp <;> ring

@[simp] theorem projectiveAt_mk (m : ℝ) (g : G) (s : ℝ) (L N H : Module.Dual ℝ G) (a b : ℝ) :
    projectiveAt m g s (L, N, H, a, b) =
      (L g + m * N g + (a + b * m) * s, H g + s * N g + b * s ^ 2) := rfl

/-- A strip uses `s=b/R` and `v=d/R`, but does not change the slope velocity `u`. -/
def stripVel (R : ℝ) (y : Vel) : Vel := (y.1, y.2 / R)

def stripCoeff (R : ℝ) : Coeff G → Coeff G
  | ⟨L, N, H, a, b⟩ => (L, N, R⁻¹ • H, R * a, R * b)

theorem projectiveAt_strip (m : ℝ) (g : G) (b : ℝ) {R : ℝ} (hR : R ≠ 0) (θ : Coeff G) :
    projectiveAt m g (b / R) (stripCoeff R θ) = stripVel R (projectiveAt m g b θ) := by
  rcases θ with ⟨L, N, H, a, d⟩
  ext <;> simp [projectiveAt, stripVel, stripCoeff] <;> field_simp

/-- The unscaled finite witness works for the changing strip model and data, in both directions. -/
theorem strip_fits_iff {ι : Type*} (W : Set ι) (m : ι → ℝ) (g : ι → G) (b : ι → ℝ)
    (y : ι → Vel) {R : ℝ} (hR : R ≠ 0) :
    (∃ θ, ∀ i ∈ W, projectiveAt (m i) (g i) (b i / R) θ = stripVel R (y i)) ↔
      ∃ θ, ∀ i ∈ W, projectiveAt (m i) (g i) (b i) θ = y i := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨stripCoeff R⁻¹ θ, fun i hi => ?_⟩
    have h := projectiveAt_strip (m i) (g i) (b i / R) (inv_ne_zero hR) θ
    rw [hθ i hi] at h
    simpa [stripVel, hR] using h
  · rintro ⟨θ, hθ⟩
    exact ⟨stripCoeff R θ, fun i hi => (projectiveAt_strip _ _ _ hR θ).trans (congrArg _ (hθ i hi))⟩

/-- Combined finite-window construction on an arbitrary exhaustion of good labels. The
restriction, rescaling, and removal of a common model are all carried out on each actual
finite window, with no measurable choice of coefficients across windows required. -/
theorem eventually_exists_strip_residual [FiniteDimensional ℝ G] {ι J : Type*} {l : Filter J}
    (W : J → Finset ι) (hgood : ∀ i, ∀ᶠ n in l, i ∈ W n) (R : J → ℝ) (hR : ∀ᶠ n in l, 0 < R n)
    (m : ι → ℝ) (g : ι → G) (b : ι → ℝ) (y : ι → Vel)
    (hn : ¬ ∃ θ, ∀ i, projectiveAt (m i) (g i) (b i) θ = y i) :
    ∀ᶠ n in l,
      let e := fun i : W n => projectiveAt (m i) (g i) (b i / R n)
      let z := fun i : W n => stripVel (R n) (y i)
      ∃ (θ : Coeff G) (c : ℝ), 0 < c ∧ (∀ φ, ∑ i, dot (residual e z θ c i) (e i φ) = 0) ∧
        ∑ i, energy (residual e z θ c i) = R n := by
  have hw := eventually_nonmodel (fun i => projectiveAt (m i) (g i) (b i)) y hn
    (fun n => (W n : Set ι)) hgood
  filter_upwards [hw, hR] with n hW hpos
  let e := fun i : W n => projectiveAt (m i) (g i) (b i / R n)
  let z := fun i : W n => stripVel (R n) (y i)
  have hnon : ¬ ∃ θ, ∀ i, e i θ = z i := by
    rintro ⟨θ, hθ⟩
    exact hW ((strip_fits_iff (W n) m g b y hpos.ne').mp ⟨θ, fun i hi => hθ ⟨i, hi⟩⟩)
  simpa only [one_mul] using exists_orthogonal_residual e z hnon (fun _ => 1) (fun _ => zero_lt_one) hpos

end Projective

/-- Point evaluations of a continuous model family at arbitrary plug points, for use in the
linear-algebra lemmas. No independence assumption on the plugs. -/
def plug {X Θ ι : Type*} [TopologicalSpace X] [AddCommGroup Θ] [Module ℝ Θ]
    (T : Θ →ₗ[ℝ] C(X, Vel)) (p : ι → X) (i : ι) : Θ →ₗ[ℝ] Vel :=
  (ContinuousMap.evalCLM ℝ (p i)).toLinearMap.comp T

@[simp] theorem plug_apply {X Θ ι : Type*} [TopologicalSpace X] [AddCommGroup Θ] [Module ℝ Θ]
    (T : Θ →ₗ[ℝ] C(X, Vel)) (p : ι → X) (i : ι) (θ : Θ) : plug T p i θ = T θ (p i) := rfl

section ContinuousTest

variable {X G : Type*} [TopologicalSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- Bundle the same evaluations as continuous tests on any space of joint marks. Projections
`m,g,s` can in particular be restrictions to compact boxes; they need not separate points. -/
def projectiveTests (m : C(X, ℝ)) (g : C(X, G)) (s : C(X, ℝ)) : Coeff G →ₗ[ℝ] C(X, Vel) where
  toFun θ := ⟨fun z => projectiveAt (m z) (g z) (s z) θ, by
    rcases θ with ⟨L, N, H, a, b⟩
    dsimp [projectiveAt]
    have hL := L.continuous_of_finiteDimensional.comp g.continuous
    have hN := N.continuous_of_finiteDimensional.comp g.continuous
    have hH := H.continuous_of_finiteDimensional.comp g.continuous
    fun_prop⟩
  map_add' θ φ := ContinuousMap.ext (fun z => (projectiveAt (m z) (g z) (s z)).map_add θ φ)
  map_smul' c θ := ContinuousMap.ext (fun z => (projectiveAt (m z) (g z) (s z)).map_smul c θ)

@[simp] theorem projectiveTests_apply (m : C(X, ℝ)) (g : C(X, G)) (s : C(X, ℝ))
    (θ : Coeff G) (z : X) : projectiveTests m g s θ z = projectiveAt (m z) (g z) (s z) θ := rfl

end ContinuousTest

section Empirical

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

private def atom (x : X) : FiniteMeasure X := ⟨Measure.dirac x, inferInstance⟩

/-- Finite weighted sum of actual Diracs, allowing collisions and empty windows. -/
def empirical (p : ι → X) (w : ι → ℝ≥0) : FiniteMeasure X :=
  ∑ i, w i • atom (p i)

theorem coe_empirical (p : ι → X) (w : ι → ℝ≥0) :
    (empirical p w : Measure X) = ∑ i, w i • Measure.dirac (p i) := by
  simp only [empirical, FiniteMeasure.toMeasure_sum, FiniteMeasure.toMeasure_smul]
  rfl

@[simp] theorem mass_empirical (p : ι → X) (w : ι → ℝ≥0) :
    (empirical p w).mass = ∑ i, w i := by
  apply ENNReal.coe_injective
  simp [FiniteMeasure.ennreal_mass, coe_empirical, Measure.finsetSum_apply, Measure.smul_apply]

/-- On a sum of atoms the integral is exactly the indicated finite sum, not a limit.
Strong measurability avoids even a measurable-singletons assumption on `X`. -/
theorem integral_empirical (p : ι → X) (w : ι → ℝ≥0) {f : X → ℝ} (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(empirical p w : Measure X)) = ∑ i, (w i : ℝ) * f (p i) := by
  rw [coe_empirical, integral_finsetSum_measure]
  · simp [integral_dirac' _ _ hf, NNReal.smul_def]
  · exact fun i _ => (integrable_dirac' hf (by simp)).smul_measure_nnreal

/-- The empirical *probability*, weighting labels equally, not distinct atoms equally. -/
def uniformProbability [Nonempty ι] (p : ι → X) : ProbabilityMeasure X :=
  ⟨empirical p (fun _ => (Fintype.card ι : ℝ≥0)⁻¹), ⟨by
    rw [← FiniteMeasure.ennreal_mass, mass_empirical]
    simp [Fintype.card_ne_zero, nsmul_eq_mul]⟩⟩

theorem integral_uniformProbability [Nonempty ι] (p : ι → X) {f : X → ℝ} (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(uniformProbability p : Measure X)) = (∑ i, f (p i)) / Fintype.card ι := by
  change (∫ x, f x ∂(empirical p _ : Measure X)) = _
  rw [integral_empirical p _ hf, ← Finset.mul_sum]
  simp [div_eq_inv_mul]

/-- A strip law is `R⁻¹ ∑ δ`; it need not be a probability measure. -/
def stripLaw (p : ι → X) (R : ℝ≥0) : FiniteMeasure X := empirical p (fun _ => R⁻¹)

@[simp] theorem mass_stripLaw (p : ι → X) (R : ℝ≥0) :
    (stripLaw p R).mass = Fintype.card ι / R := by simp [stripLaw, nsmul_eq_mul, div_eq_mul_inv]

theorem integral_stripLaw (p : ι → X) (R : ℝ≥0) {f : X → ℝ} (hf : StronglyMeasurable f) :
    (∫ x, f x ∂(stripLaw p R : Measure X)) = (∑ i, f (p i)) / (R : ℝ) := by
  rw [stripLaw, integral_empirical p _ hf, ← Finset.mul_sum]
  simp [div_eq_inv_mul]

/-- The exact factor between a strip law and a probability is the strip intensity `#ι/R`. -/
theorem stripLaw_eq_smul_uniform [Nonempty ι] (p : ι → X) (R : ℝ≥0) :
    stripLaw p R = ((Fintype.card ι : ℝ≥0) / R) • (uniformProbability p).toFiniteMeasure := by
  change empirical p (fun _ => R⁻¹) = _ • empirical p (fun _ => (Fintype.card ι : ℝ≥0)⁻¹)
  rw [empirical, empirical, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end Empirical

section Weak

variable {X Θ J : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {l : Filter J} {I : J → Type*} [∀ n, Fintype (I n)]

/-- If both the empirical probabilities and the strip intensities converge, this converts
weak probability convergence back to weak convergence of the original finite measures. -/
theorem tendsto_stripLaw_of_uniform [∀ n, Nonempty (I n)] (p : (n : J) → I n → X) (R : J → ℝ≥0)
    {μ : ProbabilityMeasure X} {M : ℝ≥0}
    (hμ : Tendsto (fun n => uniformProbability (p n)) l (𝓝 μ))
    (hM : Tendsto (fun n => (Fintype.card (I n) : ℝ≥0) / R n) l (𝓝 M)) :
    Tendsto (fun n => stripLaw (p n) (R n)) l (𝓝 (M • μ.toFiniteMeasure)) := by
  simp only [stripLaw_eq_smul_uniform]
  exact hM.smul ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mp hμ)

variable [CompactSpace X] {μs : J → FiniteMeasure X} {μ : FiniteMeasure X}

/-- On the compact joint mark space every continuous real-valued observable is a weak test. -/
theorem tendsto_integral_compact (hμ : Tendsto μs l (𝓝 μ)) {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ z, f z ∂(μs n : Measure X)) l (𝓝 (∫ z, f z ∂(μ : Measure X))) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

theorem integral_eq_of_eventually [l.NeBot] (hμ : Tendsto μs l (𝓝 μ)) {f : X → ℝ}
    (hf : Continuous f) {a : ℝ} (ha : ∀ᶠ n in l, (∫ z, f z ∂(μs n : Measure X)) = a) :
    (∫ z, f z ∂(μ : Measure X)) = a :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_integral_compact hμ hf) tendsto_const_nhds ha

/-- In particular the *finite sums themselves* converge for every continuous observable. -/
theorem tendsto_empirical_sums (p : (n : J) → I n → X) (w : (n : J) → I n → ℝ≥0)
    (hμ : Tendsto (fun n => empirical (p n) (w n)) l (𝓝 μ)) {f : X → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∑ i, (w n i : ℝ) * f (p n i)) l (𝓝 (∫ z, f z ∂(μ : Measure X))) := by
  simpa only [integral_empirical _ _ hf.stronglyMeasurable] using tendsto_integral_compact hμ hf

variable [l.NeBot]

/-- Positive residual energy and orthogonality to each fixed model test exclude a common
model almost everywhere in the weak limit. `θ` need not be selected before taking the limit.
Only an eventual uniform lower bound on the energy is required. -/
theorem no_ae_model_of_tendsto (hμ : Tendsto μs l (𝓝 μ)) (v : C(X, Vel)) (test : Θ → C(X, Vel))
    (hortho : ∀ θ, ∀ᶠ n in l, (∫ z, dot (v z) (test θ z) ∂(μs n : Measure X)) = 0)
    {ε : ℝ} (hε : 0 < ε) (henergy : ∀ᶠ n in l, ε ≤ ∫ z, energy (v z) ∂(μs n : Measure X)) :
    ¬ ∃ θ, (fun z => v z) =ᵐ[(μ : Measure X)] (fun z => test θ z) := by
  rintro ⟨θ, hθ⟩
  have ho := integral_eq_of_eventually hμ (continuous_dot v (test θ)) (hortho θ)
  have he := ge_of_tendsto (tendsto_integral_compact hμ (continuous_energy v)) henergy
  have heq : (∫ z, energy (v z) ∂(μ : Measure X)) = ∫ z, dot (v z) (test θ z) ∂(μ : Measure X) := by
    apply integral_congr_ae
    filter_upwards [hθ] with z hz
    change v z = test θ z at hz
    simp [← hz]
  rw [heq, ho] at he
  exact hε.not_ge he

/-- Finite-sum version with varying finite index types and arbitrary nonnegative atomic weights. -/
theorem no_ae_model_empirical (p : (n : J) → I n → X) (w : (n : J) → I n → ℝ≥0)
    (hμ : Tendsto (fun n => empirical (p n) (w n)) l (𝓝 μ)) (v : C(X, Vel)) (test : Θ → C(X, Vel))
    (hortho : ∀ θ, ∀ᶠ n in l, ∑ i, (w n i : ℝ) * dot (v (p n i)) (test θ (p n i)) = 0)
    {ε : ℝ} (hε : 0 < ε) (henergy : ∀ᶠ n in l, ε ≤ ∑ i, (w n i : ℝ) * energy (v (p n i))) :
    ¬ ∃ θ, (fun z => v z) =ᵐ[(μ : Measure X)] (fun z => test θ z) := by
  apply no_ae_model_of_tendsto hμ v test _ hε
  · simpa only [integral_empirical _ _ (continuous_energy v).stronglyMeasurable] using henergy
  · intro θ
    simpa only [integral_empirical _ _ (continuous_dot v (test θ)).stronglyMeasurable] using hortho θ

/-- Direct `R⁻¹ ∑` adapter: unweighted orthogonality and unit strip energy. -/
theorem no_ae_model_strip (p : (n : J) → I n → X) (R : J → ℝ≥0)
    (hμ : Tendsto (fun n => stripLaw (p n) (R n)) l (𝓝 μ)) (v : C(X, Vel)) (test : Θ → C(X, Vel))
    (hortho : ∀ θ, ∀ᶠ n in l, ∑ i, dot (v (p n i)) (test θ (p n i)) = 0)
    (hnorm : ∀ᶠ n in l, (∑ i, energy (v (p n i))) / (R n : ℝ) = 1) :
    ¬ ∃ θ, (fun z => v z) =ᵐ[(μ : Measure X)] (fun z => test θ z) := by
  apply no_ae_model_of_tendsto hμ v test _ zero_lt_one
  · filter_upwards [hnorm] with n hn
    rw [integral_stripLaw _ _ (continuous_energy v).stronglyMeasurable, hn]
  · intro θ
    filter_upwards [hortho θ] with n hn
    rw [integral_stripLaw _ _ (continuous_dot v (test θ)).stronglyMeasurable, hn, zero_div]

/-- If only the empirical *probabilities* converge, no convergence of `#I/R` is needed:
the upper bound `#I ≤ C R` keeps probability energy at least `1/C`. Without an intensity
bound one cannot in general pass a positive strip energy to a probability limit. -/
theorem no_ae_model_uniform_of_strip [∀ n, Nonempty (I n)] (p : (n : J) → I n → X) (R : J → ℝ)
    {ν : ProbabilityMeasure X} (hν : Tendsto (fun n => uniformProbability (p n)) l (𝓝 ν))
    (v : C(X, Vel)) (test : Θ → C(X, Vel))
    (hortho : ∀ θ, ∀ᶠ n in l, ∑ i, dot (v (p n i)) (test θ (p n i)) = 0)
    (hnorm : ∀ᶠ n in l, ∑ i, energy (v (p n i)) = R n)
    {C : ℝ} (hC : 0 < C) (hsize : ∀ᶠ n in l, (Fintype.card (I n) : ℝ) ≤ C * R n) :
    ¬ ∃ θ, (fun z => v z) =ᵐ[(ν : Measure X)] (fun z => test θ z) := by
  have hw := (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mp hν
  apply no_ae_model_of_tendsto hw v test _ (inv_pos.mpr hC)
  · filter_upwards [hnorm, hsize] with n hn hs
    change C⁻¹ ≤ ∫ z, energy (v z) ∂(uniformProbability (p n) : Measure X)
    rw [integral_uniformProbability _ (continuous_energy v).stronglyMeasurable, hn]
    have hN : (0 : ℝ) < Fintype.card (I n) := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hN, ← div_eq_inv_mul, div_le_iff₀ hC, mul_comm]
    exact hs
  · intro θ
    filter_upwards [hortho θ] with n hn
    change (∫ z, dot (v z) (test θ z) ∂(uniformProbability (p n) : Measure X)) = 0
    rw [integral_uniformProbability _ (continuous_dot v (test θ)).stronglyMeasurable, hn, zero_div]

end Weak

end FlexResidual
