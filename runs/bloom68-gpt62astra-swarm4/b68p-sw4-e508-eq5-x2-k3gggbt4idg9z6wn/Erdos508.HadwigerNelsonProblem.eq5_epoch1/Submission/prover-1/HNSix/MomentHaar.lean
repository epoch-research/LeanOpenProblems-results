import Mathlib

/-! # Normalized Haar integration on the multiplicative circle

Mathlib does not assign `Circle` a measurable space or a volume. Open the
`HNSix.MomentTrace` scope for its Borel σ-algebra and Haar *probability* measure.
The angular change of variables is for Haar integration, not contour integration. -/

namespace HNSix.MomentTrace
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

noncomputable scoped instance circleMeasurable : MeasurableSpace Circle := borel Circle
scoped instance circleBorel : BorelSpace Circle := ⟨rfl⟩
noncomputable scoped instance circleMeasure : MeasureSpace Circle := ⟨haarMeasure ⊤⟩
scoped instance circleHaar : IsHaarMeasure (volume : Measure Circle) := isHaarMeasure_haarMeasure ⊤
scoped instance circleProb : IsProbabilityMeasure (volume : Measure Circle) := ⟨haarMeasure_self⟩

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The angle homeomorphism pushes normalized angular Lebesgue measure to multiplicative Haar. -/
theorem angle_map_haar :
    AddCircle.haarAddCircle.map AddCircle.homeomorphCircle' = (volume : Measure Circle) := by
  let e := AddCircle.homeomorphCircle'
  let μ : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hm : Measurable e := e.continuous.measurable
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have : IsAddLeftInvariant μ := inferInstanceAs (IsAddLeftInvariant AddCircle.haarAddCircle)
  have : IsProbabilityMeasure (μ.map e) := Measure.isProbabilityMeasure_map hm.aemeasurable
  have : IsMulLeftInvariant (μ.map e) := by
    constructor
    rintro g
    obtain ⟨a, rfl⟩ := e.surjective g
    rw [map_map (measurable_const_mul _) hm]
    have hcomp : (e a * ·) ∘ e = e ∘ (a + ·) := funext fun b => (Real.Angle.toCircle_add a b).symm
    rw [hcomp, ← map_map hm (measurable_const_add _), map_add_left_eq_self]
  have : IsHaarMeasure (μ.map e) := isHaarMeasure_of_isCompact_nonempty_interior _ univ
    isCompact_univ (by simp) (by simp) (by simp)
  exact isHaarMeasure_eq_of_isProbabilityMeasure (μ.map e) volume

/-- Parametrize the Haar average by `exp(iθ)` for `0 ≤ θ ≤ 2π`. -/
theorem integral_eq_circleAverage (F : ℂ → ℂ) :
    (∫ u : Circle, F u) = Real.circleAverage F 0 1 := by
  have he : MeasurableEmbedding AddCircle.homeomorphCircle' :=
    AddCircle.homeomorphCircle'.toMeasurableEquiv.measurableEmbedding
  rw [← angle_map_haar, he.integral_map,
    AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ 0]
  simp [Real.circleAverage, circleMap, AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp]

/-- Haar's mean value property on the closed unit disk. -/
theorem integral_eq_center {F : ℂ → ℂ} (h : DifferentiableOn ℂ F (Metric.closedBall 0 1)) :
    (∫ u : Circle, F u) = F 0 := by
  rw [integral_eq_circleAverage]
  apply DiffContOnCl.circleAverage
  apply DifferentiableOn.diffContOnCl
  exact h.mono (by simpa using (Metric.closure_ball_subset_closedBall (x := (0 : ℂ)) (ε := (1 : ℝ))))

theorem integral_circle_pow {n : ℕ} (hn : n ≠ 0) : (∫ u : Circle, (u : ℂ)^n) = 0 := by
  simpa [hn] using integral_eq_center ((differentiable_id.pow n).differentiableOn (s := Metric.closedBall (0 : ℂ) 1))

/-- All strictly positive powers of the Blaschke product have Haar mean zero.
This uses holomorphy on the disk and the value at `0`, not a boundary Jacobian. -/
theorem integral_B_pow {d : ℝ} (hd₀ : 0 < d) (hd₁ : d < 1) {B : Circle → Circle}
    (hB : ∀ u : Circle, (B u : ℂ) = (u : ℂ)^2 * (u-d) / (1-d*u)) {k : ℕ} (hk : k ≠ 0) :
    (∫ u : Circle, (B u : ℂ)^k) = 0 := by
  let F := fun z : ℂ => (z^2 * (z-d) / (1-d*z))^k
  have hden (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) : 1 - (d : ℂ)*z ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have : ‖(d : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd₀]
      nlinarith [mul_le_mul_of_nonneg_left hz' hd₀.le]
    simp [← heq] at this
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 1) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    dsimp [F]
    fun_prop (disch := exact hden z hz)
  simp_rw [hB]
  simpa [F, hk] using integral_eq_center hdiff

section Uniqueness
open BoundedContinuousFunction Algebra Submodule
open scoped ComplexConjugate

private noncomputable def mode (n : ℤ) : Circle →ᵇ ℂ :=
  mkOfCompact ⟨fun u => ((u^n : Circle) : ℂ), continuous_subtype_val.comp (continuous_zpow n)⟩

private lemma mode_neg (n : ℤ) : mode (-n) = star (mode n) := by
  ext u
  exact (congrArg ((↑) : Circle → ℂ) (zpow_neg u n)).trans (Circle.coe_inv_eq_conj _)

private noncomputable def laurent : StarSubalgebra ℂ (Circle →ᵇ ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range mode)
  star_mem' := by
    change Algebra.adjoin ℂ (range mode) ≤ star (Algebra.adjoin ℂ (range mode))
    refine adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    exact subset_adjoin ⟨-n, mode_neg n⟩

private lemma laurent_span : laurent.toSubalgebra.toSubmodule = span ℂ (range mode) := by
  apply adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_ hx
  · ext u; change ((u^(0:ℤ) : Circle) : ℂ) = 1; simp
  · rintro _ _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    refine ⟨i+j, ?_⟩
    ext u; exact congrArg ((↑) : Circle → ℂ) (zpow_add u i j)

/-- Nonnegative Fourier moments determine any finite (positive) Borel measure
on the multiplicative circle. Negative moments are obtained by conjugation;
the Laurent polynomials form a point-separating star algebra. -/
theorem measure_ext_moments {μ ν : Measure Circle} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ u : Circle, (u : ℂ)^n ∂μ = ∫ u : Circle, (u : ℂ)^n ∂ν) : μ = ν := by
  have hall (i : ℤ) : ∫ u, mode i u ∂μ = ∫ u, mode i u ∂ν := by
    cases i with
    | ofNat n => exact h n
    | negSucc n =>
      have e : mode (.negSucc n) = star (mode (n+1 : ℕ)) := mode_neg (n+1 : ℕ)
      simp only [e, star_apply, Complex.star_def, integral_conj]
      exact congrArg conj (h (n+1))
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable (A := laurent)
  · intro u v huv
    refine ⟨_, ⟨_, ⟨mode 1, subset_adjoin ⟨1, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    change ((u^(1:ℤ) : Circle) : ℂ) ≠ ((v^(1:ℤ) : Circle) : ℂ)
    simpa only [zpow_one] using Circle.coe_injective.ne huv
  · intro f hf
    change f ∈ laurent.toSubalgebra.toSubmodule at hf
    rw [laurent_span] at hf
    induction hf using Submodule.span_induction with
    | mem g hg => obtain ⟨i, rfl⟩ := hg; exact hall i
    | zero => simp
    | add f g _ _ hf hg => simp only [BoundedContinuousFunction.add_apply, integral_add (f.integrable _) (g.integrable _), hf, hg]
    | smul a f _ hf => simp only [BoundedContinuousFunction.smul_apply, integral_smul, hf]

end Uniqueness
end HNSix.MomentTrace
