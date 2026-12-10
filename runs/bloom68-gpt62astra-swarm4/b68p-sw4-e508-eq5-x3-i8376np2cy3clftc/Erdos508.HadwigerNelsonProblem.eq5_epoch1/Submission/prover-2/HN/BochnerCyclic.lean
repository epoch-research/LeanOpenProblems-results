import Submission.HN.Bochner

/-! # The scalar cyclic Hilbert-space model
An isometric embedding of spectral `L²` into the given Hilbert space sends all
coordinate phases to the orbit vectors. Derived solely from matching coefficients,
including in the zero and non-cyclic ambient representations. -/

open MeasureTheory Set Submodule
noncomputable section
namespace HNFormal.Bochner

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A total family and a family with the same Gram kernel determine a linear
isometry; no linear independence or nonzero-vector hypothesis. -/
theorem exists_isometry_of_gram {ι : Type*} (u : ι → H) (v : ι → E)
    (hd : (span ℂ (range u)).topologicalClosure = ⊤)
    (hg : ∀ a b, inner ℂ (v a) (v b) = inner ℂ (u a) (u b)) :
    ∃ V : H →ₗᵢ[ℂ] E, ∀ a, V (u a) = v a := by
  let f := Finsupp.linearCombination ℂ v
  let g := Finsupp.linearCombination ℂ u
  have hi (c d : ι →₀ ℂ) : inner ℂ (f c) (f d) = inner ℂ (g c) (g d) := by
    simp only [f, g, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
      inner_smul_left, inner_smul_right, hg]
  have hn (c : ι →₀ ℂ) : ‖f c‖ = ‖g c‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (f c), hi, inner_self_eq_norm_sq]
  have hbound : ∃ C : ℝ, ∀ c, ‖f c‖ ≤ C * ‖g c‖ := ⟨1, fun c ↦ by rw [hn, one_mul]⟩
  have hden : DenseRange g := by
    change Dense (LinearMap.range g : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Finsupp.range_linearCombination]
    exact hd
  let L := f.extendOfNorm g
  have hL (c : ι →₀ ℂ) : L (g c) = f c := LinearMap.extendOfNorm_eq hden hbound c
  have hnorm (x : H) : ‖L x‖ = ‖x‖ := by
    exact hden.induction_on (p := fun y ↦ ‖L y‖ = ‖y‖) x
      (isClosed_eq L.continuous.norm continuous_norm) (fun c ↦ (congrArg norm (hL c)).trans (hn c))
  let V : H →ₗᵢ[ℂ] E := ⟨L.toLinearMap, hnorm⟩
  refine ⟨V, fun a ↦ ?_⟩
  change L (u a) = v a
  simpa [f, g] using hL (Finsupp.single a 1)

variable {G : Type*} [AddCommGroup G] [Countable G]
local instance : CompactSpace (Dual G) := dual_compact

/-- The correct sign convention: `⟪e_a,e_b⟫` is the coefficient at `b-a`. -/
theorem inner_phaseLp (μ : Measure (Dual G)) [IsFiniteMeasure μ] (a b : G) :
    inner ℂ (phaseLp 2 μ a) (phaseLp 2 μ b) = ∫ w, phase (b-a) w ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (phase a),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (phase b)] with w ea eb
  rw [ea, eb, sub_eq_add_neg, phase_add, phase_neg]
  rfl

/-- The Fourier coefficients suffice to build the (inverse direction of the)
scalar cyclic spectral model. The range is the closed linear span of the orbit. -/
theorem exists_cyclicIsometry (μ : Measure (Dual G)) [IsFiniteMeasure μ]
    (T : G → (E →L[ℂ] E)) (ha : ∀ a b, T (a+b) = T a * T b) (hs : ∀ a, star (T a) = T (-a))
    (v : E) (he : ∀ a, ∫ w, phase a w ∂μ = inner ℂ v (T a v)) :
    ∃ V : Lp ℂ 2 μ →ₗᵢ[ℂ] E, ∀ a, V (phaseLp 2 μ a) = T a v := by
  apply exists_isometry_of_gram _ _ (span_phaseLp_closure 2 (by simp) μ)
  intro a b
  rw [inner_phaseLp, he, sub_eq_add_neg, add_comm b, ha, ← hs,
    mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

end HNFormal.Bochner
