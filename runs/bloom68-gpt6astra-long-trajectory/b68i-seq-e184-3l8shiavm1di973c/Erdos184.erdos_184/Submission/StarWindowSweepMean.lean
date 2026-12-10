import Submission.StarWindowSweepEnergy

/-!
# The complete frozen endpoint source in one matrix compensator

A deterministic edge envelope is a weighted sum of the ACTUAL reference
edge Gram matrices. Conditional local marginals imply a matrix mean bound;
the complete private-plus-shared palette is summed ONCE. No new whitening,
random endpoint budget, or success-conditioned law is used.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph Matrix FiniteLaw StarWindow StarWindowMatrix StarWindowGraphMatrix
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {V Ω C : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]
variable (R : SimpleGraph V) [DecidableRel R.Adj]

/-- The directed sum is divided by two. Symmetry of the supplied rate is
not needed: the actual undirected edge Gram matrix is the same in either
orientation. Off-reference pairs have zero contribution. -/
def edgeEnvelope (rate : V → V → ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • ∑ v, ∑ w, if R.Adj v w then
    rate v w • Matrix.vecMulVec (edgeVector v w) (edgeVector v w) else 0

lemma edgeEnvelope_psd (rate : V → V → ℝ)
    (h : ∀ v w, R.Adj v w → 0 ≤ rate v w) : (edgeEnvelope R rate).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by norm_num)
  apply Matrix.posSemidef_sum
  intro v _
  apply Matrix.posSemidef_sum
  intro w _
  split_ifs with hvw
  · have hgram : (Matrix.vecMulVec (edgeVector v w) (edgeVector v w)).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (edgeVector v w)
    exact hgram.smul (h v w hvw)
  · exact Matrix.PosSemidef.zero

lemma edgeEnvelope_quadratic (rate : V → V → ℝ) (f : V → ℝ) :
    f ⬝ᵥ (edgeEnvelope R rate *ᵥ f) =
      (∑ v, ∑ w, rate v w * edgeEnergy R f v w) / 2 := by
  simp only [edgeEnvelope, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.sum_mulVec, dotProduct_sum]
  have he : (∑ v, ∑ w, f ⬝ᵥ ((if R.Adj v w then
      rate v w • Matrix.vecMulVec (edgeVector v w) (edgeVector v w) else 0) *ᵥ f)) =
      ∑ v, ∑ w, rate v w * edgeEnergy R f v w := by
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    by_cases hvw : R.Adj v w
    · simp only [if_pos hvw, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        outer_quadratic, edgeVector_dot, edgeEnergy, if_pos hvw]
    · simp [hvw, edgeEnergy]
  rw [he]
  ring

lemma edgeEnvelope_constants (rate : V → V → ℝ) :
    edgeEnvelope R rate *ᵥ (fun _ => 1) = 0 := by
  simp only [edgeEnvelope, Matrix.smul_mulVec, Matrix.sum_mulVec]
  have he : ∀ v w, (if R.Adj v w then
      rate v w • Matrix.vecMulVec (edgeVector v w) (edgeVector v w) else 0) *ᵥ
      (fun _ : V => (1 : ℝ)) = 0 := by
    intro v w
    split_ifs <;> simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, edgeVector_dot]
  simp only [he, Finset.sum_const_zero, smul_zero]

lemma matrixMean_quadratic (μ : Distribution Ω) (X : Ω → Matrix V V ℝ) (f : V → ℝ) :
    f ⬝ᵥ (matrixMean μ X *ᵥ f) = μ.expectation (fun ω => f ⬝ᵥ (X ω *ᵥ f)) := by
  simp only [matrixMean, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Distribution.expectation]

/-- The expected physical energy charges the inclusion event, not the number
of visits of an un-erased random walk. -/
lemma expected_edgeEnergy (μ : Distribution Ω) (J : Ω → SimpleGraph V)
    (f : V → ℝ) (v w : V) :
    μ.expectation (fun ω => edgeEnergy (J ω) f v w) =
      μ.prob (fun ω => (J ω).Adj v w) * (f v - f w) ^ 2 := by
  simp only [Distribution.expectation, Distribution.prob, edgeEnergy, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp

lemma expected_energy (μ : Distribution Ω) (J : Ω → SimpleGraph V) (f : V → ℝ) :
    μ.expectation (fun ω => energy (J ω) f) =
      (∑ v, ∑ w, μ.prob (fun ω => (J ω).Adj v w) * (f v - f w) ^ 2) / 2 := by
  simp only [energy, starEnergy, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹,
    StarWindowFiniteKernel.expect_mul, StarWindowFiniteKernel.expect_sum, expected_edgeEnergy]

/-- Per-edge conditional inclusion bounds give the actual unwhitened matrix
mean. The support premise permits arbitrary zero-mass fallback outcomes. -/
theorem matrixMean_le_edgeEnvelope (μ : Distribution Ω) (J : Ω → SimpleGraph V)
    (rate : V → V → ℝ) (hrate : ∀ v w, R.Adj v w → 0 ≤ rate v w)
    (hsub : ∀ ω, 0 < μ.weight ω → J ω ≤ R)
    (hprob : ∀ v w, R.Adj v w → μ.prob (fun ω => (J ω).Adj v w) ≤ rate v w) :
    Loewner (matrixMean μ (fun ω => (J ω).lapMatrix ℝ)) (edgeEnvelope R rate) := by
  apply (loewner_iff_quadratic
    (matrixMean_hermitian μ (fun ω => (SimpleGraph.posSemidef_lapMatrix ℝ (J ω)).isHermitian))
    (edgeEnvelope_psd R rate hrate).isHermitian).mpr
  intro f
  rw [matrixMean_quadratic, edgeEnvelope_quadratic]
  simp only [← energy_eq_dotProduct]
  rw [expected_energy]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro w _
  by_cases hvw : R.Adj v w
  · simp only [edgeEnergy, if_pos hvw]
    exact mul_le_mul_of_nonneg_right (hprob v w hvw) (sq_nonneg _)
  · have hz : μ.prob (fun ω => (J ω).Adj v w) = 0 := by
      apply μ.prob_eq_zero_of_support
      intro ω hω hωvw
      exact hvw (hsub ω hω hωvw)
    simp only [hz, zero_mul, edgeEnergy, if_neg hvw, mul_zero, le_refl]

/-- The deterministic envelopes sum to at most M times the reference energy
when the COMPLETE frozen edge bill is at most M. -/
lemma sum_edgeEnvelope_quadratic (slots : Finset C) (rate : C → V → V → ℝ)
    {M : ℝ} (hbudget : ∀ v w, R.Adj v w → (∑ c ∈ slots, rate c v w) ≤ M)
    (f : V → ℝ) :
    f ⬝ᵥ ((∑ c ∈ slots, edgeEnvelope R (rate c)) *ᵥ f) ≤ M * energy R f := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, edgeEnvelope_quadratic, ← Finset.sum_div]
  have he : (∑ c ∈ slots, ∑ v, ∑ w, rate c v w * edgeEnergy R f v w) =
      ∑ v, ∑ w, (∑ c ∈ slots, rate c v w) * edgeEnergy R f v w := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_comm]
  rw [he]
  change _ ≤ M * ((∑ v, ∑ w, edgeEnergy R f v w) / 2)
  rw [← mul_div_assoc, Finset.mul_sum]
  simp only [Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro w _
  by_cases hvw : R.Adj v w
  · exact mul_le_mul_of_nonneg_right (hbudget v w hvw) (edgeEnergy_nonneg R f v w)
  · simp only [edgeEnergy, if_neg hvw, mul_zero, le_refl]

variable {gamma : ℝ}

/-- Every envelope uses the SAME original-reference gauge. -/
def whitenedEnvelope (hg : 0 < gamma) (hgap : HasGap R gamma)
    (rate : V → V → ℝ) : Matrix V V ℝ :=
  (gauge R hg hgap)ᵀ * edgeEnvelope R rate * gauge R hg hgap

lemma whitenedEnvelope_psd (hg : 0 < gamma) (hgap : HasGap R gamma)
    (rate : V → V → ℝ) (hrate : ∀ v w, R.Adj v w → 0 ≤ rate v w) :
    (whitenedEnvelope R hg hgap rate).PosSemidef := by
  simpa only [whitenedEnvelope, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (edgeEnvelope_psd R rate hrate).conjTranspose_mul_mul_same (gauge R hg hgap)

lemma matrixMean_whitened_le (hg : 0 < gamma) (hgap : HasGap R gamma)
    (μ : Distribution Ω) (J : Ω → SimpleGraph V) (rate : V → V → ℝ)
    (hrate : ∀ v w, R.Adj v w → 0 ≤ rate v w)
    (hsub : ∀ ω, 0 < μ.weight ω → J ω ≤ R)
    (hprob : ∀ v w, R.Adj v w → μ.prob (fun ω => (J ω).Adj v w) ≤ rate v w) :
    Loewner (matrixMean μ (fun ω => whitenedLaplacian R hg hgap (J ω)))
      (whitenedEnvelope R hg hgap rate) := by
  simp only [whitenedLaplacian, matrixMean_mul_right, matrixMean_mul_left, whitenedEnvelope]
  exact loewner_conjugate (matrixMean_le_edgeEnvelope R μ J rate hrate hsub hprob) (gauge R hg hgap)

/-- A fixed whole-palette scalar edge bill is a fixed whole-palette matrix
bill; this is a graph-to-matrix theorem, not an assumed compensator oracle. -/
theorem sum_whitenedEnvelope_le (hg : 0 < gamma) (hgap : HasGap R gamma)
    (slots : Finset C) (rate : C → V → V → ℝ)
    (hrate : ∀ c ∈ slots, ∀ v w, R.Adj v w → 0 ≤ rate c v w)
    {M : ℝ} (hM : 0 ≤ M)
    (hbudget : ∀ v w, R.Adj v w → (∑ c ∈ slots, rate c v w) ≤ M) :
    Loewner (∑ c ∈ slots, whitenedEnvelope R hg hgap (rate c)) (M • 1) := by
  have hpsd : (∑ c ∈ slots, edgeEnvelope R (rate c)).PosSemidef :=
    Matrix.posSemidef_sum slots (fun c hc => edgeEnvelope_psd R (rate c) (hrate c hc))
  have hconst : (∑ c ∈ slots, edgeEnvelope R (rate c)) *ᵥ (fun _ => 1) = 0 := by
    simp only [Matrix.sum_mulVec, edgeEnvelope_constants, Finset.sum_const_zero]
  have he : (∑ c ∈ slots, whitenedEnvelope R hg hgap (rate c)) =
      (gauge R hg hgap)ᵀ * (∑ c ∈ slots, edgeEnvelope R (rate c)) * gauge R hg hgap := by
    simp only [whitenedEnvelope, Matrix.mul_sum, Matrix.sum_mul]
  rw [he]
  exact (StarWindowWhitening.graph_whiten_iff R hg hgap hpsd.isHermitian hconst hM).mpr
    (sum_edgeEnvelope_quadratic R slots rate hbudget)
/-- Application to the inclusive stopped experiment. The local laws are
conditional on their ACTUAL past; the final successful history is not used
in the marginal hypotheses. The deterministic rate contains every slot of
both palettes before any draw is made. -/
theorem graph_stopped_compensator_le
    (hg : 0 < gamma) (hgap : HasGap R gamma)
    (K : (n : ℕ) → History Ω n → Distribution Ω)
    (J : (n : ℕ) → History Ω n → Ω → SimpleGraph V)
    (barrier : Matrix V V ℝ) (rate : ℕ → V → V → ℝ) (n : ℕ)
    (hrate : ∀ j < n, ∀ v w, R.Adj v w → 0 ≤ rate j v w)
    (hsub : ∀ j < n, ∀ h,
      Loewner (stoppedSum (fun k q ω => whitenedLaplacian R hg hgap (J k q ω)) barrier j h) barrier →
      ∀ ω, 0 < (K j h).weight ω → J j h ω ≤ R)
    (hprob : ∀ j < n, ∀ h,
      Loewner (stoppedSum (fun k q ω => whitenedLaplacian R hg hgap (J k q ω)) barrier j h) barrier →
      ∀ v w, R.Adj v w → (K j h).prob (fun ω => (J j h ω).Adj v w) ≤ rate j v w)
    {M : ℝ} (hM : 0 ≤ M)
    (hbudget : ∀ v w, R.Adj v w → (∑ j ∈ Finset.range n, rate j v w) ≤ M)
    (h : History Ω n) :
    Loewner (compensator K
      (stoppedIncrement (fun j q ω => whitenedLaplacian R hg hgap (J j q ω)) barrier) n h) (M • 1) := by
  apply stopped_compensator_le K _ barrier (fun j => whitenedEnvelope R hg hgap (rate j)) n
    (fun j hj => whitenedEnvelope_psd R hg hgap (rate j) (hrate j hj))
  · intro j hj q hq
    exact matrixMean_whitened_le R hg hgap (K j q) (J j q) (rate j)
      (hrate j hj) (hsub j hj q hq) (hprob j hj q hq)
  · exact sum_whitenedEnvelope_le R hg hgap (Finset.range n) rate
      (fun j hj => hrate j (Finset.mem_range.mp hj)) hM hbudget
end StarWindowSweep
