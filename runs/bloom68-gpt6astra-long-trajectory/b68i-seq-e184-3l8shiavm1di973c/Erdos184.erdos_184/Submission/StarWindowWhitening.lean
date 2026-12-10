import Submission.StarWindowGap
import Submission.StarWindowMatrixOrder

/-!
# Fixed-reference spectral whitening without a generalized inverse

A positive definite real matrix has an explicitly constructed whitening from
its finite symmetric spectral theorem. For a graph reference we use
`L + (1/n) allones`. The ordinary constant direction is then canceled in the
quadratic comparison. No assertion that the neighbor walk preserves the
ordinary mean is used.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open Matrix StarWindowMatrix StarWindow
noncomputable section
namespace StarWindowWhitening
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral coordinates for a fixed positive definite reference. -/
def spectralWhitener (A : Matrix V V ℝ) (hA : A.PosDef) : Matrix V V ℝ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix V V ℝ) *
    Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹)

/-- Exact whitening of the fixed positive definite reference. -/
theorem spectralWhitener_identity (A : Matrix V V ℝ) (hA : A.PosDef) :
    (spectralWhitener A hA)ᵀ * A * spectralWhitener A hA = 1 := by
  let U : Matrix V V ℝ := hA.isHermitian.eigenvectorUnitary
  let D : Matrix V V ℝ := Matrix.diagonal (fun i => (Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹)
  have hu : Uᵀ * A * U = Matrix.diagonal hA.isHermitian.eigenvalues := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      star_star, Matrix.transpose_transpose] using diagonalization_eq hA.isHermitian
  change (U * D)ᵀ * A * (U * D) = 1
  rw [Matrix.transpose_mul]
  have hd : Dᵀ = D := by simp [D]
  rw [hd]
  calc
    D * Uᵀ * A * (U * D) = D * (Uᵀ * A * U) * D := by noncomm_ring
    _ = D * Matrix.diagonal hA.isHermitian.eigenvalues * D := by rw [hu]
    _ = 1 := by
      simp only [D, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1
      funext i
      have hp := hA.eigenvalues_pos i
      have hs : Real.sqrt (hA.isHermitian.eigenvalues i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr hp)
      have he := Real.sq_sqrt hp.le
      field_simp
      nlinarith

lemma spectralWhitener_isUnit (A : Matrix V V ℝ) (hA : A.PosDef) :
    IsUnit (spectralWhitener A hA) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse (spectralWhitener_identity A hA))

/-- Congruence is reversible: this is not merely a forward PSD implication. -/
theorem whiten_loewner_iff (A : Matrix V V ℝ) (hA : A.PosDef)
    (B : Matrix V V ℝ) (r : ℝ) :
    Loewner ((spectralWhitener A hA)ᵀ * B * spectralWhitener A hA) (r • 1) ↔
      Loewner B (r • A) := by
  have hid := spectralWhitener_identity A hA
  have hunit := spectralWhitener_isUnit A hA
  have he : r • (1 : Matrix V V ℝ) =
      (spectralWhitener A hA)ᵀ * (r • A) * spectralWhitener A hA := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hid]
  rw [he]
  change ((spectralWhitener A hA)ᵀ * (r • A) * spectralWhitener A hA -
    (spectralWhitener A hA)ᵀ * B * spectralWhitener A hA).PosSemidef ↔ _
  rw [← sub_mul, ← mul_sub]
  simpa only [Loewner, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    hunit.posSemidef_star_left_conjugate_iff (x := r • A - B)

/-- Evaluate an actual congruence quadratic form. -/
lemma quadratic_conjugate (A W : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((Wᵀ * A * W) *ᵥ x) = (W *ᵥ x) ⬝ᵥ (A *ᵥ (W *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

/-- The ordinary constant projector, including the empty type by total division. -/
def constantProjector : Matrix V V ℝ := fun _ _ => (Fintype.card V : ℝ)⁻¹

lemma constantProjector_hermitian : (constantProjector (V := V)).IsHermitian := by
  ext i j
  simp [constantProjector, Matrix.conjTranspose_apply]

lemma constantProjector_mulVec (f : V → ℝ) :
    constantProjector *ᵥ f = fun _ => setMean Finset.univ f := by
  funext v
  simp [constantProjector, Matrix.mulVec, dotProduct,
    setMean, div_eq_mul_inv, mul_comm, Finset.sum_mul]

lemma constantProjector_quadratic (f : V → ℝ) :
    f ⬝ᵥ (constantProjector *ᵥ f) =
      (Fintype.card V : ℝ) * setMean Finset.univ f ^ 2 := by
  rw [constantProjector_mulVec]
  simp only [dotProduct, ← Finset.sum_mul]
  have hm := card_mul_setMean (Finset.univ : Finset V) f
  simp only [Finset.card_univ] at hm
  rw [← hm]
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The nonsingular reference used throughout ONE fixed graph experiment. -/
def reference : Matrix V V ℝ := G.lapMatrix ℝ + constantProjector

lemma reference_hermitian : (reference G).IsHermitian :=
  (SimpleGraph.posSemidef_lapMatrix ℝ G).isHermitian.add constantProjector_hermitian

lemma reference_quadratic (f : V → ℝ) :
    f ⬝ᵥ (reference G *ᵥ f) =
      energy G f + (Fintype.card V : ℝ) * setMean Finset.univ f ^ 2 := by
  rw [reference, Matrix.add_mulVec, dotProduct_add, constantProjector_quadratic,
    energy_eq_dotProduct]

/-- A positive absolute gap makes the augmented graph reference positive definite. -/
theorem reference_posDef {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma) :
    (reference G).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (reference_hermitian G)
  intro f hf
  simp only [star_trivial, reference_quadratic]
  have he := energy_nonneg G f
  have hm : 0 ≤ (Fintype.card V : ℝ) * setMean Finset.univ f ^ 2 := by positivity
  by_contra hn
  have hz : energy G f = 0 := by linarith
  have hz' : (Fintype.card V : ℝ) * setMean Finset.univ f ^ 2 = 0 := by linarith
  have hv : variance Finset.univ f = 0 := by
    have h := hgap f
    rw [hz] at h
    nlinarith [variance_nonneg Finset.univ f]
  have hsum : (∑ v, f v ^ 2) = 0 := by
    have h := variance_decomposition (Finset.univ : Finset V) f 0
    simpa [hv, hz'] using h
  have hpoint : ∀ v, f v ^ 2 = 0 := fun v =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => sq_nonneg (f v))).mp hsum v (Finset.mem_univ v)
  apply hf
  funext v
  exact sq_eq_zero_iff.mp (hpoint v)

/-- Centering is in the ordinary counting mean, not the stationary mean. -/
def center (f : V → ℝ) : V → ℝ := fun v => f v - setMean Finset.univ f

lemma center_sum (f : V → ℝ) : (∑ v, center f v) = 0 :=
  sum_sub_setMean Finset.univ f

lemma reference_center_quadratic (f : V → ℝ) :
    center f ⬝ᵥ (reference G *ᵥ center f) = energy G f := by
  have hm : setMean Finset.univ (center f) = 0 := by
    rw [setMean, center_sum, zero_div]
  rw [reference_quadratic, hm]
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  exact energy_sub_const G f (setMean Finset.univ f)

/-- A symmetric form annihilating constants is unchanged by ordinary centering. -/
lemma quadratic_center {B : Matrix V V ℝ} (hB : B.IsHermitian)
    (hconst : B *ᵥ (fun _ => 1) = 0) (f : V → ℝ) :
    center f ⬝ᵥ (B *ᵥ center f) = f ⬝ᵥ (B *ᵥ f) := by
  have hc (c : ℝ) : B *ᵥ (fun _ => c) = 0 := by
    have he : (fun _ : V => c) = c • (fun _ : V => (1 : ℝ)) := by ext; simp
    rw [he, Matrix.mulVec_smul, hconst, smul_zero]
  have hcross : (fun _ => setMean Finset.univ f) ⬝ᵥ (B *ᵥ f) = 0 := by
    rw [← hermitian_transpose hB, Matrix.dotProduct_transpose_mulVec, hc, dotProduct_zero]
  change (f - (fun _ => setMean Finset.univ f)) ⬝ᵥ
    (B *ᵥ (f - (fun _ => setMean Finset.univ f))) = _
  rw [Matrix.mulVec_sub, hc, sub_zero, sub_dotProduct, hcross, sub_zero]

/-- Whitening/unwhitening for actual constant-annihilating graph quadratic forms.
The augmented identity is canceled by centering BEFORE the energy comparison. -/
theorem graph_whiten_iff {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma)
    {B : Matrix V V ℝ} (hB : B.IsHermitian) (hconst : B *ᵥ (fun _ => 1) = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    Loewner ((spectralWhitener (reference G) (reference_posDef G hgamma hgap))ᵀ * B *
      spectralWhitener (reference G) (reference_posDef G hgamma hgap)) (r • 1) ↔
        ∀ f : V → ℝ, f ⬝ᵥ (B *ᵥ f) ≤ r * energy G f := by
  rw [whiten_loewner_iff, loewner_iff_quadratic hB ((reference_hermitian G).smul (IsSelfAdjoint.all r))]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor
  · intro h f
    have ht := h (center f)
    rw [quadratic_center hB hconst, reference_center_quadratic] at ht
    exact ht
  · intro h f
    rw [reference_quadratic]
    exact (h f).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hr)

end StarWindowWhitening
