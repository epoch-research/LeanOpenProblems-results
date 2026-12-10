import Submission.StarWindowWhitening
import Submission.StarWindowSmoothedStars

/-!
# Physical graph stars in one fixed spectral coordinate system

Every matrix below is built from the actual adjacency relation. `starMatrix`
is the physical full-star Laplacian, and `smoothedStar` is its congruence by
the original neighbor-average operator. The fixed whitener is constructed
from graph gap data, never supplied as an existence premise.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
open scoped BigOperators Classical
open Matrix StarWindowMatrix StarWindow StarWindowWhitening
noncomputable section
namespace StarWindowGraphMatrix
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signed incidence vector of an actual pair of labels. -/
def edgeVector (v w : V) : V → ℝ := Pi.single v 1 - Pi.single w 1

lemma edgeVector_dot (v w : V) (f : V → ℝ) : edgeVector v w ⬝ᵥ f = f v - f w := by
  simp [edgeVector, sub_dotProduct, single_dotProduct]

lemma outer_quadratic (a f : V → ℝ) :
    f ⬝ᵥ (Matrix.vecMulVec a a *ᵥ f) = (a ⬝ᵥ f) ^ 2 := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul,
    dotProduct_comm f a, pow_two]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual full-star Laplacian, expressed as a finite sum of edge Gram matrices. -/
def starMatrix (v : V) : Matrix V V ℝ :=
  ∑ w ∈ G.neighborFinset v, Matrix.vecMulVec (edgeVector v w) (edgeVector v w)

lemma starMatrix_psd (v : V) : (starMatrix G v).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro w _
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (edgeVector v w)

lemma starMatrix_quadratic (v : V) (f : V → ℝ) :
    f ⬝ᵥ (starMatrix G v *ᵥ f) = starEnergy G f v := by
  simp only [starMatrix, Matrix.sum_mulVec, dotProduct_sum, outer_quadratic,
    edgeVector_dot, starEnergy_eq_sum_neighbors]

lemma starMatrix_constants (v : V) : starMatrix G v *ᵥ (fun _ => 1) = 0 := by
  simp only [starMatrix, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, edgeVector_dot,
    sub_self, op_smul_eq_smul, zero_smul, Finset.sum_const_zero]

/-- The original (non-lazy) neighbor-average matrix, with total division. -/
def averageMatrix : Matrix V V ℝ := fun v w =>
  if G.Adj v w then (G.degree v : ℝ)⁻¹ else 0

lemma averageMatrix_mulVec (f : V → ℝ) : averageMatrix G *ᵥ f = average G f := by
  funext v
  simp [averageMatrix, Matrix.mulVec, dotProduct, average,
    SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter,
    div_eq_mul_inv, mul_comm, Finset.mul_sum, mul_ite]

lemma averageMatrix_constants (hdegree : ∀ v, G.degree v ≠ 0) :
    averageMatrix G *ᵥ (fun _ => 1) = fun _ => 1 := by
  rw [averageMatrix_mulVec]
  funext v
  simp [average, hdegree v]

/-- The actual smoothed physical star `Pᵀ S_v P`. -/
def smoothedStar (v : V) : Matrix V V ℝ :=
  (averageMatrix G)ᵀ * starMatrix G v * averageMatrix G

lemma smoothedStar_psd (v : V) : (smoothedStar G v).PosSemidef := by
  simpa only [smoothedStar, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (starMatrix_psd G v).conjTranspose_mul_mul_same (averageMatrix G)

lemma smoothedStar_quadratic (v : V) (f : V → ℝ) :
    f ⬝ᵥ (smoothedStar G v *ᵥ f) = starEnergy G (average G f) v := by
  rw [smoothedStar, quadratic_conjugate, averageMatrix_mulVec, starMatrix_quadratic]

lemma smoothedStar_constants (hdegree : ∀ v, G.degree v ≠ 0) (v : V) :
    smoothedStar G v *ᵥ (fun _ => 1) = 0 := by
  rw [smoothedStar, ← Matrix.mulVec_mulVec, averageMatrix_constants G hdegree,
    ← Matrix.mulVec_mulVec, starMatrix_constants, Matrix.mulVec_zero]

/-- Positivity of a real degree lower bound is enough for all row divisions. -/
lemma degrees_ne_zero {d : ℝ} (hd : 0 < d) (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) :
    ∀ v, G.degree v ≠ 0 := by
  intro v hz
  have h := hdegree v
  rw [hz, Nat.cast_zero] at h
  linarith

/-- The sharp deterministic individual risk on ALL vectors, using cancellation
of constants. The walk itself is not asserted to preserve ordinary mean zero. -/
theorem smoothedStar_risk {d gamma : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma) (v : V) (f : V → ℝ) :
    f ⬝ᵥ (smoothedStar G v *ᵥ f) ≤ (2 / gamma + 4 / d) * energy G f := by
  have h := smoothed_star_le_of_gap G (center f) v hd hgamma hdegree
    (hgap.mean_zero G (center f) (center_sum f))
  rw [← smoothedStar_quadratic,
    quadratic_center (smoothedStar_psd G v).isHermitian
      (smoothedStar_constants G (degrees_ne_zero G hd hdegree) v)] at h
  have he : energy G (center f) = energy G f := energy_sub_const G f _
  rwa [he] at h

/-- One fixed coordinate change for the complete reference experiment. -/
def gauge {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma) : Matrix V V ℝ :=
  spectralWhitener (reference G) (reference_posDef G hgamma hgap)

/-- The whitened actual smoothed star. -/
def whitenedStar {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma) (v : V) :
    Matrix V V ℝ := (gauge G hgamma hgap)ᵀ * smoothedStar G v * gauge G hgamma hgap

lemma whitenedStar_psd {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma) (v : V) :
    (whitenedStar G hgamma hgap v).PosSemidef := by
  simpa only [whitenedStar, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (smoothedStar_psd G v).conjTranspose_mul_mul_same (gauge G hgamma hgap)

/-- Individual spectral risk, derived from the actual graph gap and degrees. -/
theorem whitenedStar_le {d gamma : ℝ} (hd : 0 < d) (hgamma : 0 < gamma)
    (hdegree : ∀ v, d ≤ (G.degree v : ℝ)) (hgap : HasGap G gamma) (v : V) :
    Loewner (whitenedStar G hgamma hgap v) ((2 / gamma + 4 / d) • 1) := by
  apply (graph_whiten_iff G hgamma hgap (smoothedStar_psd G v).isHermitian
    (smoothedStar_constants G (degrees_ne_zero G hd hdegree) v) (by positivity)).mpr
  exact smoothedStar_risk G hd hgamma hdegree hgap v

/-- Physical mask matrix; every label of the full mask contributes. -/
def smoothedMaskMatrix (Z : Finset V) : Matrix V V ℝ := ∑ v ∈ Z, smoothedStar G v

lemma smoothedMaskMatrix_psd (Z : Finset V) : (smoothedMaskMatrix G Z).PosSemidef :=
  Matrix.posSemidef_sum Z (fun v _ => smoothedStar_psd G v)

lemma smoothedMaskMatrix_quadratic (Z : Finset V) (f : V → ℝ) :
    f ⬝ᵥ (smoothedMaskMatrix G Z *ᵥ f) = smoothedMask G Z f := by
  simp only [smoothedMaskMatrix, Matrix.sum_mulVec, dotProduct_sum,
    smoothedStar_quadratic, smoothedMask, starMask]

lemma smoothedMaskMatrix_constants (hdegree : ∀ v, G.degree v ≠ 0) (Z : Finset V) :
    smoothedMaskMatrix G Z *ᵥ (fun _ => 1) = 0 := by
  simp only [smoothedMaskMatrix, Matrix.sum_mulVec, smoothedStar_constants G hdegree,
    Finset.sum_const_zero]

/-- Full-mask matrix in the same fixed spectral coordinates. -/
def whitenedMask {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma)
    (Z : Finset V) : Matrix V V ℝ := ∑ v ∈ Z, whitenedStar G hgamma hgap v

lemma whitenedMask_eq {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma) (Z : Finset V) :
    whitenedMask G hgamma hgap Z =
      (gauge G hgamma hgap)ᵀ * smoothedMaskMatrix G Z * gauge G hgamma hgap := by
  simp only [whitenedMask, smoothedMaskMatrix, Matrix.mul_sum, Matrix.sum_mul, whitenedStar]

lemma whitenedMask_psd {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma) (Z : Finset V) :
    (whitenedMask G hgamma hgap Z).PosSemidef :=
  Matrix.posSemidef_sum Z (fun v _ => whitenedStar_psd G hgamma hgap v)

/-- Reversible full-space unwhitening for the actual full smoothed mask. -/
theorem whitenedMask_le_iff {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma)
    (hdegree : ∀ v, G.degree v ≠ 0) (Z : Finset V) {r : ℝ} (hr : 0 ≤ r) :
    Loewner (whitenedMask G hgamma hgap Z) (r • 1) ↔
      ∀ f : V → ℝ, smoothedMask G Z f ≤ r * energy G f := by
  rw [whitenedMask_eq]
  exact (graph_whiten_iff G hgamma hgap (smoothedMaskMatrix_psd G Z).isHermitian
    (smoothedMaskMatrix_constants G hdegree Z) hr).trans
    (by simp only [smoothedMaskMatrix_quadratic])

/-- The exact summed whitened-star bound `sum C_v ≤ 2 I`. -/
theorem sum_whitenedStar_le {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma)
    (hdegree : ∀ v, G.degree v ≠ 0) :
    Loewner (∑ v, whitenedStar G hgamma hgap v) ((2 : ℝ) • 1) := by
  apply (whitenedMask_le_iff G hgamma hgap hdegree Finset.univ (by norm_num)).mpr
  exact sum_smoothed_stars_le G

/-- An actual committed graph may be tested in the SAME reference coordinates. -/
def whitenedLaplacian {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma)
    (J : SimpleGraph V) [DecidableRel J.Adj] : Matrix V V ℝ :=
  (gauge G hgamma hgap)ᵀ * J.lapMatrix ℝ * gauge G hgamma hgap

lemma whitenedLaplacian_le_iff {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma)
    (J : SimpleGraph V) [DecidableRel J.Adj] {r : ℝ} (hr : 0 ≤ r) :
    Loewner (whitenedLaplacian G hgamma hgap J) (r • 1) ↔
      ∀ f : V → ℝ, energy J f ≤ r * energy G f := by
  exact (graph_whiten_iff G hgamma hgap (SimpleGraph.posSemidef_lapMatrix ℝ J).isHermitian
    (J.lapMatrix_mulVec_const_eq_zero (R := ℝ)) hr).trans
    (by simp only [energy_eq_dotProduct])

/-- Coordinate access recovers ACTUAL original-reference degrees. -/
theorem coordinate_degree {gamma : ℝ} (hgamma : 0 < gamma) (hgap : HasGap G gamma)
    (J : SimpleGraph V) [DecidableRel J.Adj] {r : ℝ} (hr : 0 ≤ r)
    (h : Loewner (whitenedLaplacian G hgamma hgap J) (r • 1)) (v : V) :
    (J.degree v : ℝ) ≤ r * (G.degree v : ℝ) :=
  degree_le_of_energy_le G J ((whitenedLaplacian_le_iff G hgamma hgap J hr).mp h) v

end StarWindowGraphMatrix
