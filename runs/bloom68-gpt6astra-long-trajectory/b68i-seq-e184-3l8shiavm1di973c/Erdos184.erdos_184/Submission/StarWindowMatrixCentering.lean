import Submission.StarWindowMatrixFiniteLaw

/-!
# PSD centering and conditional variance adapters

`IncrementControl` contains only the local martingale inputs: symmetry,
zero finite mean, two-sided Euclidean bounds, and a variance bound.
Its fields are not a moment or tail oracle. The adapters here prove those
fields for whole PSD increments and for rare fixed-matrix indicators.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

open scoped BigOperators Classical
open Matrix FiniteLaw
noncomputable section
namespace StarWindowMatrix

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Exactly the local hypotheses of a bounded symmetric martingale difference. -/
structure IncrementControl (μ : Distribution Ω) (Y : Ω → Matrix ι ι ℝ) (R v : ℝ) : Prop where
  hermitian : ∀ ω, (Y ω).IsHermitian
  centered : matrixMean μ Y = 0
  lower : ∀ ω, Loewner ((-R) • 1) (Y ω)
  upper : ∀ ω, Loewner (Y ω) (R • 1)
  variance : Loewner (matrixMean μ (fun ω => Y ω ^ 2)) (v • 1)

lemma IncrementControl.square {μ : Distribution Ω} {Y : Ω → Matrix ι ι ℝ} {R v : ℝ}
    (h : IncrementControl μ Y R v) (ω : Ω) : Loewner (Y ω ^ 2) (R ^ 2 • 1) :=
  square_le_of_bounds (h.hermitian ω) (h.lower ω) (h.upper ω)

lemma loewner_scalar {a b : ℝ} (h : a ≤ b) :
    Loewner (a • (1 : Matrix ι ι ℝ)) (b • 1) := by
  simpa only [Loewner, sub_smul] using
    (Matrix.PosSemidef.one (n := ι) (R := ℝ)).smul (sub_nonneg.mpr h)

lemma matrixMean_posSemidef (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ}
    (hX : ∀ ω, (X ω).PosSemidef) : (matrixMean μ X).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ fun ω _ => (hX ω).smul (μ.nonneg ω)

lemma matrixMean_le_scalar (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ} {R : ℝ}
    (hX : ∀ ω, Loewner (X ω) (R • 1)) : Loewner (matrixMean μ X) (R • 1) := by
  simpa only [matrixMean_const] using matrixMean_loewner μ hX

/-- Centering an actual finite matrix-valued random variable. -/
def centered (μ : Distribution Ω) (X : Ω → Matrix ι ι ℝ) (ω : Ω) : Matrix ι ι ℝ :=
  X ω - matrixMean μ X

lemma centered_mean (μ : Distribution Ω) (X : Ω → Matrix ι ι ℝ) :
    matrixMean μ (centered μ X) = 0 := by
  change matrixMean μ (fun ω => X ω - matrixMean μ X) = 0
  rw [matrixMean_sub, matrixMean_const, sub_self]

lemma centered_hermitian (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ}
    (hX : ∀ ω, (X ω).IsHermitian) (ω : Ω) : (centered μ X ω).IsHermitian :=
  (hX ω).sub (matrixMean_hermitian μ hX)

lemma centered_lower (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ} {R : ℝ}
    (hX : ∀ ω, (X ω).PosSemidef) (hR : ∀ ω, Loewner (X ω) (R • 1)) (ω : Ω) :
    Loewner ((-R) • 1) (centered μ X ω) := by
  have h := (hX ω).add (matrixMean_le_scalar μ hR)
  convert h using 1
  simp only [Loewner, centered, neg_smul]
  abel_nf

lemma centered_upper (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ} {R : ℝ}
    (hX : ∀ ω, (X ω).PosSemidef) (hR : ∀ ω, Loewner (X ω) (R • 1)) (ω : Ω) :
    Loewner (centered μ X ω) (R • 1) := by
  have h := (hR ω).add (matrixMean_posSemidef μ hX)
  convert h using 1
  simp only [Loewner, centered]
  abel_nf

/-- Exact noncommutative finite variance identity, with both cross terms evaluated. -/
theorem centered_variance_identity (μ : Distribution Ω) (X : Ω → Matrix ι ι ℝ) :
    matrixMean μ (fun ω => centered μ X ω ^ 2) =
      matrixMean μ (fun ω => X ω ^ 2) - matrixMean μ X ^ 2 := by
  have he (ω : Ω) : centered μ X ω ^ 2 = X ω ^ 2 - X ω * matrixMean μ X -
      matrixMean μ X * X ω + matrixMean μ X ^ 2 := by
    unfold centered
    noncomm_ring
  simp_rw [he]
  rw [matrixMean_add, matrixMean_sub, matrixMean_sub, matrixMean_mul_right,
    matrixMean_mul_left, matrixMean_const]
  noncomm_ring

/-- `E[(X-EX)²] ≤ E[X²]` in Euclidean Loewner order. -/
theorem centered_variance_le (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ}
    (hX : ∀ ω, (X ω).IsHermitian) :
    Loewner (matrixMean μ (fun ω => centered μ X ω ^ 2))
      (matrixMean μ (fun ω => X ω ^ 2)) := by
  rw [Loewner, centered_variance_identity, sub_sub_cancel]
  exact square_posSemidef (matrixMean_hermitian μ hX)

lemma psd_square_le {X : Matrix ι ι ℝ} (hX : X.PosSemidef) {R : ℝ}
    (hR : 0 ≤ R) (hu : Loewner X (R • 1)) : Loewner (X ^ 2) (R ^ 2 • 1) := by
  apply square_le_of_bounds hX.isHermitian _ hu
  apply loewner_trans (B := 0) _ ((loewner_zero_iff X).mpr hX)
  simpa only [zero_smul] using (loewner_scalar (ι := ι) (neg_nonpos.mpr hR))

/-- A bounded PSD variable, centered, has the claimed interval and any supplied
bound on its *uncentered* second moment as a valid variance proxy. -/
theorem psd_centered_control (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ} {R v : ℝ}
    (hX : ∀ ω, (X ω).PosSemidef) (hR : ∀ ω, Loewner (X ω) (R • 1))
    (hV : Loewner (matrixMean μ (fun ω => X ω ^ 2)) (v • 1)) :
    IncrementControl μ (centered μ X) R v where
  hermitian := centered_hermitian μ fun ω => (hX ω).isHermitian
  centered := centered_mean μ X
  lower := centered_lower μ hX hR
  upper := centered_upper μ hX hR
  variance := loewner_trans (centered_variance_le μ fun ω => (hX ω).isHermitian) hV

/-- Whole-increment adapter: the deterministic proxy is `R²`. -/
theorem whole_psd_control (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ} {R : ℝ}
    (hR0 : 0 ≤ R) (hX : ∀ ω, (X ω).PosSemidef) (hR : ∀ ω, Loewner (X ω) (R • 1)) :
    IncrementControl μ (centered μ X) R (R ^ 2) := by
  apply psd_centered_control μ hX hR
  exact matrixMean_le_scalar μ fun ω => psd_square_le (hX ω) hR0 (hR ω)

lemma matrixMean_indicator (μ : Distribution Ω) (P : Ω → Prop) [DecidablePred P]
    (B : Matrix ι ι ℝ) :
    matrixMean μ (fun ω => if P ω then B else 0) = μ.prob P • B := by
  classical
  simp only [matrixMean, Distribution.prob, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : P ω <;> simp [h]

/-- Rare-indicator adapter with actual event probability bounded by `pi`.
No independence from any external past is asserted or needed. -/
theorem indicator_psd_control (μ : Distribution Ω) (P : Ω → Prop) [DecidablePred P]
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) {R pi : ℝ} (hR0 : 0 ≤ R)
    (hBR : Loewner B (R • 1)) (hp : μ.prob P ≤ pi) :
    IncrementControl μ (centered μ (fun ω => if P ω then B else 0)) R (pi * R ^ 2) := by
  classical
  have hz : Loewner (0 : Matrix ι ι ℝ) (R • 1) := by
    simpa only [zero_smul] using loewner_scalar (ι := ι) hR0
  apply psd_centered_control μ
    (fun ω => by split_ifs <;> first | exact hB | exact Matrix.PosSemidef.zero)
    (fun ω => by split_ifs <;> first | exact hBR | exact hz)
  have he : matrixMean μ (fun ω => (if P ω then B else 0) ^ 2) = μ.prob P • B ^ 2 := by
    have hpoint (ω : Ω) : (if P ω then B else 0) ^ 2 = if P ω then B ^ 2 else 0 := by
      split_ifs <;> simp
    simp_rw [hpoint]
    exact matrixMean_indicator μ P (B ^ 2)
  rw [he]
  apply loewner_trans (loewner_smul (psd_square_le hB hR0 hBR) (μ.prob_nonneg P))
  simpa only [smul_smul] using
    (loewner_scalar (ι := ι) (mul_le_mul_of_nonneg_right hp (sq_nonneg R)))

end StarWindowMatrix
