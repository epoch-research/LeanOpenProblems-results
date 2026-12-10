import Submission.StarWindowTraceMoments
import Submission.FiniteMarginalLaw

/-!
# Finite weighted matrix expectations and the one-step moment API

The probability input is the existing real-weight `FiniteLaw.Distribution`.
All matrix comparisons use explicit Euclidean Loewner order. There is no
conditional concentration or matrix tail hypothesis.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

open scoped BigOperators
open Matrix FiniteLaw
noncomputable section
namespace StarWindowMatrix

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Finite matrix expectation. -/
def matrixMean (μ : Distribution Ω) (X : Ω → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ ω, μ.weight ω • X ω

lemma expect_const (μ : Distribution Ω) (c : ℝ) : μ.expectation (fun _ => c) = c := by
  simp only [Distribution.expectation, ← Finset.sum_mul, μ.total, one_mul]

lemma expect_add (μ : Distribution Ω) (f g : Ω → ℝ) :
    μ.expectation (fun ω => f ω + g ω) = μ.expectation f + μ.expectation g := by
  simp only [Distribution.expectation, mul_add, Finset.sum_add_distrib]

lemma expect_mul (μ : Distribution Ω) (c : ℝ) (f : Ω → ℝ) :
    μ.expectation (fun ω => c * f ω) = c * μ.expectation f := by
  simp only [Distribution.expectation, mul_left_comm (μ.weight _) c, Finset.mul_sum]

lemma expect_mono (μ : Distribution Ω) {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    μ.expectation f ≤ μ.expectation g := by
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (μ.nonneg ω)

lemma expect_nonneg (μ : Distribution Ω) {f : Ω → ℝ} (h : ∀ ω, 0 ≤ f ω) :
    0 ≤ μ.expectation f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (h ω)

lemma matrixMean_const (μ : Distribution Ω) (A : Matrix ι ι ℝ) :
    matrixMean μ (fun _ => A) = A := by
  simp only [matrixMean, ← Finset.sum_smul, μ.total, one_smul]

lemma matrixMean_add (μ : Distribution Ω) (X Z : Ω → Matrix ι ι ℝ) :
    matrixMean μ (fun ω => X ω + Z ω) = matrixMean μ X + matrixMean μ Z := by
  simp only [matrixMean, smul_add, Finset.sum_add_distrib]

lemma matrixMean_sub (μ : Distribution Ω) (X Z : Ω → Matrix ι ι ℝ) :
    matrixMean μ (fun ω => X ω - Z ω) = matrixMean μ X - matrixMean μ Z := by
  simp only [matrixMean, smul_sub, Finset.sum_sub_distrib]

lemma matrixMean_mul_left (μ : Distribution Ω) (A : Matrix ι ι ℝ)
    (X : Ω → Matrix ι ι ℝ) :
    matrixMean μ (fun ω => A * X ω) = A * matrixMean μ X := by
  simp only [matrixMean, Finset.mul_sum, Matrix.mul_smul]

lemma matrixMean_mul_right (μ : Distribution Ω) (X : Ω → Matrix ι ι ℝ)
    (A : Matrix ι ι ℝ) :
    matrixMean μ (fun ω => X ω * A) = matrixMean μ X * A := by
  simp only [matrixMean, Finset.sum_mul, Matrix.smul_mul]

lemma trace_matrixMean (μ : Distribution Ω) (X : Ω → Matrix ι ι ℝ) :
    (matrixMean μ X).trace = μ.expectation (fun ω => (X ω).trace) := by
  simp only [matrixMean, Distribution.expectation, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

lemma expect_trace_mul (μ : Distribution Ω) (A : Matrix ι ι ℝ)
    (X : Ω → Matrix ι ι ℝ) :
    μ.expectation (fun ω => (A * X ω).trace) = (A * matrixMean μ X).trace := by
  rw [← matrixMean_mul_left, trace_matrixMean]

lemma matrixMean_hermitian (μ : Distribution Ω) {X : Ω → Matrix ι ι ℝ}
    (hX : ∀ ω, (X ω).IsHermitian) : (matrixMean μ X).IsHermitian := by
  exact isSelfAdjoint_sum Finset.univ fun ω _ => (hX ω).smul (by apply IsSelfAdjoint.all)

lemma matrixMean_loewner (μ : Distribution Ω) {X Z : Ω → Matrix ι ι ℝ}
    (h : ∀ ω, Loewner (X ω) (Z ω)) : Loewner (matrixMean μ X) (matrixMean μ Z) := by
  rw [Loewner, ← matrixMean_sub]
  exact Matrix.posSemidef_sum Finset.univ fun ω _ => (h ω).smul (μ.nonneg ω)

lemma expect_linear_zero (μ : Distribution Ω) {Y : Ω → Matrix ι ι ℝ}
    (hY : matrixMean μ Y = 0) (A : Matrix ι ι ℝ) :
    μ.expectation (fun ω => (A * Y ω).trace) = 0 := by
  rw [expect_trace_mul, hY, mul_zero, Matrix.trace_zero]

lemma trace_square_mul_le {T A : Matrix ι ι ℝ} (hT : T.IsHermitian) {v : ℝ}
    (hA : Loewner A (v • 1)) : (T ^ 2 * A).trace ≤ v * (T ^ 2).trace := by
  have h := loewner_trace (loewner_conjugate hA T)
  have he : (Tᵀ * A * T).trace = (T ^ 2 * A).trace := by
    rw [hermitian_transpose hT]
    sw_trace_cyclic
  rw [he] at h
  simpa only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.trace_smul,
    smul_eq_mul, hermitian_transpose hT, ← pow_two] using h

lemma expect_trace_square_mul_le (μ : Distribution Ω) {Y : Ω → Matrix ι ι ℝ}
    {v : ℝ} (hV : Loewner (matrixMean μ (fun ω => Y ω ^ 2)) (v • 1))
    {T : Matrix ι ι ℝ} (hT : T.IsHermitian) :
    μ.expectation (fun ω => (T ^ 2 * Y ω ^ 2).trace) ≤ v * (T ^ 2).trace := by
  rw [expect_trace_mul]
  exact trace_square_mul_le hT hV

lemma expect_trace_sq_le (μ : Distribution Ω) {Y : Ω → Matrix ι ι ℝ}
    {v : ℝ} (hV : Loewner (matrixMean μ (fun ω => Y ω ^ 2)) (v • 1)) :
    μ.expectation (fun ω => (Y ω ^ 2).trace) ≤ (Fintype.card ι : ℝ) * v := by
  have h := loewner_trace hV
  simpa only [trace_matrixMean, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    mul_comm v] using h

/-- Second one-step moment; only centering and the conditional variance bound are needed. -/
theorem one_step_second (μ : Distribution Ω) (S : Matrix ι ι ℝ)
    (Y : Ω → Matrix ι ι ℝ) {v : ℝ} (h0 : matrixMean μ Y = 0)
    (hV : Loewner (matrixMean μ (fun ω => Y ω ^ 2)) (v • 1)) :
    μ.expectation (fun ω => ((S + Y ω) ^ 2).trace) ≤
      (S ^ 2).trace + (Fintype.card ι : ℝ) * v := by
  simp_rw [trace_add_sq]
  rw [expect_add, expect_add, expect_const, expect_mul, expect_linear_zero μ h0]
  simp only [mul_zero, add_zero]
  exact add_le_add le_rfl (expect_trace_sq_le μ hV)

/-- Fourth one-step moment in finite real weights. -/
theorem one_step_fourth (μ : Distribution Ω) {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (Y : Ω → Matrix ι ι ℝ) (hY : ∀ ω, (Y ω).IsHermitian)
    {R v : ℝ} (h0 : matrixMean μ Y = 0)
    (hR : ∀ ω, Loewner (Y ω ^ 2) (R ^ 2 • 1))
    (hV : Loewner (matrixMean μ (fun ω => Y ω ^ 2)) (v • 1)) :
    μ.expectation (fun ω => ((S + Y ω) ^ 4).trace) ≤
      (S ^ 4).trace + 8 * v * (S ^ 2).trace + 3 * R ^ 2 * v * (Fintype.card ι : ℝ) := by
  have h := expect_mono μ fun ω => trace_fourth_increment hS (hY ω) (hR ω)
  simp only [expect_add, expect_mul, expect_const, expect_linear_zero μ h0,
    mul_zero, add_zero] at h
  have h2 := expect_trace_square_mul_le μ hV hS
  have hc := expect_trace_sq_le μ hV
  nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 3 * R ^ 2 by positivity)]

/-- Sixth one-step moment, with the constants `25,28,4`. -/
theorem one_step_sixth (μ : Distribution Ω) {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (Y : Ω → Matrix ι ι ℝ) (hY : ∀ ω, (Y ω).IsHermitian)
    {R v : ℝ} (h0 : matrixMean μ Y = 0)
    (hR : ∀ ω, Loewner (Y ω ^ 2) (R ^ 2 • 1))
    (hV : Loewner (matrixMean μ (fun ω => Y ω ^ 2)) (v • 1)) :
    μ.expectation (fun ω => ((S + Y ω) ^ 6).trace) ≤
      (S ^ 6).trace + 25 * v * (S ^ 4).trace + 28 * R ^ 2 * v * (S ^ 2).trace +
      4 * R ^ 4 * v * (Fintype.card ι : ℝ) := by
  have h := expect_mono μ fun ω => trace_sixth_increment hS (hY ω) (hR ω)
  simp only [expect_add, expect_mul, expect_const, expect_linear_zero μ h0,
    mul_zero, add_zero] at h
  have h4 := expect_trace_square_mul_le μ hV (hS.pow 2)
  rw [← pow_mul] at h4
  have h2 := expect_trace_square_mul_le μ hV hS
  have hc := expect_trace_sq_le μ hV
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 28 * R ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 4 * R ^ 4 by positivity)]

/-- All three advertised one-step bounds, from the actual interval and variance hypotheses. -/
theorem one_step_moments (μ : Distribution Ω) {S : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (Y : Ω → Matrix ι ι ℝ) (hY : ∀ ω, (Y ω).IsHermitian)
    {R v : ℝ} (h0 : matrixMean μ Y = 0)
    (hl : ∀ ω, Loewner ((-R) • 1) (Y ω)) (hu : ∀ ω, Loewner (Y ω) (R • 1))
    (hV : Loewner (matrixMean μ (fun ω => Y ω ^ 2)) (v • 1)) :
    (μ.expectation (fun ω => ((S + Y ω) ^ 2).trace) ≤
      (S ^ 2).trace + (Fintype.card ι : ℝ) * v) ∧
    (μ.expectation (fun ω => ((S + Y ω) ^ 4).trace) ≤
      (S ^ 4).trace + 8 * v * (S ^ 2).trace + 3 * R ^ 2 * v * (Fintype.card ι : ℝ)) ∧
    (μ.expectation (fun ω => ((S + Y ω) ^ 6).trace) ≤
      (S ^ 6).trace + 25 * v * (S ^ 4).trace + 28 * R ^ 2 * v * (S ^ 2).trace +
        4 * R ^ 4 * v * (Fintype.card ι : ℝ)) := by
  have hs ω := square_le_of_bounds (hY ω) (hl ω) (hu ω)
  exact ⟨one_step_second μ S Y h0 hV, one_step_fourth μ hS Y hY h0 hs hV,
    one_step_sixth μ hS Y hY h0 hs hV⟩

end StarWindowMatrix
