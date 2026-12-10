import Submission.StarWindowTraceAlgebra

/-!
# Elementary Frobenius inequalities for the fixed trace moments

Only positivity of transpose squares, cyclic trace, and the Euclidean
Loewner bound on `Y²` are used. The Young inequality is deliberately
unnormalized, so zero risk never requires a separate division argument.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

open Matrix
noncomputable section
namespace StarWindowMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared real Frobenius norm, with no norm instance ambiguity. -/
def frobSq (A : Matrix ι ι ℝ) : ℝ := (Aᵀ * A).trace

lemma frobSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobSq A := by
  simpa only [frobSq, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg

lemma frobSq_transpose (A : Matrix ι ι ℝ) : frobSq Aᵀ = frobSq A := by
  simp only [frobSq, Matrix.transpose_transpose]
  exact Matrix.trace_mul_comm _ _

lemma frobSq_of_hermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    frobSq A = (A ^ 2).trace := by
  simp only [frobSq, hermitian_transpose hA, pow_two]

/-- Frobenius Young, obtained by expanding the nonnegative square of `A-B`. -/
lemma trace_young (A B : Matrix ι ι ℝ) :
    2 * (Aᵀ * B).trace ≤ frobSq A + frobSq B := by
  have h := frobSq_nonneg (A - B)
  simp only [frobSq, Matrix.transpose_sub, sub_mul, mul_sub, Matrix.trace_sub] at h ⊢
  rw [trace_reverse_pair B A] at h
  linarith

lemma trace_mul_self_le (A : Matrix ι ι ℝ) : (A * A).trace ≤ frobSq A := by
  have h := trace_young Aᵀ A
  rw [Matrix.transpose_transpose, frobSq_transpose] at h
  linarith

lemma frobSq_mul_of_hermitian {S Y : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hY : Y.IsHermitian) :
    frobSq (S * Y) = (S ^ 2 * Y ^ 2).trace := by
  simp only [frobSq, Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
  sw_trace_cyclic

lemma frobSq_sandwich_le {S Y : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hY : Y.IsHermitian) :
    frobSq (S * Y * S) ≤ frobSq (S ^ 2 * Y) := by
  calc
    frobSq (S * Y * S) = ((S ^ 2 * Y) * (S ^ 2 * Y)).trace := by
      simp only [frobSq, Matrix.transpose_mul, hermitian_transpose hS,
        hermitian_transpose hY]
      sw_trace_cyclic
    _ ≤ frobSq (S ^ 2 * Y) := trace_mul_self_le _

/-- Multiplication on the left contracts Frobenius norm according to `Y² ≤ r I`. -/
lemma frobSq_mul_left_le {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian)
    {r : ℝ} (hr : Loewner (Y ^ 2) (r • 1)) (A : Matrix ι ι ℝ) :
    frobSq (Y * A) ≤ r * frobSq A := by
  have h := loewner_trace (loewner_conjugate hr A)
  simpa only [frobSq, Matrix.transpose_mul, hermitian_transpose hY,
    pow_two, mul_assoc, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
    Matrix.trace_smul, smul_eq_mul] using h

/-- The same contraction on the right, by transposition. -/
lemma frobSq_mul_right_le {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian)
    {r : ℝ} (hr : Loewner (Y ^ 2) (r • 1)) (A : Matrix ι ι ℝ) :
    frobSq (A * Y) ≤ r * frobSq A := by
  have h := frobSq_mul_left_le hY hr Aᵀ
  rw [← frobSq_transpose (Y * Aᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose, hermitian_transpose hY, frobSq_transpose] at h
  exact h

lemma frobSq_pow_two_le {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    frobSq (Y ^ 2) ≤ R ^ 2 * (Y ^ 2).trace := by
  simpa only [← pow_two, frobSq_of_hermitian hY] using frobSq_mul_left_le hY hr Y

lemma frobSq_pow_three_le {Y : Matrix ι ι ℝ} (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    frobSq (Y ^ 3) ≤ R ^ 4 * (Y ^ 2).trace := by
  calc
    frobSq (Y ^ 3) = frobSq (Y * Y ^ 2) := by rw [← pow_succ']
    _ ≤ R ^ 2 * frobSq (Y ^ 2) := frobSq_mul_left_le hY hr _
    _ ≤ R ^ 2 * (R ^ 2 * (Y ^ 2).trace) :=
      mul_le_mul_of_nonneg_left (frobSq_pow_two_le hY hr) (sq_nonneg _)
    _ = R ^ 4 * (Y ^ 2).trace := by ring

end StarWindowMatrix
