import Submission.StarWindowMatrixOrder

/-!
# Exact finite trace expansions

The small normalization tactic below uses only associativity and cyclicity
of trace. The fourth and sixth expansions enumerate all 16 and 64 words;
reversal uses real symmetry. No commutativity of the matrix product is assumed.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false

open Matrix
noncomputable section
namespace StarWindowMatrix

macro "sw_trace_rotate" : tactic =>
  `(tactic| (conv_lhs => rw [Matrix.trace_mul_comm]; try simp only [mul_assoc]))

macro "sw_trace_cyclic" : tactic =>
  `(tactic| ((try simp only [pow_succ, pow_zero, mul_one, one_mul, mul_assoc])
    <;> first
    | (rfl)
    | (sw_trace_rotate <;> rfl)
    | (sw_trace_rotate <;> sw_trace_rotate <;> rfl)
    | (sw_trace_rotate <;> sw_trace_rotate <;> sw_trace_rotate <;> rfl)
    | (sw_trace_rotate <;> sw_trace_rotate <;> sw_trace_rotate <;> sw_trace_rotate <;> rfl)
    | (sw_trace_rotate <;> sw_trace_rotate <;> sw_trace_rotate <;> sw_trace_rotate <;> sw_trace_rotate <;> rfl)
  ))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_reverse_pair (A B : Matrix ι ι ℝ) :
    (Aᵀ * B).trace = (Bᵀ * A).trace := by
  rw [← Matrix.trace_transpose (Aᵀ * B), Matrix.transpose_mul, Matrix.transpose_transpose]

lemma trace_add_sq (S Y : Matrix ι ι ℝ) :
    ((S + Y) ^ 2).trace = (S ^ 2).trace + 2 * (S * Y).trace + (Y ^ 2).trace := by
  simp only [pow_two, mul_add, add_mul, Matrix.trace_add]
  rw [Matrix.trace_mul_comm Y S]
  ring

/-- Exact cyclic trace expansion of the 4th power. -/
lemma trace_add_pow4 (S Y : Matrix ι ι ℝ) (_hS : S.IsHermitian)
    (_hY : Y.IsHermitian) :
    ((S + Y) ^ 4).trace =
      (S ^ 4).trace +
      4 * (S ^ 3 * Y).trace +
      4 * (S ^ 2 * Y ^ 2).trace +
      2 * (S * Y * S * Y).trace +
      4 * (S * Y ^ 3).trace +
      (Y ^ 4).trace := by
  have e2 : (S * (S * (Y * (S)))).trace = (S * (S * (S * (Y)))).trace := by
    sw_trace_cyclic
  have e4 : (S * (Y * (S * (S)))).trace = (S * (S * (S * (Y)))).trace := by
    sw_trace_cyclic
  have e6 : (S * (Y * (Y * (S)))).trace = (S * (S * (Y * (Y)))).trace := by
    sw_trace_cyclic
  have e8 : (Y * (S * (S * (S)))).trace = (S * (S * (S * (Y)))).trace := by
    sw_trace_cyclic
  have e9 : (Y * (S * (S * (Y)))).trace = (S * (S * (Y * (Y)))).trace := by
    sw_trace_cyclic
  have e10 : (Y * (S * (Y * (S)))).trace = (S * (Y * (S * (Y)))).trace := by
    sw_trace_cyclic
  have e11 : (Y * (S * (Y * (Y)))).trace = (S * (Y * (Y * (Y)))).trace := by
    sw_trace_cyclic
  have e12 : (Y * (Y * (S * (S)))).trace = (S * (S * (Y * (Y)))).trace := by
    sw_trace_cyclic
  have e13 : (Y * (Y * (S * (Y)))).trace = (S * (Y * (Y * (Y)))).trace := by
    sw_trace_cyclic
  have e14 : (Y * (Y * (Y * (S)))).trace = (S * (Y * (Y * (Y)))).trace := by
    sw_trace_cyclic
  simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, Matrix.trace_add, mul_assoc]
  simp only [e2, e4, e6, e8, e9, e10, e11, e12, e13, e14]
  ring

/-- Exact cyclic trace expansion of the 6th power. -/
lemma trace_add_pow6 (S Y : Matrix ι ι ℝ) (hS : S.IsHermitian)
    (hY : Y.IsHermitian) :
    ((S + Y) ^ 6).trace =
      (S ^ 6).trace +
      6 * (S ^ 5 * Y).trace +
      6 * (S ^ 4 * Y ^ 2).trace +
      6 * (S ^ 3 * Y * S * Y).trace +
      6 * (S ^ 3 * Y ^ 3).trace +
      3 * (S ^ 2 * Y * S ^ 2 * Y).trace +
      12 * (S ^ 2 * Y * S * Y ^ 2).trace +
      6 * (S ^ 2 * Y ^ 4).trace +
      2 * (S * Y * S * Y * S * Y).trace +
      6 * (S * Y * S * Y ^ 3).trace +
      3 * (S * Y ^ 2 * S * Y ^ 2).trace +
      6 * (S * Y ^ 5).trace +
      (Y ^ 6).trace := by
  have e2 : (S * (S * (S * (S * (Y * (S)))))).trace = (S * (S * (S * (S * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e4 : (S * (S * (S * (Y * (S * (S)))))).trace = (S * (S * (S * (S * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e6 : (S * (S * (S * (Y * (Y * (S)))))).trace = (S * (S * (S * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e8 : (S * (S * (Y * (S * (S * (S)))))).trace = (S * (S * (S * (S * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e10 : (S * (S * (Y * (S * (Y * (S)))))).trace = (S * (S * (S * (Y * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e12 : (S * (S * (Y * (Y * (S * (S)))))).trace = (S * (S * (S * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e13 : (S * (S * (Y * (Y * (S * (Y)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    rw [← Matrix.trace_transpose (S * (S * (Y * (Y * (S * (Y))))))]
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    <;> sw_trace_cyclic
  have e14 : (S * (S * (Y * (Y * (Y * (S)))))).trace = (S * (S * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e16 : (S * (Y * (S * (S * (S * (S)))))).trace = (S * (S * (S * (S * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e17 : (S * (Y * (S * (S * (S * (Y)))))).trace = (S * (S * (S * (Y * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e18 : (S * (Y * (S * (S * (Y * (S)))))).trace = (S * (S * (Y * (S * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e19 : (S * (Y * (S * (S * (Y * (Y)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    rw [← Matrix.trace_transpose (S * (Y * (S * (S * (Y * (Y))))))]
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    <;> sw_trace_cyclic
  have e20 : (S * (Y * (S * (Y * (S * (S)))))).trace = (S * (S * (S * (Y * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e22 : (S * (Y * (S * (Y * (Y * (S)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e24 : (S * (Y * (Y * (S * (S * (S)))))).trace = (S * (S * (S * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e25 : (S * (Y * (Y * (S * (S * (Y)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e26 : (S * (Y * (Y * (S * (Y * (S)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    rw [← Matrix.trace_transpose (S * (Y * (Y * (S * (Y * (S))))))]
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    <;> sw_trace_cyclic
  have e28 : (S * (Y * (Y * (Y * (S * (S)))))).trace = (S * (S * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e29 : (S * (Y * (Y * (Y * (S * (Y)))))).trace = (S * (Y * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e30 : (S * (Y * (Y * (Y * (Y * (S)))))).trace = (S * (S * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e32 : (Y * (S * (S * (S * (S * (S)))))).trace = (S * (S * (S * (S * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e33 : (Y * (S * (S * (S * (S * (Y)))))).trace = (S * (S * (S * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e34 : (Y * (S * (S * (S * (Y * (S)))))).trace = (S * (S * (S * (Y * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e35 : (Y * (S * (S * (S * (Y * (Y)))))).trace = (S * (S * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e36 : (Y * (S * (S * (Y * (S * (S)))))).trace = (S * (S * (Y * (S * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e37 : (Y * (S * (S * (Y * (S * (Y)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e38 : (Y * (S * (S * (Y * (Y * (S)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    rw [← Matrix.trace_transpose (Y * (S * (S * (Y * (Y * (S))))))]
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    <;> sw_trace_cyclic
  have e39 : (Y * (S * (S * (Y * (Y * (Y)))))).trace = (S * (S * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e40 : (Y * (S * (Y * (S * (S * (S)))))).trace = (S * (S * (S * (Y * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e41 : (Y * (S * (Y * (S * (S * (Y)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    rw [← Matrix.trace_transpose (Y * (S * (Y * (S * (S * (Y))))))]
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    <;> sw_trace_cyclic
  have e42 : (Y * (S * (Y * (S * (Y * (S)))))).trace = (S * (Y * (S * (Y * (S * (Y)))))).trace := by
    sw_trace_cyclic
  have e43 : (Y * (S * (Y * (S * (Y * (Y)))))).trace = (S * (Y * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e44 : (Y * (S * (Y * (Y * (S * (S)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e45 : (Y * (S * (Y * (Y * (S * (Y)))))).trace = (S * (Y * (Y * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e46 : (Y * (S * (Y * (Y * (Y * (S)))))).trace = (S * (Y * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e47 : (Y * (S * (Y * (Y * (Y * (Y)))))).trace = (S * (Y * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e48 : (Y * (Y * (S * (S * (S * (S)))))).trace = (S * (S * (S * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e49 : (Y * (Y * (S * (S * (S * (Y)))))).trace = (S * (S * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e50 : (Y * (Y * (S * (S * (Y * (S)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e51 : (Y * (Y * (S * (S * (Y * (Y)))))).trace = (S * (S * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e52 : (Y * (Y * (S * (Y * (S * (S)))))).trace = (S * (S * (Y * (S * (Y * (Y)))))).trace := by
    rw [← Matrix.trace_transpose (Y * (Y * (S * (Y * (S * (S))))))]
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    <;> sw_trace_cyclic
  have e53 : (Y * (Y * (S * (Y * (S * (Y)))))).trace = (S * (Y * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e54 : (Y * (Y * (S * (Y * (Y * (S)))))).trace = (S * (Y * (Y * (S * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e55 : (Y * (Y * (S * (Y * (Y * (Y)))))).trace = (S * (Y * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e56 : (Y * (Y * (Y * (S * (S * (S)))))).trace = (S * (S * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e57 : (Y * (Y * (Y * (S * (S * (Y)))))).trace = (S * (S * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e58 : (Y * (Y * (Y * (S * (Y * (S)))))).trace = (S * (Y * (S * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e59 : (Y * (Y * (Y * (S * (Y * (Y)))))).trace = (S * (Y * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e60 : (Y * (Y * (Y * (Y * (S * (S)))))).trace = (S * (S * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e61 : (Y * (Y * (Y * (Y * (S * (Y)))))).trace = (S * (Y * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  have e62 : (Y * (Y * (Y * (Y * (Y * (S)))))).trace = (S * (Y * (Y * (Y * (Y * (Y)))))).trace := by
    sw_trace_cyclic
  simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, Matrix.trace_add, mul_assoc]
  simp only [e2, e4, e6, e8, e10, e12, e13, e14, e16, e17, e18, e19, e20, e22, e24, e25, e26, e28, e29, e30, e32, e33, e34, e35, e36, e37, e38, e39, e40, e41, e42, e43, e44, e45, e46, e47, e48, e49, e50, e51, e52, e53, e54, e55, e56, e57, e58, e59, e60, e61, e62]
  ring

end StarWindowMatrix
