import Submission.StarWindowTraceFrobenius

/-!
# Pointwise fourth and sixth trace-moment increments

These inequalities are deterministic. Every mixed word is bounded before
expectation, using only Frobenius Young and a bound on the symmetric square.
The linear word remains explicit, for subsequent finite centering.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 0

open Matrix
noncomputable section
namespace StarWindowMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma frobSq_sq_mul {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian) :
    frobSq (S ^ 2 * Y) = (S ^ 4 * Y ^ 2).trace := by
  rw [frobSq_mul_of_hermitian (hS.pow 2) hY, ← pow_mul]

lemma frobSq_mul_sq_le {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    frobSq (S * Y ^ 2) ≤ R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have h := frobSq_mul_right_le hY hr (S * Y)
  simpa only [mul_assoc, ← pow_two, frobSq_mul_of_hermitian hS hY] using h

lemma frobSq_risk_sandwich_le {S Y : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    frobSq (Y * S * Y) ≤ R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have h := frobSq_mul_left_le hY hr (S * Y)
  simpa only [mul_assoc, frobSq_mul_of_hermitian hS hY] using h

/-- The two-Y fourth word, without any risk hypothesis. -/
lemma trace_SYSY_le {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian) :
    (S * Y * S * Y).trace ≤ (S ^ 2 * Y ^ 2).trace := by
  have h := trace_mul_self_le (S * Y)
  simpa only [mul_assoc, frobSq_mul_of_hermitian hS hY] using h

/-- Cubic fourth word, in the form needed by the fixed constants. -/
lemma trace_SY3_young {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    2 * (S * Y ^ 3).trace ≤ (S ^ 2 * Y ^ 2).trace + R ^ 2 * (Y ^ 2).trace := by
  have he : ((S * Y)ᵀ * Y ^ 2).trace = (S * Y ^ 3).trace := by
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    sw_trace_cyclic
  have h := trace_young (S * Y) (Y ^ 2)
  rw [he, frobSq_mul_of_hermitian hS hY] at h
  exact h.trans (add_le_add le_rfl (frobSq_pow_two_le hY hr))

/-- Deterministic fourth trace increment. The only unbounded-in-sign term is linear in `Y`. -/
theorem trace_fourth_increment {S Y : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hY : Y.IsHermitian) {R : ℝ}
    (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    ((S + Y) ^ 4).trace ≤ (S ^ 4).trace + 4 * (S ^ 3 * Y).trace +
      8 * (S ^ 2 * Y ^ 2).trace + 3 * R ^ 2 * (Y ^ 2).trace := by
  have h2 := trace_SYSY_le hS hY
  have h3 := trace_SY3_young hS hY hr
  have h4 := frobSq_pow_two_le hY hr
  rw [frobSq_of_hermitian (hY.pow 2), ← pow_mul] at h4
  rw [trace_add_pow4 S Y hS hY]
  linarith

/-- The separated two-Y sixth word. -/
lemma trace_S3YSY_le {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian) :
    (S ^ 3 * Y * S * Y).trace ≤ (S ^ 4 * Y ^ 2).trace := by
  have he : ((S ^ 2 * Y)ᵀ * (S * Y * S)).trace = (S ^ 3 * Y * S * Y).trace := by
    simp only [Matrix.transpose_mul, Matrix.transpose_pow,
      hermitian_transpose hS, hermitian_transpose hY]
    sw_trace_cyclic
  have h := trace_young (S ^ 2 * Y) (S * Y * S)
  rw [he, frobSq_sq_mul hS hY] at h
  have hs := frobSq_sandwich_le hS hY
  rw [frobSq_sq_mul hS hY] at hs
  linarith

lemma trace_S2YS2Y_le {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian) :
    (S ^ 2 * Y * S ^ 2 * Y).trace ≤ (S ^ 4 * Y ^ 2).trace := by
  have h := trace_mul_self_le (S ^ 2 * Y)
  simpa only [mul_assoc, frobSq_sq_mul hS hY] using h

/-- Three-Y gap type `(3,0,0)`. -/
lemma trace_S3Y3_young {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    2 * (S ^ 3 * Y ^ 3).trace ≤
      (S ^ 4 * Y ^ 2).trace + R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have he : ((S ^ 2 * Y)ᵀ * (S * Y ^ 2)).trace = (S ^ 3 * Y ^ 3).trace := by
    simp only [Matrix.transpose_mul, Matrix.transpose_pow,
      hermitian_transpose hS, hermitian_transpose hY]
    sw_trace_cyclic
  have h := trace_young (S ^ 2 * Y) (S * Y ^ 2)
  rw [he, frobSq_sq_mul hS hY] at h
  exact h.trans (add_le_add le_rfl (frobSq_mul_sq_le hS hY hr))

/-- Three-Y gap type `(2,1,0)`; reversal gives its mirror. -/
lemma trace_S2YSY2_young {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    2 * (S ^ 2 * Y * S * Y ^ 2).trace ≤
      (S ^ 4 * Y ^ 2).trace + R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have he : ((S ^ 2 * Y)ᵀ * (Y * S * Y)).trace = (S ^ 2 * Y * S * Y ^ 2).trace := by
    simp only [Matrix.transpose_mul, Matrix.transpose_pow,
      hermitian_transpose hS, hermitian_transpose hY]
    sw_trace_cyclic
  have h := trace_young (S ^ 2 * Y) (Y * S * Y)
  rw [he, frobSq_sq_mul hS hY] at h
  exact h.trans (add_le_add le_rfl (frobSq_risk_sandwich_le hS hY hr))

/-- Three-Y gap type `(1,1,1)`. -/
lemma trace_SYSYSY_young {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    2 * (S * Y * S * Y * S * Y).trace ≤
      (S ^ 4 * Y ^ 2).trace + R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have he : ((S * Y * S)ᵀ * (Y * S * Y)).trace = (S * Y * S * Y * S * Y).trace := by
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    sw_trace_cyclic
  have h := trace_young (S * Y * S) (Y * S * Y)
  rw [he] at h
  have hs := frobSq_sandwich_le hS hY
  rw [frobSq_sq_mul hS hY] at hs
  exact h.trans (add_le_add hs (frobSq_risk_sandwich_le hS hY hr))

lemma trace_S2Y4_le {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    (S ^ 2 * Y ^ 4).trace ≤ R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have h := frobSq_mul_sq_le hS hY hr
  rwa [frobSq_mul_of_hermitian hS (hY.pow 2), ← pow_mul] at h

lemma trace_SYSY3_le {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    (S * Y * S * Y ^ 3).trace ≤ R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have he : ((Y * S * Y)ᵀ * (S * Y ^ 2)).trace = (S * Y * S * Y ^ 3).trace := by
    simp only [Matrix.transpose_mul, hermitian_transpose hS, hermitian_transpose hY]
    sw_trace_cyclic
  have h := trace_young (Y * S * Y) (S * Y ^ 2)
  rw [he] at h
  have h1 := frobSq_risk_sandwich_le hS hY hr
  have h2 := frobSq_mul_sq_le hS hY hr
  linarith

lemma trace_SY2SY2_le {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    (S * Y ^ 2 * S * Y ^ 2).trace ≤ R ^ 2 * (S ^ 2 * Y ^ 2).trace := by
  have h := (trace_mul_self_le (S * Y ^ 2)).trans (frobSq_mul_sq_le hS hY hr)
  simpa only [mul_assoc] using h

/-- Five-Y word: the choice `SY²,Y³` avoids division by `R`. -/
lemma trace_SY5_young {S Y : Matrix ι ι ℝ} (hS : S.IsHermitian) (hY : Y.IsHermitian)
    {R : ℝ} (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    2 * (S * Y ^ 5).trace ≤
      R ^ 2 * (S ^ 2 * Y ^ 2).trace + R ^ 4 * (Y ^ 2).trace := by
  have he : ((S * Y ^ 2)ᵀ * Y ^ 3).trace = (S * Y ^ 5).trace := by
    simp only [Matrix.transpose_mul, Matrix.transpose_pow,
      hermitian_transpose hS, hermitian_transpose hY]
    sw_trace_cyclic
  have h := trace_young (S * Y ^ 2) (Y ^ 3)
  rw [he] at h
  exact h.trans (add_le_add (frobSq_mul_sq_le hS hY hr) (frobSq_pow_three_le hY hr))

/-- Deterministic fixed-sixth-moment increment, with all 64 trace words accounted for. -/
theorem trace_sixth_increment {S Y : Matrix ι ι ℝ}
    (hS : S.IsHermitian) (hY : Y.IsHermitian) {R : ℝ}
    (hr : Loewner (Y ^ 2) (R ^ 2 • 1)) :
    ((S + Y) ^ 6).trace ≤ (S ^ 6).trace + 6 * (S ^ 5 * Y).trace +
      25 * (S ^ 4 * Y ^ 2).trace + 28 * R ^ 2 * (S ^ 2 * Y ^ 2).trace +
      4 * R ^ 4 * (Y ^ 2).trace := by
  have h21 := trace_S3YSY_le hS hY
  have h22 := trace_S2YS2Y_le hS hY
  have h31 := trace_S3Y3_young hS hY hr
  have h32 := trace_S2YSY2_young hS hY hr
  have h33 := trace_SYSYSY_young hS hY hr
  have h41 := trace_S2Y4_le hS hY hr
  have h42 := trace_SYSY3_le hS hY hr
  have h43 := trace_SY2SY2_le hS hY hr
  have h5 := trace_SY5_young hS hY hr
  have h6 := frobSq_pow_three_le hY hr
  rw [frobSq_of_hermitian (hY.pow 3), ← pow_mul] at h6
  rw [trace_add_pow6 S Y hS hY]
  linarith

end StarWindowMatrix
