import Submission.GPY.ZetaHorizontal

/-!
# Explicit constants for the 3-4-1 zero-free argument

The classical trigonometric-product inequality becomes quantitative once a
logarithmic bound for zeta and a quadratic-logarithmic derivative bound are
available.  This file supplies the elementary real algebra and defines a
conservative strip width of order `log(T)^(-9)`.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 8000000
namespace GPY.ZetaZeroFreeConstants

/-- Uniform vertical zeta bound coefficient. -/
noncomputable def zetaB : ℝ := 8 * Real.exp 1

/-- Uniform vertical zeta derivative coefficient. -/
noncomputable def zetaD : ℝ := 32 * Real.exp 1

/-- Coefficient absorbing the horizontal displacement by two strip widths. -/
noncomputable def zetaE : ℝ := 1 + 2 * zetaD

/-- The denominator in the deliberately weak zero-free strip. -/
noncomputable def zetaK (A : ℝ) : ℝ := A ^ 3 * zetaB * zetaE ^ 4 + 2

/-- A logarithmic-power strip width. -/
noncomputable def zetaWidth (A L : ℝ) : ℝ := (2 * zetaK A * L ^ 9)⁻¹

theorem zetaB_pos : 0 < zetaB := by dsimp [zetaB]; positivity
theorem zetaD_pos : 0 < zetaD := by dsimp [zetaD]; positivity
theorem zetaE_pos : 0 < zetaE := by dsimp [zetaE]; have := zetaD_pos; positivity

theorem zetaK_ge_two (A : ℝ) (hA : 0 ≤ A) : 2 ≤ zetaK A := by
  dsimp [zetaK]
  have hB := zetaB_pos
  have hE := zetaE_pos
  have hn : 0 ≤ A ^ 3 * zetaB * zetaE ^ 4 := by positivity
  linarith

theorem zetaK_pos (A : ℝ) (hA : 0 ≤ A) : 0 < zetaK A := by
  have := zetaK_ge_two A hA
  linarith

theorem zetaWidth_pos (A L : ℝ) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    0 < zetaWidth A L := by
  dsimp [zetaWidth]
  have := zetaK_pos A hA
  positivity

/-- The width is small enough that the Cauchy derivative estimate applies
on both sides of the 1-line. -/
theorem zetaWidth_le_quarter_log (A L : ℝ) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    zetaWidth A L ≤ 1 / (4 * L) := by
  have hLp : 0 < L := by linarith
  have hK : 2 ≤ zetaK A := zetaK_ge_two A hA
  have hKp : 0 < zetaK A := by linarith
  have hL8 : 1 ≤ L ^ 8 := one_le_pow₀ hL
  have hL9 : L ≤ L ^ 9 := by
    have h := mul_le_mul_of_nonneg_left hL8 hLp.le
    simpa only [mul_one, pow_succ, mul_comm] using h
  have hden : 4 * L ≤ 2 * zetaK A * L ^ 9 := by
    calc
      _ ≤ 4 * L ^ 9 := mul_le_mul_of_nonneg_left hL9 (by norm_num)
      _ ≤ 2 * zetaK A * L ^ 9 := by nlinarith [pow_nonneg hLp.le 9]
  dsimp [zetaWidth]
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) hden

theorem zetaWidth_le_quarter (A L : ℝ) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    zetaWidth A L ≤ 1 / 4 := by
  have h := zetaWidth_le_quarter_log A L hA hL
  have hL' : 0 < 4 * L := by positivity
  have hq : 1 / (4 * L) ≤ 1 / 4 := by
    apply (div_le_iff₀ hL').2
    linarith
  exact h.trans hq

/-- The numerical form of the 3-4-1 contradiction.  If the middle zeta
factor were as small as the displayed bound, the Euler product would be
strictly less than one. -/
theorem three_four_one_impossible (A L u v w : ℝ)
    (hA : 1 < A) (hL : 1 ≤ L)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hu : u ≤ A / zetaWidth A L)
    (hv : v ≤ zetaE * zetaWidth A L * L ^ 2)
    (hw : w ≤ zetaB * L)
    (hprod : 1 ≤ u ^ 3 * v ^ 4 * w) : False := by
  have hA0 : 0 ≤ A := by linarith
  have hKp := zetaK_pos A hA0
  have hwidth := zetaWidth_pos A L hA0 hL
  have hLp : 0 < L := by linarith
  have hB := zetaB_pos
  have hE := zetaE_pos
  have hupper : u ^ 3 * v ^ 4 * w ≤
      (A / zetaWidth A L) ^ 3 * (zetaE * zetaWidth A L * L ^ 2) ^ 4 *
        (zetaB * L) := by
    gcongr
  have heq : (A / zetaWidth A L) ^ 3 * (zetaE * zetaWidth A L * L ^ 2) ^ 4 *
      (zetaB * L) = (A ^ 3 * zetaB * zetaE ^ 4) / (2 * zetaK A) := by
    dsimp [zetaWidth]
    field_simp
    <;> ring
  have hlt : (A ^ 3 * zetaB * zetaE ^ 4) / (2 * zetaK A) < 1 := by
    apply (div_lt_one (by positivity : 0 < 2 * zetaK A)).2
    dsimp [zetaK]
    have hnon : 0 ≤ A ^ 3 * zetaB * zetaE ^ 4 := by positivity
    nlinarith
  rw [heq] at hupper
  linarith

#print axioms zetaWidth_pos
#print axioms zetaWidth_le_quarter_log
#print axioms three_four_one_impossible
end GPY.ZetaZeroFreeConstants
