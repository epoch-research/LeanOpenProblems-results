import Submission.GPY.CharacterLHorizontal
import Submission.GPY.ZetaZeroFree
import Submission.GPY.CharacterContour

/-!
# Zero-free strips for characters whose square is nonprincipal

The 3-4-1 inequality, the uniform logarithmic bound for nonprincipal
L-functions, and the Cauchy derivative estimate give a logarithmic-power
zero-free strip for every character `χ` with `χ² ≠ 1`.  This is unconditional
and uniform in the modulus.  It deliberately does not address real
characters (`χ² = 1`), where the exceptional-zero phenomenon can occur.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.CharacterNonrealZeroFree
open GPY.CharacterLHorizontal GPY.CharacterLVerticalBound GPY.CharacterLDerivativeBound
open GPY.CharacterThreeFourOne GPY.ZetaThreeFourOne GPY.ZetaZeroFreeConstants
open GPY.ZetaHorizontal GPY.ZetaZeroFree GPY.ScaleBounds GPY.ArithmeticPerron
open GPY.CharacterContour

/-- Uniform quantitative lower bound for `L(s,χ)` when `χ²` is not
principal. -/
theorem LFunction_lower_in_log_power_strip {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 ≠ 1)
    (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - zetaWidth A (logScale (M + 1)) ≤ s.re)
    (hshi : s.re ≤ 3 / 2)
    (hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ)) :
    zetaWidth A (logScale (M + 1)) * logScale (M + 1) ^ 2 <
      ‖DirichletCharacter.LFunction χ s‖ := by
  have hχ : χ ≠ 1 := by intro he; apply hsq; simp [he]
  let L := logScale (M + 1)
  let d := zetaWidth A L
  let t := s.im
  let x := max d (s.re - 1)
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hd : 0 < d := zetaWidth_pos A L hA0 hL
  have hdq : d ≤ 1 / (4 * L) := zetaWidth_le_quarter_log A L hA0 hL
  have hd4 : d ≤ 1 / 4 := zetaWidth_le_quarter A L hA0 hL
  have hxlow : d ≤ x := le_max_left _ _
  have hxp : 0 < x := lt_of_lt_of_le hd hxlow
  have hxupper : x ≤ 1 / 2 := by dsimp [x]; apply max_le <;> linarith
  have hx1 : x ≤ 1 := by linarith
  have hab : s.re ≤ 1 + x := by have := le_max_right d (s.re - 1); dsimp [x] at *; linarith
  have hdisp : 1 + x - s.re ≤ 2 * d := by
    have hx : x ≤ s.re - 1 + 2 * d := by
      dsimp [x]
      apply max_le <;> linarith
    linarith
  have ha : 1 - 1 / (4 * L) ≤ s.re := by linarith
  have hb : 1 + x ≤ 3 / 2 := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL20 : 0 ≤ L ^ 2 := sq_nonneg _
  have hD0 := zetaD_pos.le
  have hcut1 : (q : ℝ) ^ 2 * (3 + |t|) ≤ (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left
      (show 3 + |t| ≤ 3 + 2 * |s.im| by dsimp [t]; have := abs_nonneg s.im; linarith)
      (sq_nonneg (q : ℝ))
    linarith
  by_contra hsmall'
  have hsmall : ‖DirichletCharacter.LFunction χ s‖ ≤ d * L ^ 2 := le_of_not_gt hsmall'
  have hhorizontal := norm_LFunction_horizontal_sub_le χ hχ M hM t s.re (1 + x) hcut1 hab ha hb
  rw [verticalLine_re_im] at hhorizontal
  have hchange : ‖DirichletCharacter.LFunction χ (verticalLine (1 + x) t) -
      DirichletCharacter.LFunction χ s‖ ≤ zetaD * L ^ 2 * (2 * d) := by
    calc
      _ ≤ (zetaD * L ^ 2) * (1 + x - s.re) := hhorizontal
      _ ≤ zetaD * L ^ 2 * (2 * d) :=
        mul_le_mul_of_nonneg_left hdisp (by positivity)
  have hmiddle : ‖DirichletCharacter.LFunction χ (verticalLine (1 + x) t)‖ ≤ zetaE * d * L ^ 2 := by
    have htri := norm_add_le
      (DirichletCharacter.LFunction χ (verticalLine (1 + x) t) - DirichletCharacter.LFunction χ s)
      (DirichletCharacter.LFunction χ s)
    simp only [sub_add_cancel] at htri
    dsimp [zetaE]
    nlinarith
  have hreal' : ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖ ≤ A / d := by
    have h := norm_LFunction_real_le_pole (1 : DirichletCharacter ℂ q) A x hxp hx1 hreal
    have h' : ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖ ≤ A / x := by
      simpa only [DirichletCharacter.LFunctionTrivChar] using h
    exact h'.trans (div_le_div_of_nonneg_left hA0 hd hxlow)
  have hcut2 : (q : ℝ) ^ 2 * (2 + |(verticalLine (1 + x) (2 * t)).im|) ≤ (M : ℝ) := by
    simp only [verticalLine_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_left
      (show 2 + 2 * |t| ≤ 3 + 2 * |s.im| by dsimp [t]; linarith) (sq_nonneg (q : ℝ))
    linarith
  have hdoublelo : 1 - 1 / (2 * logScale (M + 1)) ≤ (verticalLine (1 + x) (2 * t)).re := by
    simp only [verticalLine_re]
    have hpos : 0 ≤ 1 / (2 * logScale (M + 1)) := by
      have := logScale_ge_one (M + 1)
      positivity
    linarith
  have hdoublehi : (verticalLine (1 + x) (2 * t)).re ≤ 2 := by
    simp only [verticalLine_re]
    linarith
  have hdouble : ‖DirichletCharacter.LFunction (χ ^ 2) (verticalLine (1 + x) (2 * t))‖ ≤ zetaB * L := by
    have h := norm_LFunction_le_logScale (χ ^ 2) hsq M hM (verticalLine (1 + x) (2 * t))
      hdoublelo hdoublehi hcut2
    dsimp [zetaB]
    have he := Real.exp_pos (1 : ℝ)
    nlinarith
  have h341 := character_three_four_one χ x hxp t
  have hmid_eq : (1 : ℂ) + (x : ℂ) + Complex.I * (t : ℂ) = verticalLine (1 + x) t := by
    simp only [verticalLine, Complex.ofReal_add, Complex.ofReal_one]
    ring
  have hdouble_eq : (1 : ℂ) + (x : ℂ) + 2 * Complex.I * (t : ℂ) =
      verticalLine (1 + x) (2 * t) := by
    simp only [verticalLine, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  rw [hmid_eq, hdouble_eq] at h341
  exact three_four_one_impossible A L
    ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖
    ‖DirichletCharacter.LFunction χ (verticalLine (1 + x) t)‖
    ‖DirichletCharacter.LFunction (χ ^ 2) (verticalLine (1 + x) (2 * t))‖
    hA hL (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hreal' hmiddle hdouble h341

/-- Uniform nonvanishing and logarithmic-derivative control for all
characters whose square is nonprincipal. -/
theorem LFunction_logderiv_bound_in_strip {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 ≠ 1)
    (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - zetaWidth A (logScale (M + 1)) ≤ s.re)
    (hshi : s.re ≤ 3 / 2)
    (hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖negLogDeriv χ s‖ ≤ (2 * zetaD * zetaK A) * logScale (M + 1) ^ 9 := by
  have hχ : χ ≠ 1 := by intro he; apply hsq; simp [he]
  let L := logScale (M + 1)
  let d := zetaWidth A L
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hd : 0 < d := zetaWidth_pos A L hA0 hL
  have hdq : d ≤ 1 / (4 * L) := zetaWidth_le_quarter_log A L hA0 hL
  have hlow : d * L ^ 2 < ‖DirichletCharacter.LFunction χ s‖ :=
    LFunction_lower_in_log_power_strip χ hsq A hA hreal M hM s hslo hshi hcut
  have hden : 0 < d * L ^ 2 := by positivity
  have hzpos : 0 < ‖DirichletCharacter.LFunction χ s‖ := hden.trans hlow
  have hz : DirichletCharacter.LFunction χ s ≠ 0 := norm_pos_iff.mp hzpos
  refine ⟨hz, ?_⟩
  have hcut1 : (q : ℝ) ^ 2 * (3 + |s.im|) ≤ (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left
      (show 3 + |s.im| ≤ 3 + 2 * |s.im| by have := abs_nonneg s.im; linarith)
      (sq_nonneg (q : ℝ))
    linarith
  have hderiv : ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ zetaD * L ^ 2 := by
    apply norm_deriv_LFunction_le_logScale_sq χ hχ M hM
    · change 1 - 1 / (4 * L) ≤ s.re
      linarith
    · exact hshi
    · exact hcut1
  have hquot : ‖deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s‖ ≤ zetaD / d := by
    rw [norm_div]
    calc
      _ ≤ (zetaD * L ^ 2) / ‖DirichletCharacter.LFunction χ s‖ :=
        div_le_div_of_nonneg_right hderiv hzpos.le
      _ ≤ (zetaD * L ^ 2) / (d * L ^ 2) :=
        div_le_div_of_nonneg_left (by have := zetaD_pos; positivity) hden hlow.le
      _ = zetaD / d := by field_simp
  have hd_inv : zetaD / d = 2 * zetaD * zetaK A * L ^ 9 := by
    dsimp [d, zetaWidth]
    field_simp
  rw [negLogDeriv, norm_div, norm_neg]
  rw [norm_div] at hquot
  rw [← hd_inv]
  exact hquot

#print axioms LFunction_lower_in_log_power_strip
#print axioms LFunction_logderiv_bound_in_strip
end GPY.CharacterNonrealZeroFree
