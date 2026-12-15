import Submission.GPY.CharacterNonrealZeroFree
import Submission.GPY.PrincipalVerticalBound

/-!
# A uniform zero-free strip away from the real axis

The 3-4-1 inequality also controls quadratic characters once the third
(principal-character) factor is bounded away from its pole.  Combining the
principal Euler-product bound with the existing nonprincipal derivative bound
gives an unconditional logarithmic-power zero-free strip at `|Im s| ≥ 1/2`.
The deliberately weak width is of order `(log M)^(-18)`; it is already wider
than the slow Perron contour.  No exceptional-zero or Siegel assumption is
used.  The small-height region remains a separate problem.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 12000000
namespace GPY.CharacterAwayZeroFree
open GPY.CharacterLHorizontal GPY.CharacterLVerticalBound GPY.CharacterLDerivativeBound
open GPY.CharacterThreeFourOne GPY.ZetaThreeFourOne GPY.ZetaZeroFreeConstants
open GPY.ZetaHorizontal GPY.ZetaZeroFree GPY.ScaleBounds GPY.ArithmeticPerron
open GPY.CharacterContour GPY.PrincipalVerticalBound

/-- Every nonprincipal character has a uniform quantitative lower bound away
from a fixed neighborhood of the real axis. -/
theorem LFunction_lower_away_from_real_axis {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - zetaWidth A (logScale (M + 1) ^ 2) ≤ s.re)
    (hshi : s.re ≤ 3 / 2) (htlo : 1 / 2 ≤ |s.im|)
    (hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ)) :
    zetaWidth A (logScale (M + 1) ^ 2) * (logScale (M + 1) ^ 2) ^ 2 <
      ‖DirichletCharacter.LFunction χ s‖ := by
  let L := logScale (M + 1)
  let V := L ^ 2
  let d := zetaWidth A V
  let t := s.im
  let x := max d (s.re - 1)
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hV : 1 ≤ V := by dsimp [V]; exact one_le_pow₀ hL
  have hVp : 0 < V := by linarith
  have hLV : L ≤ V := by dsimp [V]; nlinarith
  have hLV2 : L ^ 2 ≤ V ^ 2 := by dsimp [V]; nlinarith [sq_nonneg (L ^ 2 - 1)]
  have hd : 0 < d := zetaWidth_pos A V hA0 hV
  have hdV : d ≤ 1 / (4 * V) := zetaWidth_le_quarter_log A V hA0 hV
  have hdq : d ≤ 1 / (4 * L) := hdV.trans
    (one_div_le_one_div_of_le (by positivity : 0 < 4 * L) (by nlinarith))
  have hd4 : d ≤ 1 / 4 := zetaWidth_le_quarter A V hA0 hV
  have hxlow : d ≤ x := le_max_left _ _
  have hxp : 0 < x := lt_of_lt_of_le hd hxlow
  have hxupper : x ≤ 1 / 2 := by dsimp [x]; apply max_le <;> linarith
  have hx1 : x ≤ 1 := by linarith
  have hab : s.re ≤ 1 + x := by have := le_max_right d (s.re - 1); dsimp [x] at *; linarith
  have hdisp : 1 + x - s.re ≤ 2 * d := by
    have hx : x ≤ s.re - 1 + 2 * d := by dsimp [x]; apply max_le <;> linarith
    linarith
  have ha : 1 - 1 / (4 * L) ≤ s.re := by linarith
  have hb : 1 + x ≤ 3 / 2 := by linarith
  have hcut1 : (q : ℝ) ^ 2 * (3 + |t|) ≤ (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left
      (show 3 + |t| ≤ 3 + 2 * |s.im| by dsimp [t]; have := abs_nonneg s.im; linarith)
      (sq_nonneg (q : ℝ))
    linarith
  by_contra hsmall'
  have hsmall : ‖DirichletCharacter.LFunction χ s‖ ≤ d * V ^ 2 := le_of_not_gt hsmall'
  have hhorizontal := norm_LFunction_horizontal_sub_le χ hχ M hM t s.re (1 + x) hcut1 hab ha hb
  rw [verticalLine_re_im] at hhorizontal
  have hchange : ‖DirichletCharacter.LFunction χ (verticalLine (1 + x) t) -
      DirichletCharacter.LFunction χ s‖ ≤ zetaD * V ^ 2 * (2 * d) := by
    calc
      _ ≤ (zetaD * L ^ 2) * (1 + x - s.re) := hhorizontal
      _ ≤ (zetaD * V ^ 2) * (2 * d) := by
        gcongr <;> (have := zetaD_pos; positivity)
  have hmiddle : ‖DirichletCharacter.LFunction χ (verticalLine (1 + x) t)‖ ≤ zetaE * d * V ^ 2 := by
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
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
  have ht0 := abs_nonneg s.im
  have hMlarge : (q : ℝ) ≤ M := by nlinarith
  have hqM : q ≤ M + 1 := by
    have hh : q ≤ M := by exact_mod_cast hMlarge
    omega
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
  have hdouble : ‖DirichletCharacter.LFunction (χ ^ 2) (verticalLine (1 + x) (2 * t))‖ ≤ zetaB * V := by
    by_cases hsq : χ ^ 2 = 1
    · rw [hsq]
      have htl : 1 ≤ |(verticalLine (1 + x) (2 * t)).im| := by
        simp only [verticalLine_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [t]
        linarith
      have hth : |(verticalLine (1 + x) (2 * t)).im| ≤ (M : ℝ) := by
        simp only [verticalLine_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        dsimp [t]
        nlinarith
      have hsig : 1 ≤ (verticalLine (1 + x) (2 * t)).re := by
        simp only [verticalLine_re]
        linarith
      simpa only [DirichletCharacter.LFunctionTrivChar, V, L] using
        norm_principal_LFunction_le_logScale_sq q M hM hqM (verticalLine (1 + x) (2 * t))
          hsig hdoublehi htl hth
    · have h := norm_LFunction_le_logScale (χ ^ 2) hsq M hM (verticalLine (1 + x) (2 * t))
        hdoublelo hdoublehi hcut2
      have hz := zetaB_pos
      dsimp [zetaB] at *
      nlinarith [Real.exp_pos (1 : ℝ)]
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
  exact three_four_one_impossible A V
    ‖DirichletCharacter.LFunctionTrivChar q (1 + (x : ℂ))‖
    ‖DirichletCharacter.LFunction χ (verticalLine (1 + x) t)‖
    ‖DirichletCharacter.LFunction (χ ^ 2) (verticalLine (1 + x) (2 * t))‖
    hA hV (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hreal' hmiddle hdouble h341

/-- The same strip has a uniform polynomial bound for the logarithmic
derivative. -/
theorem LFunction_logderiv_away_from_real_axis {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - zetaWidth A (logScale (M + 1) ^ 2) ≤ s.re)
    (hshi : s.re ≤ 3 / 2) (htlo : 1 / 2 ≤ |s.im|)
    (hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖negLogDeriv χ s‖ ≤ (2 * zetaD * zetaK A) * logScale (M + 1) ^ 18 := by
  let L := logScale (M + 1)
  let V := L ^ 2
  let d := zetaWidth A V
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hV : 1 ≤ V := by dsimp [V]; exact one_le_pow₀ hL
  have hVp : 0 < V := by linarith
  have hLV : L ≤ V := by dsimp [V]; nlinarith
  have hLV2 : L ^ 2 ≤ V ^ 2 := by dsimp [V]; nlinarith [sq_nonneg (L ^ 2 - 1)]
  have hd : 0 < d := zetaWidth_pos A V hA0 hV
  have hdV : d ≤ 1 / (4 * V) := zetaWidth_le_quarter_log A V hA0 hV
  have hdq : d ≤ 1 / (4 * L) := hdV.trans
    (one_div_le_one_div_of_le (by positivity : 0 < 4 * L) (by nlinarith))
  have hlow : d * V ^ 2 < ‖DirichletCharacter.LFunction χ s‖ :=
    LFunction_lower_away_from_real_axis χ hχ A hA hreal M hM s hslo hshi htlo hcut
  have hden : 0 < d * V ^ 2 := by positivity
  have hzpos : 0 < ‖DirichletCharacter.LFunction χ s‖ := hden.trans hlow
  have hz : DirichletCharacter.LFunction χ s ≠ 0 := norm_pos_iff.mp hzpos
  refine ⟨hz, ?_⟩
  have hcut1 : (q : ℝ) ^ 2 * (3 + |s.im|) ≤ (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left
      (show 3 + |s.im| ≤ 3 + 2 * |s.im| by have := abs_nonneg s.im; linarith)
      (sq_nonneg (q : ℝ))
    linarith
  have hderiv : ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤ zetaD * V ^ 2 := by
    have h := norm_deriv_LFunction_le_logScale_sq χ hχ M hM s
      (by change 1 - 1 / (4 * L) ≤ s.re; linarith) hshi hcut1
    exact h.trans (mul_le_mul_of_nonneg_left hLV2 zetaD_pos.le)
  have hquot : ‖deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s‖ ≤ zetaD / d := by
    rw [norm_div]
    calc
      _ ≤ (zetaD * V ^ 2) / ‖DirichletCharacter.LFunction χ s‖ :=
        div_le_div_of_nonneg_right hderiv hzpos.le
      _ ≤ (zetaD * V ^ 2) / (d * V ^ 2) :=
        div_le_div_of_nonneg_left (by have := zetaD_pos; positivity) hden hlow.le
      _ = zetaD / d := by field_simp
  have hd_inv : zetaD / d = 2 * zetaD * zetaK A * L ^ 18 := by
    dsimp [d, zetaWidth, V]
    field_simp
    <;> ring
  rw [negLogDeriv, norm_div, norm_neg]
  rw [norm_div] at hquot
  rw [← hd_inv]
  exact hquot

#print axioms LFunction_lower_away_from_real_axis
#print axioms LFunction_logderiv_away_from_real_axis
end GPY.CharacterAwayZeroFree
