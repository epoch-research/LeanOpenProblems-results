import Submission.GPY.CharacterNearOne
import Submission.GPY.CharacterAwayZeroFree
import Submission.GPY.PrincipalNearPole

/-!
# A zero-free strip from a lower bound at `s = 1`

For any nonprincipal Dirichlet character, a positive lower bound for
`‖L(1,χ)‖` gives an explicit zero-free rectangle about the 1-line and a
polynomial bound for the logarithmic derivative.  Near 1 this follows from
Cauchy's derivative estimate; at larger imaginary height it follows from the
3-4-1 product inequality.  The inverse width is bounded by a constant times
`(log M)^12 / ‖L(1,χ)‖`.  No Siegel lower bound is assumed or asserted.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 15000000
namespace GPY.CharacterValueZeroFree
open GPY.CharacterNearOne GPY.RealCharacterStripConstants GPY.PrincipalNearPole
open GPY.CharacterLHorizontal GPY.CharacterLVerticalBound GPY.CharacterLDerivativeBound
open GPY.CharacterThreeFourOne GPY.ZetaThreeFourOne GPY.ZetaZeroFreeConstants
open GPY.ZetaHorizontal GPY.ZetaZeroFree GPY.ScaleBounds GPY.ArithmeticPerron GPY.CharacterContour

/-- A lower bound at `1` propagates uniformly to a narrow rectangle, for any
nonprincipal character, including real characters. -/
theorem LFunction_lower_from_value {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (lval : ℝ) (hlval : 0 < lval) (hlval1 : lval ≤ 1)
    (hvalue : lval ≤ ‖DirichletCharacter.LFunction χ 1‖) (s : ℂ)
    (hslo : 1 - valueStripWidth A (logScale (M + 1)) lval ≤ s.re)
    (hshi : s.re ≤ 1 + valueStripWidth A (logScale (M + 1)) lval)
    (hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ)) :
    valueStripWidth A (logScale (M + 1)) lval * logScale (M + 1) ^ 2 <
      ‖DirichletCharacter.LFunction χ s‖ := by
  let L := logScale (M + 1)
  let τ := smallHeight L lval
  let d := valueStripWidth A L lval
  let t := s.im
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have ht : 0 < τ := smallHeight_pos L lval hL hlval
  have hd : 0 < d := valueStripWidth_pos A L lval hA0 hL hlval
  have hdt : d ≤ τ := valueStripWidth_le_smallHeight A L lval hA0 hL hlval
  have hdq : d ≤ 1 / (4 * L) := valueStripWidth_le_quarter_log A L lval hA0 hL hlval hlval1
  have hd4 : d ≤ 1 / 4 := by
    have h : 1 / (4 * L) ≤ 1 / 4 := by
      apply (div_le_iff₀ (show 0 < 4 * L by positivity)).2
      linarith
    exact hdq.trans h
  have hdValue : d * L ^ 2 ≤ lval / 8 := valueStripWidth_sq_mul_le A L lval hA0 hL hlval
  have hcut1 : (q : ℝ) ^ 2 * (3 + |t|) ≤ (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left
      (show 3 + |t| ≤ 3 + 2 * |s.im| by dsimp [t]; have := abs_nonneg s.im; linarith)
      (sq_nonneg (q : ℝ))
    linarith
  by_cases hlow : |s.im| ≤ τ
  · have hre : |s.re - 1| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hb := LFunction_lower_near_one χ hχ M hM lval hlval hlval1 hvalue s hre hlow hcut1
    linarith
  · have htlo : τ ≤ |t| := by dsimp [t]; exact le_of_not_ge hlow
    have hsiglo : 1 - 1 / (4 * L) ≤ s.re := by linarith
    have hsigup : 1 + d ≤ 3 / 2 := by linarith
    have hdisp : 1 + d - s.re ≤ 2 * d := by linarith
    have hab : s.re ≤ 1 + d := hshi
    by_contra hsmall'
    have hsmall : ‖DirichletCharacter.LFunction χ s‖ ≤ d * L ^ 2 := le_of_not_gt hsmall'
    have hhorizontal := norm_LFunction_horizontal_sub_le χ hχ M hM t s.re (1 + d)
      hcut1 hab hsiglo hsigup
    rw [verticalLine_re_im] at hhorizontal
    have hchange : ‖DirichletCharacter.LFunction χ (verticalLine (1 + d) t) -
        DirichletCharacter.LFunction χ s‖ ≤ zetaD * L ^ 2 * (2 * d) := by
      calc
        _ ≤ (zetaD * L ^ 2) * (1 + d - s.re) := hhorizontal
        _ ≤ zetaD * L ^ 2 * (2 * d) := mul_le_mul_of_nonneg_left hdisp (by have := zetaD_pos; positivity)
    have hmiddle : ‖DirichletCharacter.LFunction χ (verticalLine (1 + d) t)‖ ≤ zetaE * d * L ^ 2 := by
      have htri := norm_add_le
        (DirichletCharacter.LFunction χ (verticalLine (1 + d) t) - DirichletCharacter.LFunction χ s)
        (DirichletCharacter.LFunction χ s)
      simp only [sub_add_cancel] at htri
      dsimp [zetaE]
      nlinarith
    have hreal' : ‖DirichletCharacter.LFunctionTrivChar q (1 + (d : ℂ))‖ ≤ A / d := by
      have h := norm_LFunction_real_le_pole (1 : DirichletCharacter ℂ q) A d hd (by linarith) hreal
      simpa only [DirichletCharacter.LFunctionTrivChar] using h
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
    have ht0 := abs_nonneg s.im
    have hMlarge : (q : ℝ) ≤ M := by nlinarith
    have hqM : q ≤ M + 1 := by
      have hh : q ≤ M := by exact_mod_cast hMlarge
      omega
    have hcut2 : (q : ℝ) ^ 2 * (2 + |(verticalLine (1 + d) (2 * t)).im|) ≤ (M : ℝ) := by
      simp only [verticalLine_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h := mul_le_mul_of_nonneg_left
        (show 2 + 2 * |t| ≤ 3 + 2 * |s.im| by dsimp [t]; linarith) (sq_nonneg (q : ℝ))
      linarith
    have hdoublelo : 1 - 1 / (2 * logScale (M + 1)) ≤ (verticalLine (1 + d) (2 * t)).re := by
      simp only [verticalLine_re]
      have hpos : 0 ≤ 1 / (2 * logScale (M + 1)) := by have := logScale_ge_one (M + 1); positivity
      linarith
    have hdoublehi : (verticalLine (1 + d) (2 * t)).re ≤ 2 := by
      simp only [verticalLine_re]
      linarith
    have hdouble : ‖DirichletCharacter.LFunction (χ ^ 2) (verticalLine (1 + d) (2 * t))‖ ≤
        zetaB * L ^ 2 * (1 + τ⁻¹) := by
      by_cases hsq : χ ^ 2 = 1
      · rw [hsq]
        have htl : τ ≤ |(verticalLine (1 + d) (2 * t)).im| := by
          simp only [verticalLine_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_nonneg t]
        have hth : |(verticalLine (1 + d) (2 * t)).im| ≤ (M : ℝ) := by
          simp only [verticalLine_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp [t]
          nlinarith
        have hsig : 1 ≤ (verticalLine (1 + d) (2 * t)).re := by
          simp only [verticalLine_re]
          linarith
        simpa only [DirichletCharacter.LFunctionTrivChar, L, τ] using
          norm_principal_LFunction_le_logScale_sq_mul_inv q M hM hqM (verticalLine (1 + d) (2 * t))
            hsig hdoublehi τ ht htl hth
      · have h := norm_LFunction_le_logScale (χ ^ 2) hsq M hM (verticalLine (1 + d) (2 * t))
          hdoublelo hdoublehi hcut2
        have hinv : 0 ≤ τ⁻¹ := inv_nonneg.mpr ht.le
        have hL2 : L ≤ L ^ 2 := by nlinarith
        have hlarge : L ≤ L ^ 2 * (1 + τ⁻¹) := by
          nlinarith [mul_nonneg (sq_nonneg L) hinv]
        have hz := zetaB_pos
        dsimp [zetaB] at *
        nlinarith [Real.exp_pos (1 : ℝ)]
    have h341 := character_three_four_one χ d hd t
    have hmid_eq : (1 : ℂ) + (d : ℂ) + Complex.I * (t : ℂ) = verticalLine (1 + d) t := by
      simp only [verticalLine, Complex.ofReal_add, Complex.ofReal_one]
      ring
    have hdouble_eq : (1 : ℂ) + (d : ℂ) + 2 * Complex.I * (t : ℂ) =
        verticalLine (1 + d) (2 * t) := by
      simp only [verticalLine, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    rw [hmid_eq, hdouble_eq] at h341
    exact value_three_four_one_impossible A L lval
      ‖DirichletCharacter.LFunctionTrivChar q (1 + (d : ℂ))‖
      ‖DirichletCharacter.LFunction χ (verticalLine (1 + d) t)‖
      ‖DirichletCharacter.LFunction (χ ^ 2) (verticalLine (1 + d) (2 * t))‖
      hA hL hlval (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hreal' hmiddle hdouble h341

/-- Nonvanishing and logarithmic-derivative control in the value-dependent
rectangle. -/
theorem LFunction_logderiv_from_value {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (lval : ℝ) (hlval : 0 < lval) (hlval1 : lval ≤ 1)
    (hvalue : lval ≤ ‖DirichletCharacter.LFunction χ 1‖) (s : ℂ)
    (hslo : 1 - valueStripWidth A (logScale (M + 1)) lval ≤ s.re)
    (hshi : s.re ≤ 1 + valueStripWidth A (logScale (M + 1)) lval)
    (hcut : (q : ℝ) ^ 2 * (3 + 2 * |s.im|) ≤ (M : ℝ)) :
    DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖negLogDeriv χ s‖ ≤
        zetaD * valueStripConstant A * logScale (M + 1) ^ 12 / lval := by
  let L := logScale (M + 1)
  let d := valueStripWidth A L lval
  have hA0 : 0 ≤ A := by linarith
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hd : 0 < d := valueStripWidth_pos A L lval hA0 hL hlval
  have hdq : d ≤ 1 / (4 * L) := valueStripWidth_le_quarter_log A L lval hA0 hL hlval hlval1
  have hd4 : d ≤ 1 / 4 := by
    have h : 1 / (4 * L) ≤ 1 / 4 := by
      apply (div_le_iff₀ (show 0 < 4 * L by positivity)).2
      linarith
    exact hdq.trans h
  have hlow : d * L ^ 2 < ‖DirichletCharacter.LFunction χ s‖ :=
    LFunction_lower_from_value χ hχ A hA hreal M hM lval hlval hlval1 hvalue s hslo hshi hcut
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
    · linarith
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
  have hinv := valueStripWidth_inv_le A L lval hA0 hL hlval hlval1
  have hbound : zetaD / d ≤ zetaD * valueStripConstant A * L ^ 12 / lval := by
    calc
      _ = zetaD * d⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ zetaD * (valueStripConstant A * L ^ 12 / lval) :=
        mul_le_mul_of_nonneg_left hinv zetaD_pos.le
      _ = _ := by ring
  rw [negLogDeriv, norm_div, norm_neg]
  rw [norm_div] at hquot
  exact hquot.trans hbound

#print axioms LFunction_lower_from_value
#print axioms LFunction_logderiv_from_value
end GPY.CharacterValueZeroFree
