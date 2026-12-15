import Submission.GPY.ZetaZeroFreeConstants
import Submission.GPY.ZetaThreeFourOne

/-!
# A logarithmic-power zero-free strip for zeta

An elementary 3-4-1 argument, together with the verified Euler-summation
zeta and Cauchy derivative bounds, yields a quantitative lower bound for
`|ζ(s)|` in a thin strip of width a fixed constant times `log(T)^(-9)`.
This is weaker than the classical de la Vallée Poussin zero-free region but
is unconditional and is sufficient for the slow contours considered here.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.ZetaZeroFree
open GPY.ZetaZeroFreeConstants GPY.ZetaThreeFourOne GPY.ZetaHorizontal
open GPY.ZetaVerticalBound GPY.ScaleBounds GPY.ArithmeticPerron

/-- The vertical-line parametrization reconstructs an arbitrary complex
number from its real and imaginary parts. -/
theorem verticalLine_re_im (s : ℂ) : verticalLine s.re s.im = s := by
  apply Complex.ext <;> simp [verticalLine]

/-- Quantitative zeta lower bound in a logarithmic-power strip.  The real
pole constant `A` is supplied by `exists_zeta_real_norm_bound`; it is not a
zero-free hypothesis. -/
theorem zeta_lower_in_log_power_strip (A : ℝ) (hA : 1 < A)
    (hreal : ∀ x : ℝ, 0 < x → x ≤ 1 → ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / x)
    (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - zetaWidth A (logScale (M + 1)) ≤ s.re)
    (hshi : s.re ≤ 3 / 2) (htlo : 2 ≤ |s.im|)
    (hthi : 2 * |s.im| ≤ (M : ℝ) - 1) :
    zetaWidth A (logScale (M + 1)) * logScale (M + 1) ^ 2 < ‖riemannZeta s‖ := by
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
  have hsb : s.re ≤ 1 + x := by have := le_max_right d (s.re - 1); dsimp [x] at *; linarith
  have hdisp : 1 + x - s.re ≤ 2 * d := by
    have hx : x ≤ s.re - 1 + 2 * d := by
      dsimp [x]
      apply max_le <;> linarith
    linarith
  have hab : s.re ≤ 1 + x := hsb
  have ha : 1 - 1 / (4 * L) ≤ s.re := by linarith
  have hb : 1 + x ≤ 3 / 2 := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL20 : 0 ≤ L ^ 2 := sq_nonneg _
  have hD0 := zetaD_pos.le
  by_contra hsmall'
  have hsmall : ‖riemannZeta s‖ ≤ d * L ^ 2 := le_of_not_gt hsmall'
  have hhorizontal := norm_zeta_horizontal_sub_le M hM t s.re (1 + x) htlo hthi hab ha hb
  rw [verticalLine_re_im] at hhorizontal
  have hchange : ‖riemannZeta (verticalLine (1 + x) t) - riemannZeta s‖ ≤
      zetaD * L ^ 2 * (2 * d) := by
    calc
      _ ≤ (32 * Real.exp 1 * L ^ 2) * (1 + x - s.re) := hhorizontal
      _ ≤ zetaD * L ^ 2 * (2 * d) := by
        dsimp [zetaD]
        exact mul_le_mul_of_nonneg_left hdisp (by positivity)
  have hmiddle : ‖riemannZeta (verticalLine (1 + x) t)‖ ≤ zetaE * d * L ^ 2 := by
    have htri := norm_add_le
      (riemannZeta (verticalLine (1 + x) t) - riemannZeta s) (riemannZeta s)
    simp only [sub_add_cancel] at htri
    dsimp [zetaE]
    nlinarith
  have hreal' : ‖riemannZeta (1 + (x : ℂ))‖ ≤ A / d :=
    (hreal x hxp hx1).trans (div_le_div_of_nonneg_left hA0 hd hxlow)
  have hdouble : ‖riemannZeta (verticalLine (1 + x) (2 * t))‖ ≤ zetaB * L := by
    have ht2 : 1 ≤ |2 * t| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have htM : |2 * t| ≤ (M : ℝ) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    apply norm_zeta_le_logScale M hM
    · simp only [verticalLine_re]
      have hpos : 0 ≤ 1 / (2 * L) := by positivity
      linarith
    · simpa only [verticalLine_re] using (show 1 + x ≤ 2 by linarith)
    · simpa only [verticalLine_im] using ht2
    · simpa only [verticalLine_im] using htM
  have h341 := zeta_three_four_one x hxp t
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
    ‖riemannZeta (1 + (x : ℂ))‖ ‖riemannZeta (verticalLine (1 + x) t)‖
    ‖riemannZeta (verticalLine (1 + x) (2 * t))‖ hA hL
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hreal' hmiddle hdouble h341

/-- There exists an unconditional quantitative zero-free strip around the
1-line at nonzero growing heights. -/
theorem exists_zeta_log_power_strip :
    ∃ A : ℝ, 1 < A ∧ ∀ (M : ℕ), 1 ≤ M → ∀ s : ℂ,
      1 - zetaWidth A (logScale (M + 1)) ≤ s.re → s.re ≤ 3 / 2 →
      2 ≤ |s.im| → 2 * |s.im| ≤ (M : ℝ) - 1 →
      zetaWidth A (logScale (M + 1)) * logScale (M + 1) ^ 2 < ‖riemannZeta s‖ := by
  obtain ⟨A, hA, hreal⟩ := exists_zeta_real_norm_bound
  exact ⟨A, hA, zeta_lower_in_log_power_strip A hA hreal⟩

#print axioms verticalLine_re_im
#print axioms zeta_lower_in_log_power_strip
#print axioms exists_zeta_log_power_strip
end GPY.ZetaZeroFree
