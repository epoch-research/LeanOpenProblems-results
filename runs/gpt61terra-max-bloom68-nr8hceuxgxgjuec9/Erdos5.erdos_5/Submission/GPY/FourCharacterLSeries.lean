import Submission.GPY.FourCharacterCoefficients

/-!
# Analytic identity for the four-character coefficients

In the half-plane of absolute convergence the arithmetic function from
`FourCharacterCoefficients` has Dirichlet series
`ζ(s)L(s,χ)L(s,ψ)L(s,χψ)`.  This is an exact identity, not a continuation,
zero-free region, or a Siegel bound.
-/

open Complex ArithmeticFunction
set_option maxHeartbeats 5000000
namespace GPY.FourCharacterLSeries
open GPY.FourCharacterCoefficients

/-- Absolute convergence of the arithmetic-function series attached to a
character for `Re s > 1`. -/
theorem charArith_summable {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (charArith χ) s := by
  apply (LSeriesSummable_congr s (fun hn => (charArith_apply χ hn).symm)).mp
  exact DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs

/-- The character arithmetic-function series is its Dirichlet L-function. -/
theorem LSeries_charArith {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeries (charArith χ) s = χ.LFunction s := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact (LSeries_congr (fun hn => (charArith_apply χ hn).symm) s).symm

/-- The two-factor convolution has Dirichlet series `ζ L(χ)`. -/
theorem LSeries_zetaMul {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries χ.zetaMul s = riemannZeta s * χ.LFunction s := by
  rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
  · have hzeta : LSeries (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) :
        ArithmeticFunction ℂ) s = riemannZeta s := by
      rw [← LSeries_zeta_eq_riemannZeta hs]
      congr 1
    rw [hzeta]
    exact congrArg (fun z : ℂ => riemannZeta s * z) (LSeries_charArith χ hs)
  · convert LSeriesSummable_zeta_iff.mpr hs using 1
    ext n
    exact ArithmeticFunction.natCoe_apply
  · exact charArith_summable χ hs

/-- Absolute convergence of the four-factor Dirichlet series. -/
theorem fourCoeff_summable {q : ℕ} (χ ψ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fourCoeff χ ψ) s := by
  unfold fourCoeff
  exact ArithmeticFunction.LSeriesSummable_mul (χ.LSeriesSummable_zetaMul hs)
    (ArithmeticFunction.LSeriesSummable_mul (charArith_summable ψ hs)
      (charArith_summable (χ * ψ) hs))

/-- Exact four-factor identity in the half-plane of absolute convergence. -/
theorem LSeries_fourCoeff {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fourCoeff χ ψ) s =
      riemannZeta s * χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s := by
  unfold fourCoeff
  rw [← ArithmeticFunction.coe_mul,
    LSeries_convolution' (χ.LSeriesSummable_zetaMul hs)
      (ArithmeticFunction.LSeriesSummable_mul (charArith_summable ψ hs)
        (charArith_summable (χ * ψ) hs)),
    ← ArithmeticFunction.coe_mul,
    LSeries_convolution' (charArith_summable ψ hs) (charArith_summable (χ * ψ) hs),
    LSeries_zetaMul χ hs, LSeries_charArith ψ hs, LSeries_charArith (χ * ψ) hs]
  ring

#print axioms charArith_summable
#print axioms LSeries_zetaMul
#print axioms fourCoeff_summable
#print axioms LSeries_fourCoeff
end GPY.FourCharacterLSeries
