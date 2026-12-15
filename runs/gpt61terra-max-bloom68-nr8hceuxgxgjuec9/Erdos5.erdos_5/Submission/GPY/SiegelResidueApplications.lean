import Submission.GPY.SiegelPositiveResidue
import Submission.GPY.RealCharacterValues
import Submission.GPY.ZetaRealSign

/-!
# One- and two-character residue inequalities

The positive-residue theorem is applied to the nonnegative coefficients of
`ζ L(χ)` and `ζ L(χ) L(ψ) L(χψ)`.  These are unconditional quantitative
inequalities; the first assumes no real zero on an interval, and the second
assumes an actual real zero of the first character.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped ComplexOrder Topology BigOperators
set_option maxHeartbeats 15000000
namespace GPY.SiegelResidueApplications
open GPY.SiegelPositiveResidue GPY.SiegelCharacterProduct GPY.RealCharacterValues
open GPY.ZetaRealSign GPY.FourCharacterCoefficients GPY.FourCharacterLSeries

/-- The singleton product is one character L-function. -/
theorem characterProduct_single {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    characterProduct (fun _ : Fin 1 => χ) s = χ.LFunction s := by
  simp [characterProduct, Fin.prod_univ_one]

/-- If a nonprincipal quadratic character has no real zero in `[β,1]`, the
positive residue argument gives an explicit lower bound for its value at one. -/
theorem one_character_lower_of_no_real_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχsq : χ ^ 2 = 1) (hχne : χ ≠ 1)
    (β : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1)
    (hzero : ∀ t ∈ Set.Icc β 1, χ.LFunction (t : ℂ) ≠ 0) :
    (weightFloor / 2) * (1 - β) /
      (scaleConstant * (q : ℝ)) ^ (64 * (1 - β)) ≤ ‖χ.LFunction 1‖ := by
  let cs : Fin 1 → DirichletCharacter ℂ q := fun _ => χ
  have hcs : ∀ i, cs i ≠ 1 := fun _ => hχne
  have hseries : LSeriesSummable (χ.zetaMul : ℕ → ℂ) (2 : ℂ) :=
    χ.LSeriesSummable_zetaMul (by norm_num)
  have hid : ∀ s : ℂ, 1 < s.re →
      LSeries (χ.zetaMul : ℕ → ℂ) s = riemannZeta s * characterProduct cs s := by
    intro s hs
    rw [characterProduct_single]
    exact LSeries_zetaMul χ hs
  have hnonneg : ∀ n, 0 ≤ χ.zetaMul n := DirichletCharacter.zetaMul_nonneg hχsq
  have hone : χ.zetaMul 1 = 1 := χ.isMultiplicative_zetaMul.map_one
  have hχpos := LFunction_re_pos_of_no_real_zero χ hχsq hχne β (by linarith) (by linarith) hzero
  have hχim := LFunction_im_zero χ hχsq hχne β (by linarith)
  have hz := zeta_re_neg_of_half_lt_of_lt_one β (by linarith) hβhi
  have hregular : (riemannZeta (β : ℂ) * characterProduct cs (β : ℂ)).re ≤ 0 := by
    rw [show characterProduct cs (β : ℂ) = χ.LFunction (β : ℂ) from characterProduct_single χ _]
    rw [Complex.mul_re, hχim, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hz.le hχpos.le
  have h := positive_product_value_lower cs hcs (by norm_num) (χ.zetaMul : ℕ → ℂ)
    hseries hid hnonneg hone β hβlo hβhi hregular
  simpa only [cs, characterProduct_single] using h

/-- The three-factor character product appearing in the two-character
comparison. -/
noncomputable def comparisonCharacters {q : ℕ} (χ ψ : DirichletCharacter ℂ q) :
    Fin 3 → DirichletCharacter ℂ q := ![χ, ψ, χ * ψ]

theorem characterProduct_comparison {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (s : ℂ) :
    characterProduct (comparisonCharacters χ ψ) s =
      χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s := by
  simp [characterProduct, comparisonCharacters, Fin.prod_univ_three]

/-- A real zero of one quadratic character forces a lower bound for the
product of the three values at one, for every other quadratic character whose
product with it is nonprincipal. -/
theorem three_character_lower_of_real_zero {q : ℕ} [NeZero q]
    (χ ψ : DirichletCharacter ℂ q) (hχsq : χ ^ 2 = 1) (hψsq : ψ ^ 2 = 1)
    (hχne : χ ≠ 1) (hψne : ψ ≠ 1) (hprodne : χ * ψ ≠ 1)
    (β : ℝ) (hβlo : 7 / 8 < β) (hβhi : β < 1) (hzero : χ.LFunction (β : ℂ) = 0) :
    (weightFloor / 2) * (1 - β) /
      (scaleConstant * (q : ℝ)) ^ (64 * (1 - β)) ≤
        ‖χ.LFunction 1‖ * ‖ψ.LFunction 1‖ * ‖(χ * ψ).LFunction 1‖ := by
  let cs := comparisonCharacters χ ψ
  have hcs : ∀ i, cs i ≠ 1 := by
    intro i
    fin_cases i <;> simp [cs, comparisonCharacters, hχne, hψne, hprodne]
  have hseries : LSeriesSummable (fourCoeff χ ψ : ℕ → ℂ) (2 : ℂ) :=
    fourCoeff_summable χ ψ (by norm_num)
  have hid : ∀ s : ℂ, 1 < s.re →
      LSeries (fourCoeff χ ψ : ℕ → ℂ) s = riemannZeta s * characterProduct cs s := by
    intro s hs
    rw [show characterProduct cs s = χ.LFunction s * ψ.LFunction s * (χ * ψ).LFunction s from
      characterProduct_comparison χ ψ s]
    rw [LSeries_fourCoeff χ ψ hs]
    ring
  have hnonneg : ∀ n, 0 ≤ fourCoeff χ ψ n := fourCoeff_nonneg χ ψ hχsq hψsq
  have hone : fourCoeff χ ψ 1 = 1 := (isMultiplicative_fourCoeff χ ψ).map_one
  have hregular : (riemannZeta (β : ℂ) * characterProduct cs (β : ℂ)).re ≤ 0 := by
    rw [show characterProduct cs (β : ℂ) =
      χ.LFunction (β : ℂ) * ψ.LFunction (β : ℂ) * (χ * ψ).LFunction (β : ℂ) from
        characterProduct_comparison χ ψ _]
    rw [hzero]
    simp
  have h := positive_product_value_lower cs hcs (by norm_num) (fourCoeff χ ψ : ℕ → ℂ)
    hseries hid hnonneg hone β hβlo hβhi hregular
  simpa only [cs, characterProduct_comparison, norm_mul] using h

#print axioms characterProduct_single
#print axioms one_character_lower_of_no_real_zero
#print axioms characterProduct_comparison
#print axioms three_character_lower_of_real_zero
end GPY.SiegelResidueApplications
