import Submission.GPY.SiegelCharacterProduct
import Submission.GPY.SiegelHorizontalDecay

/-!
# Holomorphic numerator for the smoothed two-pole contour

The pole-removed zeta function and the eight nonsingular kernel factors form
an entire numerator on a half-plane.  Evaluating the two residues gives the
character product at `1` and the regular value at `β` exactly.
-/

open Complex Real Filter Finset Set MeasureTheory
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelSmoothedNumerator
open GPY.ArithmeticPerron GPY.SiegelTwoPoleContour GPY.SiegelSmoothing
open GPY.SiegelCharacterProduct GPY.ZetaLogDerivative GPY.PrincipalContour

/-- The eight kernel factors away from its pole at zero. -/
noncomputable def shiftProduct (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range 8, (z + (((j + 1 : ℕ)) : ℂ))

/-- The full smoothing denominator splits off the factor `z`. -/
theorem poleProduct_eq_zero_mul_shift (z : ℂ) :
    poleProduct z = z * shiftProduct z := by
  unfold poleProduct shiftProduct
  rw [Finset.prod_range_succ']
  simp [mul_comm]

/-- The nonsingular factors have no zeros in the contour half-plane. -/
theorem shiftProduct_ne_zero (z : ℂ) (hz : z ∈ contourDomain) : shiftProduct z ≠ 0 := by
  unfold shiftProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply Complex.ne_zero_of_re_pos
  have hz' : -(1 / 2 : ℝ) < z.re := hz
  have hj' : (1 : ℝ) ≤ (((j + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.succ_pos j
  simp only [Complex.add_re, Complex.natCast_re]
  linarith

/-- At zero the nonsingular denominator is `8!`. -/
theorem shiftProduct_zero : shiftProduct 0 = (40320 : ℂ) := by
  norm_num [shiftProduct, Finset.prod_range_succ]

/-- At a nonnegative real point every factor has norm at least one. -/
theorem one_le_norm_shiftProduct_of_nonneg (a : ℝ) (ha : 0 ≤ a) :
    1 ≤ ‖shiftProduct (a : ℂ)‖ := by
  unfold shiftProduct
  rw [norm_prod]
  have h := Finset.prod_le_prod (s := Finset.range 8)
    (f := fun _ : ℕ => (1 : ℝ))
    (g := fun j : ℕ => ‖(a : ℂ) + (((j + 1 : ℕ)) : ℂ)‖)
    (fun j hj => by norm_num) (by
      intro j hj
      have hj' : (1 : ℝ) ≤ (((j + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have hre := Complex.abs_re_le_norm ((a : ℂ) + (((j + 1 : ℕ)) : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re] at hre
      exact (show (1 : ℝ) ≤ |a + (((j + 1 : ℕ)) : ℝ)| by
        exact (by linarith : (1 : ℝ) ≤ a + (((j + 1 : ℕ)) : ℝ)).trans (le_abs_self _)).trans hre)
  simpa using h

/-- The entire conductor-one pole-removed zeta function has value one at its
removed pole. -/
theorem zetaRegularized_one : zetaRegularized 1 = 1 := by
  simp [zetaRegularized, DirichletCharacter.LFunctionTrivChar₁]

/-- The numerator after removing poles at `z = 0` and `z = 1 - β`. -/
noncomputable def smoothedNumerator {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (β x : ℝ) (z : ℂ) : ℂ :=
  (zetaRegularized ((β : ℂ) + z) * characterProduct χ ((β : ℂ) + z) *
    (x : ℂ) ^ z) / shiftProduct z

/-- The numerator is holomorphic on the contour half-plane. -/
theorem differentiableOn_smoothedNumerator {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1)
    (β x : ℝ) (hx : 0 < x) :
    DifferentiableOn ℂ (smoothedNumerator χ β x) contourDomain := by
  have htrans : Differentiable ℂ (fun z : ℂ => (β : ℂ) + z) :=
    (differentiable_const _).add differentiable_id
  have hz : Differentiable ℂ (fun z : ℂ => zetaRegularized ((β : ℂ) + z)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).comp htrans
  have hp : Differentiable ℂ (fun z : ℂ => characterProduct χ ((β : ℂ) + z)) :=
    (differentiable_characterProduct χ hχ).comp htrans
  have hxpow : Differentiable ℂ (fun z : ℂ => (x : ℂ) ^ z) :=
    differentiable_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hden : Differentiable ℂ shiftProduct := by
    unfold shiftProduct
    exact Differentiable.fun_finsetProd (fun j hj => differentiable_id.add (differentiable_const _))
  unfold smoothedNumerator
  exact ((hz.mul hp).mul hxpow).differentiableOn.div hden.differentiableOn
    (fun z hz => shiftProduct_ne_zero z hz)

/-- On a point avoiding both poles, the abstract two-pole integrand is the
ordinary zeta-character product times the smooth Perron kernel. -/
theorem twoPole_eq_smoothed_product {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (β x : ℝ) (z : ℂ)
    (hzdom : z ∈ contourDomain) (hz : z ≠ 0) (hzα : z ≠ ((1 - β : ℝ) : ℂ)) :
    twoPoleIntegrand (smoothedNumerator χ β x) (1 - β) z =
      (riemannZeta ((β : ℂ) + z) * characterProduct χ ((β : ℂ) + z)) *
        ((x : ℂ) ^ z * smoothKernel z) := by
  have hs : (β : ℂ) + z ≠ 1 := by
    intro h
    apply hzα
    push_cast
    linear_combination h
  have hzα' : z - ((1 - β : ℝ) : ℂ) ≠ 0 := sub_ne_zero.mpr hzα
  have hden := shiftProduct_ne_zero z hzdom
  have hs0 : (β : ℂ) + z - 1 ≠ 0 := sub_ne_zero.mpr hs
  have halpha : z - ((1 - β : ℝ) : ℂ) = (β : ℂ) + z - 1 := by push_cast; ring
  rw [twoPoleIntegrand, smoothedNumerator, zetaRegularized_eq_mul _ hs,
    smoothKernel, poleProduct_eq_zero_mul_shift, halpha]
  field_simp
  <;> ring

/-- The residue at the positive pole is the `s=1` character product. -/
theorem residueAtAlpha_smoothedNumerator {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (β x : ℝ) :
    residueAtAlpha (smoothedNumerator χ β x) (1 - β) =
      (characterProduct χ 1 * (x : ℂ) ^ ((1 - β : ℝ) : ℂ)) /
        (((1 - β : ℝ) : ℂ) * shiftProduct (((1 - β : ℝ) : ℂ))) := by
  unfold residueAtAlpha smoothedNumerator
  have he : (β : ℂ) + ((1 - β : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [he, zetaRegularized_one]
  ring

/-- The residue at zero is the regular value of the product at `β`, divided
by the eighth factorial. -/
theorem residueAtZero_smoothedNumerator {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (β x : ℝ)
    (hβ : β ≠ 1) (hx : 0 < x) :
    residueAtZero (smoothedNumerator χ β x) (1 - β) =
      (riemannZeta (β : ℂ) * characterProduct χ (β : ℂ)) / 40320 := by
  have hβ' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ
  have hα : ((1 - β : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (Ne.symm hβ) : 1 - β ≠ 0)
  unfold residueAtZero smoothedNumerator
  simp only [add_zero, Complex.cpow_zero, mul_one, shiftProduct_zero]
  rw [zetaRegularized_eq_mul _ hβ']
  push_cast at *
  field_simp
  <;> ring

#print axioms poleProduct_eq_zero_mul_shift
#print axioms shiftProduct_ne_zero
#print axioms shiftProduct_zero
#print axioms one_le_norm_shiftProduct_of_nonneg
#print axioms zetaRegularized_one
#print axioms differentiableOn_smoothedNumerator
#print axioms twoPole_eq_smoothed_product
#print axioms residueAtAlpha_smoothedNumerator
#print axioms residueAtZero_smoothedNumerator
end GPY.SiegelSmoothedNumerator
