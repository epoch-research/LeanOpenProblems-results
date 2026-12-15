import Submission.GPY.FareyLargeSieve

/-!
# Norm of the Gauss sum of a primitive Dirichlet character

Using Mathlib's discrete Fourier inversion and the primitive-character Gauss
sum formula, we prove `|τ(χ)|² = q` for every primitive complex Dirichlet
character modulo a positive natural `q`, including `q = 1`.  This is a
prerequisite for converting the additive large sieve to its character form.
No prime-distribution estimate is used.
-/

open Finset
open scoped BigOperators

namespace GPY.GaussNorm

/-- The standard Gauss sum at modulus `q`. -/
noncomputable def tau {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ ZMod.stdAddChar

theorem primitive_inv {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
  exact hχ

/-- Fourier inversion gives the usual product formula for the two Gauss sums. -/
theorem tau_mul_tau_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    tau χ * tau χ⁻¹ = (q : ℂ) * χ (-1) := by
  have hχinv : χ⁻¹.IsPrimitive := primitive_inv χ hχ
  have htransform : ZMod.dft (χ : ZMod q → ℂ) =
      fun k => χ⁻¹ (-k) * tau χ := by
    funext k
    exact hχ.fourierTransform_eq_inv_mul_gaussSum k
  have hcalc : ZMod.dft (fun k : ZMod q => χ⁻¹ (-k) * tau χ) (1 : ZMod q) =
      tau χ * tau χ⁻¹ := by
    rw [ZMod.dft_mul_const, ZMod.dft_comp_neg]
    change ZMod.dft (⇑(χ⁻¹ : DirichletCharacter ℂ q)) (-1) * tau χ = _
    rw [hχinv.fourierTransform_eq_inv_mul_gaussSum]
    simp [tau, mul_comm]
  have hinvert := congrFun (ZMod.dft_dft (χ : ZMod q → ℂ)) (1 : ZMod q)
  rw [htransform] at hinvert
  rw [hcalc] at hinvert
  simpa only [smul_eq_mul] using hinvert

/-- Complex conjugation of a Gauss sum relates it to the inverse character. -/
theorem star_tau {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    star (tau χ) = χ (-1) * tau χ⁻¹ := by
  unfold tau
  rw [star_gaussSum_eq, AddChar.inv_mulShift,
    gaussSum_mulShift_of_isPrimitive _ (primitive_inv χ hχ)]
  simp only [inv_inv]

/-- The value of any Dirichlet character at `-1` squares to one. -/
theorem char_neg_one_sq {q : ℕ} (χ : DirichletCharacter ℂ q) :
    χ (-1) * χ (-1) = 1 := by
  rw [← map_mul]
  simp

/-- The Gauss sum of a primitive character has squared norm exactly its
modulus. -/
theorem norm_tau_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : ‖tau χ‖ ^ 2 = (q : ℝ) := by
  have hprod : tau χ * star (tau χ) = (q : ℂ) := by
    rw [star_tau χ hχ]
    calc
      _ = χ (-1) * (tau χ * tau χ⁻¹) := by ring
      _ = (χ (-1) * χ (-1)) * (q : ℂ) := by rw [tau_mul_tau_inv χ hχ]; ring
      _ = (q : ℂ) := by rw [char_neg_one_sq, one_mul]
  have hn : ((Complex.normSq (tau χ) : ℝ) : ℂ) = (q : ℂ) := by
    simpa only [starRingEnd_apply] using (Complex.mul_conj (tau χ)).symm.trans hprod
  have hnR := congrArg Complex.re hn
  simpa only [Complex.ofReal_re, Complex.natCast_re, Complex.normSq_eq_norm_sq] using hnR

theorem tau_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : tau χ ≠ 0 := by
  intro h
  have hn := norm_tau_sq χ hχ
  simp only [h, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hn
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  linarith

#print axioms tau_mul_tau_inv
#print axioms star_tau
#print axioms norm_tau_sq
#print axioms tau_ne_zero

end GPY.GaussNorm
