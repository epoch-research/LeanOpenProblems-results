import Submission.GPY.SiegelCoarseBounds

/-!
# Products of at most three nonprincipal character L-functions

This uniformly covers both `ζ L(χ)` and the four-factor product used in the
real-zero comparison.  The conductor and height bound is intentionally
coarse; it is sufficient for an eighth-order smoothing kernel.
-/

open Complex Real Filter Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelCharacterProduct
open GPY.SiegelCoarseBounds

/-- A finite product of character L-functions. -/
noncomputable def characterProduct {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∏ i : Fin m, (χ i).LFunction s

/-- The character product is entire if all factors are nonprincipal. -/
theorem differentiable_characterProduct {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1) :
    Differentiable ℂ (characterProduct χ) := by
  unfold characterProduct
  exact Differentiable.fun_finsetProd (fun i hi => DirichletCharacter.differentiable_LFunction (hχ i))

/-- A convenient uniform bound for the product of zeta with at most three
nonprincipal character L-functions. -/
theorem norm_zeta_characterProduct_le {q m : ℕ} [NeZero q]
    (χ : Fin m → DirichletCharacter ℂ q) (hχ : ∀ i, χ i ≠ 1)
    (hm : m ≤ 3) (s : ℂ) (hslo : 3 / 4 ≤ s.re) (hshi : s.re ≤ 2)
    (hpole : (1 / 4 : ℝ) ≤ ‖s - 1‖) :
    ‖riemannZeta s * characterProduct χ s‖ ≤
      3456 * (q : ℝ) ^ 6 * (1 + |s.im|) ^ 4 := by
  let u : ℝ := 1 + |s.im|
  let Q : ℝ := 6 * (q : ℝ) ^ 2 * u
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hu : 1 ≤ u := by dsimp [u]; have := abs_nonneg s.im; linarith
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) ^ 2 - 1 by linarith) (show 0 ≤ u - 1 by linarith)]
  have hprod : ‖characterProduct χ s‖ ≤ Q ^ m := by
    unfold characterProduct
    rw [norm_prod]
    have h := Finset.prod_le_prod (s := Finset.univ) (f := fun i : Fin m => ‖(χ i).LFunction s‖)
      (g := fun _ : Fin m => Q) (fun i hi => norm_nonneg _)
      (fun i hi => norm_LFunction_le_conductor_sq q (χ i) (hχ i) s hslo hshi)
    simpa only [Finset.prod_const, Finset.card_fin] using h
  have hp3 : Q ^ m ≤ Q ^ 3 := pow_le_pow_right₀ hQ hm
  have hz := norm_zeta_le_linear s hslo hshi hpole
  rw [norm_mul]
  calc
    _ ≤ (16 * u) * Q ^ m :=
      mul_le_mul hz hprod (norm_nonneg _) (by positivity)
    _ ≤ (16 * u) * Q ^ 3 := mul_le_mul_of_nonneg_left hp3 (by positivity)
    _ = 3456 * (q : ℝ) ^ 6 * u ^ 4 := by dsimp [Q]; ring

#print axioms differentiable_characterProduct
#print axioms norm_zeta_characterProduct_le
end GPY.SiegelCharacterProduct
