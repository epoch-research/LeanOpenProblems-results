import Submission.GPY.GaussNorm
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Finite Bessel inequality for Dirichlet characters

Dirichlet characters modulo `q` are an orthogonal family in the space of
functions on `ZMod q`, with squared norm `φ(q)`.  This file establishes their
Gram matrix and the resulting finite Bessel inequality.  It is independent of
prime-distribution estimates and applies to all characters, not just primitive
ones.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 800000

namespace GPY.CharacterBessel

open GPY.LargeSieveMatrix

/-- The unnormalized Gram matrix of all Dirichlet characters modulo `q`. -/
theorem character_gram {q : ℕ} [NeZero q] (χ ψ : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, χ a * (starRingEnd ℂ) (ψ a)) =
      if χ = ψ then (q.totient : ℂ) else 0 := by
  classical
  have heq : (∑ a : ZMod q, χ a * (starRingEnd ℂ) (ψ a)) =
      ∑ a : ZMod q, (χ * ψ⁻¹) a := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [MulChar.mul_apply, ← MulChar.star_apply', starRingEnd_apply]
  rw [heq]
  by_cases h : χ = ψ
  · subst ψ
    simp only [mul_inv_cancel, if_true]
    simpa only [ZMod.card_units_eq_totient] using
      (MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ))
  · have hne : χ * ψ⁻¹ ≠ 1 := by
      intro hh
      exact h (mul_inv_eq_one.mp hh)
    rw [if_neg h]
    exact MulChar.sum_eq_zero_of_ne_one hne

/-- Bessel's inequality for all complex Dirichlet characters modulo `q`. -/
theorem character_bessel {q : ℕ} [NeZero q] (z : ZMod q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖∑ a : ZMod q, χ a * z a‖ ^ 2) ≤
      (q.totient : ℝ) * (∑ a : ZMod q, ‖z a‖ ^ 2) := by
  classical
  have hrow (χ : DirichletCharacter ℂ q) :
      (∑ ψ : DirichletCharacter ℂ q,
        ‖∑ a : ZMod q, χ a * (starRingEnd ℂ) (ψ a)‖) ≤ (q.totient : ℝ) := by
    simp only [character_gram, apply_ite, norm_natCast, norm_zero]
    simp
  exact matrix_bessel (Finset.univ : Finset (DirichletCharacter ℂ q))
    (fun (χ : DirichletCharacter ℂ q) (a : ZMod q) => χ a) z (q.totient : ℝ)
    (Nat.cast_nonneg _) (fun χ _ => hrow χ)

#print axioms character_gram
#print axioms character_bessel

end GPY.CharacterBessel
