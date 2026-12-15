import Mathlib

/-!
# An admissible polynomial with a fixed prime divisor

Nair–Tenenbaum-type statements sometimes require that no prime divide all
polynomial values.  This file checks that the assumption is not forced by
irreducibility and eventual positivity: `X²+X+2` is irreducible, is positive,
and every integer value is even.  It does not assert the Erdős 975 limit.
This file is independent of `Submission.Spec`.
-/

open Polynomial Filter
open scoped Topology

namespace Erdos975FixedPrime

noncomputable def f : ℤ[X] := X ^ 2 + X + 2

theorem degree_two : f.natDegree = 2 := by
  unfold f
  compute_degree!

theorem f_monic : f.Monic := by
  unfold f
  monicity!

theorem irreducible_mod_three : Irreducible (f.map (Int.castRingHom (ZMod 3))) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp only [Finset.mem_Icc]
    have hdeg : (f.map (Int.castRingHom (ZMod 3))).natDegree = 2 :=
      (f_monic.natDegree_map (Int.castRingHom (ZMod 3))).trans degree_two
    omega
  · intro r
    have h : r ^ 2 + r + 2 ≠ 0 := by fin_cases r <;> decide
    simpa [f, Polynomial.IsRoot] using h

theorem f_irreducible : Irreducible f :=
  f_monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) f irreducible_mod_three

theorem f_positive (n : ℤ) : 1 ≤ f.eval n := by
  simp only [f, eval_add, eval_pow, eval_X, eval_ofNat]
  nlinarith [sq_nonneg (2 * n + 1)]

theorem fixed_prime_divisor (n : ℤ) : (2 : ℤ) ∣ f.eval n := by
  simp only [f, eval_add, eval_pow, eval_X, eval_ofNat]
  have h := Int.two_dvd_mul_add_one n
  have heq : n ^ 2 + n + 2 = n * (n + 1) + 2 := by ring
  rw [heq]
  exact dvd_add h (dvd_refl 2)

/-- All original polynomial assumptions hold, yet 2 divides every value. -/
theorem admissible_with_fixed_prime :
    f.natDegree ≠ 0 ∧ Irreducible f ∧
    (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) ∧
    ∃ p : ℕ, p.Prime ∧ ∀ n : ℤ, (p : ℤ) ∣ f.eval n := by
  refine ⟨by rw [degree_two]; decide, f_irreducible, ?_, 2, Nat.prime_two, fixed_prime_divisor⟩
  exact Filter.Eventually.of_forall f_positive

#print axioms admissible_with_fixed_prime

end Erdos975FixedPrime
