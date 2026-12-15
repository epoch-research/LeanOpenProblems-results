import Submission.Maynard.TotientWeights

/-!
# Elementary prime-coordinate local inequalities

On squarefree integers the prime Selberg factor `g` satisfies
`g(n)n ≤ φ(n)²`.  The proof compares finite Euler factors, including the
zero factor at the prime `2`.  This inequality is useful without imposing an
odd wheel or dividing by `g`.
-/

open Finset
open scoped BigOperators

namespace Maynard.PrimeGWeights

open Maynard.PrimeKernel Maynard.TotientWeights

/-- The local inequality at every prime, including `2`. -/
theorem primeG_mul_prime_le_phi_sq {p : ℕ} (hp : p.Prime) :
    primeG p * (p : ℝ) ≤ (p.totient : ℝ) ^ 2 := by
  rw [primeG_prime hp, Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  push_cast
  nlinarith [sq_nonneg (1 : ℝ)]

/-- Finite Euler products give the squarefree inequality `g(n)n ≤ φ(n)²`. -/
theorem primeG_mul_self_le_phi_sq {n : ℕ} (hn : Squarefree n) :
    primeG n * (n : ℝ) ≤ (n.totient : ℝ) ^ 2 := by
  classical
  have hleft : primeG n * (n : ℝ) =
      ∏ p ∈ n.primeFactors, primeG p * (p : ℝ) := by
    rw [Finset.prod_mul_distrib, primeG_multiplicative.prod_primeFactors hn]
    have hid := idAF_multiplicative.prod_primeFactors hn
    simpa only [idAF_apply] using congrArg (fun x : ℝ => primeG n * x) hid.symm
  have hright : (n.totient : ℝ) ^ 2 =
      ∏ p ∈ n.primeFactors, (p.totient : ℝ) ^ 2 := by
    have hφ := phiAF_multiplicative.prod_primeFactors hn
    simp only [phiAF_apply] at hφ
    rw [Finset.prod_pow, hφ]
  rw [hleft, hright]
  apply Finset.prod_le_prod
  · intro p hp
    exact mul_nonneg (primeG_nonneg p) (Nat.cast_nonneg p)
  · intro p hp
    exact primeG_mul_prime_le_phi_sq (Nat.prime_of_mem_primeFactors hp)

/-- The scalar factor used for an unnormalized prime Selberg transform. -/
noncomputable def B (n : ℕ) : ℝ := (n : ℝ) / (n.totient : ℝ) ^ 2

theorem B_nonneg (n : ℕ) : 0 ≤ B n := by
  unfold B
  positivity

theorem B_one : B 1 = 1 := by norm_num [B]

/-- The prime `g` factor cancels at most one `B` factor. -/
theorem primeG_mul_B_le_one {n : ℕ} (hn : Squarefree n) : primeG n * B n ≤ 1 := by
  have hφ : (0 : ℝ) < (n.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)
  unfold B
  rw [← mul_div_assoc]
  apply (div_le_one₀ (sq_pos_of_pos hφ)).2
  exact primeG_mul_self_le_phi_sq hn

#print axioms primeG_mul_prime_le_phi_sq
#print axioms primeG_mul_self_le_phi_sq
#print axioms primeG_mul_B_le_one

end Maynard.PrimeGWeights
