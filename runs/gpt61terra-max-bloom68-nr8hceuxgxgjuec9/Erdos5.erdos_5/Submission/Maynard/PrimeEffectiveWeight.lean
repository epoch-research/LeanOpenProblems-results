import Submission.Maynard.PrimeSliceDiagonal

/-!
# Effective outer weight for a prime-coordinate slice

The principal prime diagonal has scalar outer weight
`g(n) n² / φ(n)^4`.  On squarefree numbers coprime to an even wheel this
weight lies between `1/φ(n)` and `n/φ(n)²`.  The comparison is proved by
finite Euler products and includes the `g(2)=0` case by excluding even
support only when the wheel actually contains `2`.
-/

open Finset Real Classical
open scoped BigOperators

namespace Maynard.PrimeEffectiveWeight

open Maynard.PrimeKernel Maynard.PrimeGWeights Maynard.PrimeBWeights
open Maynard.CollisionBudget Maynard.TotientWeights

/-- The scalar arithmetic weight in the principal prime diagonal. -/
noncomputable def effective (n : ℕ) : ℝ := primeG n * B n ^ 2

/-- The effective weight restricted to squarefree wheel-coprime numbers. -/
noncomputable def effectiveWeight (W n : ℕ) : ℝ :=
  if Squarefree n ∧ Nat.Coprime W n then effective n else 0

theorem effective_nonneg (n : ℕ) : 0 ≤ effective n :=
  mul_nonneg (primeG_nonneg n) (sq_nonneg (B n))

theorem effectiveWeight_nonneg (W n : ℕ) : 0 ≤ effectiveWeight W n := by
  unfold effectiveWeight
  split_ifs <;> simp [effective_nonneg]

theorem effective_one : effective 1 = 1 := by
  simp [effective, primeG_multiplicative.map_one, B_one]

/-- The `B` weight factors into its prime values on squarefree inputs. -/
theorem B_eq_prod_primeFactors {n : ℕ} (hsq : Squarefree n) :
    B n = ∏ p ∈ n.primeFactors, B p := by
  have hn : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    have h := idAF_multiplicative.prod_primeFactors hsq
    simpa only [idAF_apply] using h.symm
  have hφ : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p.totient : ℝ) := by
    have h := phiAF_multiplicative.prod_primeFactors hsq
    simpa only [phiAF_apply] using h.symm
  unfold B
  rw [hn, hφ, ← Finset.prod_pow, Finset.prod_div_distrib]

/-- The effective scalar weight has the expected finite Euler product. -/
theorem effective_eq_prod_primeFactors {n : ℕ} (hsq : Squarefree n) :
    effective n = ∏ p ∈ n.primeFactors, effective p := by
  have hg : primeG n = ∏ p ∈ n.primeFactors, primeG p :=
    (primeG_multiplicative.prod_primeFactors hsq).symm
  unfold effective
  rw [hg, B_eq_prod_primeFactors hsq, ← Finset.prod_pow, Finset.prod_mul_distrib]

/-- On squarefree inputs the effective weight is at most `B`. -/
theorem effective_le_B {n : ℕ} (hsq : Squarefree n) : effective n ≤ B n := by
  have h := mul_le_mul_of_nonneg_right (primeG_mul_B_le_one hsq) (B_nonneg n)
  unfold effective
  nlinarith

/-- At every odd prime, the effective weight dominates reciprocal totient. -/
theorem invPhi_le_effective_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (1 : ℝ) / (p.totient : ℝ) ≤ effective p := by
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hφ : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
    norm_num
  have hφp : 0 < (p : ℝ) - 1 := by linarith
  have hφne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hφp
  have hnum : 0 ≤ (p : ℝ) ^ 2 - 3 * (p : ℝ) + 1 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ p by linarith) (show (0 : ℝ) ≤ (p : ℝ) - 3 by linarith)]
  have hid : effective p - 1 / (p.totient : ℝ) =
      ((p : ℝ) ^ 2 - 3 * (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 4 := by
    unfold effective B
    rw [primeG_prime hp, hφ]
    field_simp
    <;> ring
  have hnonneg : 0 ≤ effective p - 1 / (p.totient : ℝ) := by
    rw [hid]
    exact div_nonneg hnum (pow_nonneg hφp.le _)
  linarith

/-- For an odd squarefree integer, the finite Euler product of effective
weights dominates the reciprocal totient. -/
theorem invPhi_le_effective_of_not_two_dvd {n : ℕ} (hsq : Squarefree n)
    (hodd : ¬ 2 ∣ n) : (1 : ℝ) / (n.totient : ℝ) ≤ effective n := by
  have hφ : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p.totient : ℝ) := by
    have h := phiAF_multiplicative.prod_primeFactors hsq
    simpa only [phiAF_apply] using h.symm
  have hleft : (1 : ℝ) / (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, (1 : ℝ) / (p.totient : ℝ) := by
    rw [hφ, Finset.prod_div_distrib]
    simp
  rw [hleft, effective_eq_prod_primeFactors hsq]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpn := Nat.dvd_of_mem_primeFactors hp
    have hpne : p ≠ 2 := fun h => hodd (h ▸ hpn)
    have hp3 : 3 ≤ p := by have := hp'.two_le; omega
    exact invPhi_le_effective_prime hp' hp3

/-- The effective wheel weight is at most the wheel-restricted `B` weight. -/
theorem effectiveWeight_le_BWeight (W n : ℕ) : effectiveWeight W n ≤ BWeight W n := by
  unfold effectiveWeight BWeight
  split_ifs with h
  · exact effective_le_B h.1
  · rfl

/-- If the wheel is even, its effective weight dominates the harmonic
weight pointwise. -/
theorem harmonicWeight_le_effectiveWeight {W n : ℕ} (hW : 2 ∣ W) :
    harmonicWeight W n ≤ effectiveWeight W n := by
  unfold harmonicWeight effectiveWeight
  split_ifs with h
  · have hodd : ¬ 2 ∣ n := by
      intro hn
      have hone := Nat.eq_one_of_dvd_coprimes h.2 hW hn
      norm_num at hone
    exact invPhi_le_effective_of_not_two_dvd h.1 hodd
  · rfl

#print axioms B_eq_prod_primeFactors
#print axioms effective_eq_prod_primeFactors
#print axioms invPhi_le_effective_of_not_two_dvd
#print axioms effectiveWeight_le_BWeight
#print axioms harmonicWeight_le_effectiveWeight

end Maynard.PrimeEffectiveWeight
