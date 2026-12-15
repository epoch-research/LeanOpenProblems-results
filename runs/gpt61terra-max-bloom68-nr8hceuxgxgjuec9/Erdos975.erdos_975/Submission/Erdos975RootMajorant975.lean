import Submission.Erdos975RootResidues
import Submission.Erdos975Landreau975

/-!
# Global root bounds from good and bad prime powers

For a nonconstant separable integral polynomial, the good-prime Hensel bound
and the resultant-controlled exceptional-prime bound combine to give a
single uniform prime-power bound.  Multiplicativity then gives the reusable
majorant `ρ(n) ≤ τ(n)^C`.  Irreducibility over `ℤ` supplies separability.
-/

open Polynomial Finset
namespace Erdos975RootMajorant975

open Erdos975SourceAudit Erdos975GoodPrimes Erdos975BadPrimeRoots
open Erdos975Landreau975

/-- Uniform in both prime and exponent, including all exceptional primes. -/
theorem uniform_prime_power_root_bound (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ C : ℕ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ (C : ℝ) := by
  classical
  let R := derivativeResultant f
  have hR : R ≠ 0 := derivativeResultant_ne_zero_of_separable f hsep
  have hRnat : R.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hR
  let S := R.natAbs.divisors
  let B : ℕ → ℕ := fun p ↦ p ^ (2 * padicValInt p R + 1)
  let C := f.natDegree + S.sup B + 1
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro p hp k hk
  let : Fact p.Prime := ⟨hp⟩
  by_cases hbad : (p : ℤ) ∣ R
  · have hpS : p ∈ S := Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp hbad, hRnat⟩
    have hb : B p ≤ S.sup B := Finset.le_sup hpS
    have hc : B p ≤ C := by dsimp [C]; omega
    have hroot := rootCoeff_prime_power_le_resultant p f hfdeg hR k
    exact hroot.trans (by exact_mod_cast hc)
  · have hroot := (rootCoeff_good_prime_power f hfdeg p k hk hbad).2
    have hc : f.natDegree ≤ C := by dsimp [C]; omega
    exact hroot.trans (by exact_mod_cast hc)

lemma le_two_pow (C : ℕ) : C ≤ 2 ^ C := by
  induction C with
  | zero => simp
  | succ C ih =>
      rw [pow_succ]
      nlinarith [Nat.two_pow_pos C]

/-- A uniform prime-power bound implies a global polynomial-in-`τ` bound. -/
theorem rootCoeff_le_tau_pow_of_prime_power_bound (f : ℤ[X]) (C : ℕ) (hC : 0 < C)
    (hbound : ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      polynomialRootCoeff f (p ^ k) ≤ (C : ℝ)) :
    ∀ n : ℕ, polynomialRootCoeff f n ≤ ((tau n) ^ C : ℕ) := by
  intro n
  by_cases hn : n = 0
  · simp [hn, polynomialRootCoeff, tau, hC.ne']
  · have hmult := polynomialRootCoeff_multiplicative f
    rw [hmult.multiplicative_factorization _ hn]
    simp only [Finsupp.prod, Nat.support_factorization]
    rw [tau, Nat.card_divisors hn, ← Finset.prod_pow, Nat.cast_prod]
    apply Finset.prod_le_prod (fun p _ ↦ Erdos975LocalCorrection.polynomialRootCoeff_nonneg f _)
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hexp : 0 < n.factorization p := by
      have hp' : p ∈ n.factorization.support := by simpa [Nat.support_factorization] using hp
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp')
    have hnum : C ≤ (n.factorization p + 1) ^ C := by
      calc
        C ≤ 2 ^ C := le_two_pow C
        _ ≤ (n.factorization p + 1) ^ C := Nat.pow_le_pow_left (by omega) C
    calc
      polynomialRootCoeff f (p ^ n.factorization p) ≤ (C : ℝ) :=
        hbound p hprime _ hexp
      _ ≤ (((n.factorization p + 1) ^ C : ℕ) : ℝ) := by exact_mod_cast hnum

/-- Global `ρ(n) ≤ τ(n)^C` for any nonconstant separable integral polynomial. -/
theorem rootCoeff_le_tau_pow_of_separable (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, polynomialRootCoeff f n ≤ ((tau n) ^ C : ℕ) := by
  obtain ⟨C, hC, hb⟩ := uniform_prime_power_root_bound f hfdeg hsep
  exact ⟨C, hC, rootCoeff_le_tau_pow_of_prime_power_bound f C hC hb⟩

/-- Global `ρ(n) ≤ τ(n)^C` in precisely the irreducible, nonconstant case. -/
theorem rootCoeff_le_tau_pow_of_irreducible (f : ℤ[X]) (hfdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, polynomialRootCoeff f n ≤ ((tau n) ^ C : ℕ) := by
  have hprim : f.IsPrimitive := hirr.isPrimitive hfdeg
  exact rootCoeff_le_tau_pow_of_separable f hfdeg
    (rational_separable_of_primitive_irreducible f hprim hirr)

#print axioms uniform_prime_power_root_bound
#print axioms rootCoeff_le_tau_pow_of_prime_power_bound
#print axioms rootCoeff_le_tau_pow_of_separable
#print axioms rootCoeff_le_tau_pow_of_irreducible

end Erdos975RootMajorant975
