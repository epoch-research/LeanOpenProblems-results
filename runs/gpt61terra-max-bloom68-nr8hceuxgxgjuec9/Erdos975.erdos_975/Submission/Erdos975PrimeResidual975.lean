import Mathlib

/-!
# Coprime residual after selecting simple prime factors

The root-weighted sieve needs a coprime residual, not just a factorization by
distinct primes.  This module extracts exactly that residual by partitioning
the full prime-power factorization.
-/

open Finset
namespace Erdos975PrimeResidual975

/-- Selecting any finite set of prime factors that occur to the first power
leaves a coprime positive residual.  The residual is at most the original
number. -/
theorem coprime_residual_of_simple_primes (n : ℕ) (hn : n ≠ 0) (T : Finset ℕ)
    (hT : T ⊆ n.primeFactors) (hsimple : ∀ p ∈ T, n.factorization p = 1) :
    ∃ u ∈ Ioc 0 n, (∏ p ∈ T, p).Coprime u ∧ n = (∏ p ∈ T, p) * u := by
  classical
  let u := ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p
  have hselected : (∏ p ∈ T, p ^ n.factorization p) = ∏ p ∈ T, p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hsimple p hp, pow_one]
  have heq : n = (∏ p ∈ T, p) * u := by
    rw [Nat.prod_primeFactors_pow_factorization hn, ← Finset.prod_sdiff hT, hselected]
    dsimp [u]
    exact Nat.mul_comm _ _
  have hcop : (∏ p ∈ T, p).Coprime u := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := Finset.mem_sdiff.mp hq
    have hpprime : p.Prime := (Nat.mem_primeFactors.mp (hT hp)).1
    have hqprime : q.Prime := (Nat.mem_primeFactors.mp hq'.1).1
    have hpq : p ≠ q := by
      intro h
      subst q
      exact hq'.2 hp
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hpprime hqprime).mpr hpq)
  have hu0 : u ≠ 0 := by
    intro hu
    simp [hu] at heq
    exact hn heq
  have hu_le : u ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (by
    rw [heq]
    exact dvd_mul_left u _)
  exact ⟨u, Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hu0, hu_le⟩, hcop, heq⟩

#print axioms coprime_residual_of_simple_primes

end Erdos975PrimeResidual975
