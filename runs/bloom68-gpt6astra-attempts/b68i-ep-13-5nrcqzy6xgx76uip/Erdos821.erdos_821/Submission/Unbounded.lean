import Submission.CommonTarget
import Submission.PrimeAntichain

/-!
# Unbounded multiplicities of Euler's totient

Prime antichains and the explicit common-target construction give, for every
`k`, a target and a fiber both of size at least `2 ^ k`. In particular, every
fixed lower bound on multiplicity is attained for infinitely many targets.
This does not provide a power lower bound relative to the target's size.
-/

namespace Erdos821Unbounded

open Erdos821Finite Erdos821CommonTarget

/-- The target constructed from odd primes is itself at least `2 ^ |P|`. -/
theorem two_pow_card_le_commonTarget (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ 3 ≤ p) :
    2 ^ P.card ≤ commonTarget P := by
  have hφ : 0 < Nat.totient (primeProduct (totientProduct P).primeFactors) :=
    Nat.totient_pos.mpr
      (primeProduct_pos _ (fun _ hp => Nat.prime_of_mem_primeFactors hp))
  calc
    2 ^ P.card ≤ totientProduct P :=
      Finset.pow_card_le_prod P (fun p => p - 1) 2 (fun p hp => by
        have := (hP p hp).2
        omega)
    _ ≤ commonTarget P := Nat.le_mul_of_pos_left _ hφ

/-- Both the target and its inverse-totient multiplicity can exceed any fixed
power of two. The proof is unconditional. -/
theorem exists_two_pow_le_target_and_multiplicity (k : ℕ) :
    ∃ n : ℕ, 2 ^ k ≤ n ∧ 2 ^ k ≤ gLocal n := by
  obtain ⟨P, hcard, hP, hanti⟩ := PrimeAntichain.exists_card k
  refine ⟨commonTarget P, ?_, ?_⟩
  · simpa only [hcard] using two_pow_card_le_commonTarget P hP
  · simpa only [hcard] using
      two_pow_card_le_gLocal_commonTarget P (fun p hp => (hP p hp).1) hanti

/-- The multiplicity function is unbounded, even on positive targets. -/
theorem exists_multiplicity_gt (K : ℕ) :
    ∃ n : ℕ, 0 < n ∧ K < gLocal n := by
  obtain ⟨n, hn, hg⟩ := exists_two_pow_le_target_and_multiplicity K
  exact ⟨n, lt_of_lt_of_le (pow_pos (by decide) K) hn,
    lt_of_lt_of_le Nat.lt_two_pow_self hg⟩

/-- Every fixed multiplicity threshold is exceeded infinitely often. -/
theorem infinite_multiplicity_gt (K : ℕ) :
    {n : ℕ | K < gLocal n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, hg⟩ := exists_two_pow_le_target_and_multiplicity (max B K)
  refine ⟨n, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_max_right B K) (lt_of_lt_of_le Nat.lt_two_pow_self hg)
  · exact lt_of_le_of_lt (le_max_left B K) (lt_of_lt_of_le Nat.lt_two_pow_self hn)

end Erdos821Unbounded
