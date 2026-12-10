import FormalConjecturesUtil

/-! # Bounds for natural numbers with prime factors in a fixed finite set -/

namespace Erdos126.Aux

open scoped BigOperators

/-- Extending a prime-power product past its support only adds factors of one. -/
private theorem eq_prod_prime_parts {d : ℕ} {S : Finset ℕ} (hd : d ≠ 0)
    (hs : d.primeFactors ⊆ S) : d = ∏ p ∈ S, p ^ d.factorization p :=
  (Nat.prod_factorization_pow_eq_self hd).symm.trans
    (d.factorization.prod_of_support_subset hs (· ^ ·) (fun p _ ↦ pow_zero p))

/-- Taking the largest required exponent at each prime gives a bounded common multiple. -/
theorem common_multiple {U S : Finset ℕ} {D : ℕ} (hD : 0 < D)
    (hU : ∀ d ∈ U, 0 < d ∧ d ≤ D ∧ d.primeFactors ⊆ S) :
    ∃ L : ℕ, 0 < L ∧ L ≤ D ^ S.card ∧ ∀ d ∈ U, d ∣ L := by
  let e (p : ℕ) := U.sup fun d ↦ d.factorization p
  have hpart (p : ℕ) : 0 < p ^ e p ∧ p ^ e p ≤ D := by
    rcases U.eq_empty_or_nonempty with h | h
    · simpa [e, h] using Nat.succ_le_of_lt hD
    · obtain ⟨d, hd, hmax⟩ := U.exists_mem_eq_sup h (fun d ↦ d.factorization p)
      rw [show e p = d.factorization p from hmax]
      obtain ⟨hpos, hle, _⟩ := hU d hd
      exact ⟨Nat.ordProj_pos d p, (Nat.ordProj_le p hpos.ne').trans hle⟩
  refine ⟨∏ p ∈ S, p ^ e p, Finset.prod_pos (fun p _ ↦ (hpart p).1),
    Finset.prod_le_pow_card S _ D (fun p _ ↦ (hpart p).2), ?_⟩
  intro d hd
  obtain ⟨hpos, _, hs⟩ := hU d hd
  calc
    d = ∏ p ∈ S, p ^ d.factorization p := eq_prod_prime_parts hpos.ne' hs
    _ ∣ ∏ p ∈ S, p ^ e p :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦
        pow_dvd_pow p (Finset.le_sup (f := fun n : ℕ ↦ n.factorization p) hd)

/-- Some prime-power part of `d` is large enough to bound the product of all its parts. -/
theorem large_prime_part {S : Finset ℕ} {d : ℕ} (hd : 1 < d) (hs : d.primeFactors ⊆ S) :
    ∃ p ∈ S, p.Prime ∧ d ≤ (p ^ d.factorization p) ^ S.card := by
  obtain ⟨p, hp, hmax⟩ := d.primeFactors.exists_max_image (fun q ↦ q ^ d.factorization q)
    (Nat.nonempty_primeFactors.mpr hd)
  refine ⟨p, hs hp, Nat.prime_of_mem_primeFactors hp, ?_⟩
  calc
    d = ∏ q ∈ S, q ^ d.factorization q := eq_prod_prime_parts (Nat.ne_zero_of_lt hd) hs
    _ ≤ (p ^ d.factorization p) ^ S.card := by
      apply Finset.prod_le_pow_card
      intro q _
      by_cases hq : q ∈ d.primeFactors
      · exact hmax q hq
      · rw [(Finsupp.notMem_support_iff (f := d.factorization)).mp hq, pow_zero]
        exact Nat.succ_le_of_lt (Nat.ordProj_pos d p)

end Erdos126.Aux
