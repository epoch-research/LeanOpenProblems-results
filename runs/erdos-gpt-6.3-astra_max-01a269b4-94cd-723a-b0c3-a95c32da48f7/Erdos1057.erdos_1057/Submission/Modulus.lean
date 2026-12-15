import Mathlib

namespace Erdos1057

/-- A modulus supported on the primes up to `n ^ a`, divisible by all integers
up to `n ^ u` with the same restriction on their prime factors. -/
theorem factorial_modulus {a n u : ℕ} (ha : 1 ≤ a) (hn : 2 ≤ n) (hu : a + 3 ≤ u) :
    ∃ L : ℕ, n ^ u ≤ L ∧ L ≤ n ^ (2 * u * a * n ^ a) ∧
      L.primeFactors = Nat.primesLE (n ^ a) ∧
      (∀ p ∈ L.primeFactors, n ^ (a + 3) ≤ p ^ (L.factorization p)) ∧
      ∀ d : ℕ, 0 < d → d ≤ n ^ u → (∀ p ∈ d.primeFactors, p ≤ n ^ a) → d ∣ L := by
  let L := (Nat.lcmUpto (n ^ a)) ^ (2 * u)
  have hL : L ≠ 0 := pow_ne_zero _ (Nat.lcmUpto_ne_zero _)
  have hsupp : L.primeFactors = Nat.primesLE (n ^ a) := by
    unfold L
    rw [Nat.primeFactors_pow _ (show 2 * u ≠ 0 by omega), Nat.primeFactors_lcmUpto]
  have hna : n ≤ n ^ a := Nat.le_self_pow (by omega) n
  -- Doubling the positive floor logarithm reaches at least the next exponent.
  have hpow (p : ℕ) (hp : p.Prime) (hle : p ≤ n ^ a) : n ^ u ≤ p ^ (L.factorization p) := by
    have hlog : 1 ≤ Nat.log p (n ^ a) := Nat.le_log_of_pow_le hp.one_lt (by simpa using hle)
    calc
      n ^ u ≤ (p ^ (2 * Nat.log p (n ^ a))) ^ u := by
        apply Nat.pow_le_pow_left
        exact hna.trans ((Nat.lt_pow_succ_log_self hp.one_lt _).le.trans
          (Nat.pow_le_pow_right hp.pos (by omega)))
      _ = p ^ (L.factorization p) := by
        unfold L
        rw [← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.factorization_lcmUpto _ hp, mul_right_comm 2 _ u]
  refine ⟨L, ?_, ?_, hsupp, ?_, ?_⟩
  · exact (hpow 2 Nat.prime_two (hn.trans hna)).trans (Nat.ordProj_le 2 hL)
  · have hfac := Nat.le_of_dvd (Nat.factorial_pos (n ^ a)) (Nat.lcmUpto_dvd_factorial _)
    calc
      L ≤ ((n ^ a) ^ (n ^ a)) ^ (2 * u) :=
        Nat.pow_le_pow_left (hfac.trans (Nat.factorial_le_pow _)) _
      _ = n ^ (2 * u * a * n ^ a) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
  · rw [hsupp]
    intro p hp
    exact (Nat.pow_le_pow_right (by omega) hu).trans
      (hpow p (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp))
  · intro d hd hdu hdprime
    apply (Nat.factorization_prime_le_iff_dvd hd.ne' hL).mp
    intro p hp
    by_cases hpd : p ∣ d
    · exact Nat.factorization_le_of_le_pow
        (hdu.trans (hpow p hp (hdprime p (hp.mem_primeFactors hpd hd.ne'))))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _

/-- Even after removing all entries at most `n ^ (u - 2)` (including zero),
there are enough elements to select a set of size `n ^ (u - 3)`. -/
theorem thin_primes {n u : ℕ} (hn : 2 ≤ n) (hu : 4 ≤ u) (P : Finset ℕ)
    (hP : n ^ (u - 1) ≤ P.card) :
    ∃ P' : Finset ℕ, P' ⊆ P ∧ P'.card = n ^ (u - 3) ∧ ∀ p ∈ P', n ^ (u - 2) < p := by
  have hsmall : n ^ (u - 3) < n ^ (u - 2) := Nat.pow_lt_pow_right hn (by omega)
  have hdouble : 2 * n ^ (u - 2) ≤ P.card := calc
    2 * n ^ (u - 2) ≤ n * n ^ (u - 2) := Nat.mul_le_mul_right _ hn
    _ = n ^ (u - 1) := by rw [← pow_succ', show u - 2 + 1 = u - 1 by omega]
    _ ≤ P.card := hP
  have hcard : n ^ (u - 3) ≤ (P \ Finset.range (n ^ (u - 2) + 1)).card := by
    refine le_trans ?_ (Finset.le_card_sdiff _ _)
    rw [Finset.card_range]
    omega
  obtain ⟨P', hsub, hsize⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨P', hsub.trans Finset.sdiff_subset, hsize, ?_⟩
  intro p hp
  simpa using (Finset.mem_sdiff.mp (hsub hp)).2

end Erdos1057
