import Mathlib

/-!
# Elementary uniform bounds for avoiding prime residue classes

This file provides a factorial bound depending only on the number of prime moduli.
It does not assert a quadratic bound.
-/

namespace JacobsthalAux

/-- Fewer than `m` residue classes modulo numbers at least `m` cannot cover
all of `0, ..., m - 1`. -/
theorem exists_avoiding_residues_of_large_moduli (P : Finset ℕ) (m : ℕ)
    (hcard : P.card < m) (hlarge : ∀ p ∈ P, m ≤ p) (r : ℕ → ℕ) :
    ∃ i < m, ∀ p ∈ P, i % p ≠ r p % p := by
  classical
  have hsize : (P.image (fun p => r p % p)).card < (Finset.range m).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt Finset.card_image_le hcard
  obtain ⟨i, hi, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  have him : i < m := Finset.mem_range.mp hi
  refine ⟨i, him, ?_⟩
  intro p hp heq
  apply hnot
  refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
  simpa [Nat.mod_eq_of_lt (lt_of_lt_of_le him (hlarge p hp))] using heq.symm

/-- A forbidden class pulls back along `j + p * t` to at most one residue class
when `p` and the modulus are coprime. If the class has no preimage, any residue
may be chosen. -/
theorem exists_affine_avoidance_residue (p j q r : ℕ) :
    ∃ s : ℕ, q.Coprime p → ∀ t : ℕ,
      t % q ≠ s % q → (j + p * t) % q ≠ r % q := by
  classical
  by_cases h : ∃ u : ℕ, (j + p * u) % q = r % q
  · obtain ⟨u, hu⟩ := h
    refine ⟨u, ?_⟩
    intro hcop t ht hbad
    apply ht
    have heq : Nat.ModEq q (j + p * t) (j + p * u) := hbad.trans hu.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_left_cancel' j heq)
  · exact ⟨0, fun _ t _ hbad => h ⟨t, hbad⟩⟩

/-- At most `k` forbidden classes, one for each of a finite set of distinct
primes, miss some natural number strictly below `(k + 1)!`. -/
theorem exists_avoiding_prime_residues_factorial (k : ℕ) (P : Finset ℕ)
    (hprime : ∀ p ∈ P, Nat.Prime p) (hcard : P.card ≤ k) (r : ℕ → ℕ) :
    ∃ i < (k + 1).factorial, ∀ p ∈ P, i % p ≠ r p % p := by
  classical
  induction k generalizing P r with
  | zero =>
      have hP : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst P
      exact ⟨0, by simp, by simp⟩
  | succ k ih =>
      by_cases hsmall : ∃ p ∈ P, p ≤ k + 2
      · obtain ⟨p, hpP, hpbound⟩ := hsmall
        have hp : p.Prime := hprime p hpP
        obtain ⟨j, hjlt, hjavoid⟩ : ∃ j < p, j % p ≠ r p % p := by
          by_cases hr : r p % p = 0
          · refine ⟨1, hp.one_lt, ?_⟩
            simp [Nat.mod_eq_of_lt hp.one_lt, hr]
          · exact ⟨0, hp.pos, by simpa using Ne.symm hr⟩
        choose s hs using fun q : ℕ => exists_affine_avoidance_residue p j q (r q)
        have hcard' : (P.erase p).card ≤ k := by
          have := Finset.card_erase_add_one hpP
          omega
        obtain ⟨t, ht, htavoid⟩ := ih (P.erase p)
          (fun q hq => hprime q (Finset.mem_of_mem_erase hq)) hcard' s
        refine ⟨j + p * t, ?_, ?_⟩
        · calc
            j + p * t < p * (t + 1) := by nlinarith
            _ ≤ p * (k + 1).factorial :=
              Nat.mul_le_mul_left p (Nat.succ_le_iff.mpr ht)
            _ ≤ (k + 2) * (k + 1).factorial :=
              Nat.mul_le_mul_right _ hpbound
            _ = (k + 1 + 1).factorial := (Nat.factorial_succ (k + 1)).symm
        · intro q hq
          by_cases hqp : q = p
          · subst q
            simpa [Nat.add_mod, Nat.mul_mod] using hjavoid
          · have hqerase : q ∈ P.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
            exact hs q ((Nat.coprime_primes (hprime q hq) hp).mpr hqp) t
              (htavoid q hqerase)
      · have hlarge : ∀ p ∈ P, k + 2 ≤ p := by
          intro p hp
          have : ¬p ≤ k + 2 := fun h => hsmall ⟨p, hp, h⟩
          omega
        obtain ⟨i, hi, hiavoid⟩ := exists_avoiding_residues_of_large_moduli P (k + 2)
          (by omega) hlarge r
        exact ⟨i, lt_of_lt_of_le hi (Nat.self_le_factorial (k + 2)), hiavoid⟩

/-- For any integer starting point, an interval of `(k + 1)!` consecutive
integers contains an integer coprime to any positive natural number having
at most `k` distinct prime factors. -/
theorem exists_coprime_shift_factorial (k n : ℕ) (hn : 0 < n)
    (hcard : n.primeFactors.card ≤ k) (a : ℤ) :
    ∃ i < (k + 1).factorial, (a + (i : ℤ)).natAbs.Coprime n := by
  obtain ⟨i, hi, hiavoid⟩ := exists_avoiding_prime_residues_factorial k n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard
    (fun p => ((-a) % (p : ℤ)).toNat)
  refine ⟨i, hi, Nat.Coprime.symm (Nat.coprime_of_dvd ?_)⟩
  intro p hp hpn hpai
  apply hiavoid p (hp.mem_primeFactors hpn (Nat.ne_of_gt hn))
  have hdvd : (p : ℤ) ∣ a + (i : ℤ) := Int.natCast_dvd.mpr hpai
  have hmod : Int.ModEq (p : ℤ) (i : ℤ) (-a) := by
    have hz := Int.modEq_zero_iff_dvd.mpr hdvd
    simpa using hz.sub (Int.ModEq.refl a)
  have hnonneg : 0 ≤ (-a) % (p : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
  apply Int.natCast_modEq_iff.mp
  change (i : ℤ) % (p : ℤ) = ((((-a) % (p : ℤ)).toNat : ℕ) : ℤ) % (p : ℤ)
  rw [Int.toNat_of_nonneg hnonneg, Int.emod_emod]
  exact hmod

end JacobsthalAux
