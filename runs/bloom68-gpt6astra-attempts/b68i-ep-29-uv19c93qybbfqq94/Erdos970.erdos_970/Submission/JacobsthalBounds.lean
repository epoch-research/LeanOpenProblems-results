import Mathlib

/-!
# A factorial uniform avoidance bound

A finite set `P` of primes can be avoided along any integer arithmetic progression
whose step is divisible by none of those primes, within `(P.card + 1)!` terms.
The proof uses strong induction on `P`, not the Chinese remainder theorem.

The final theorem has the unfolded type of `IsJacobsthalBound k ((k + 1)!)`.
This file is independent of `Submission.Spec`.
-/

namespace JacobsthalBounds

/-- A prime not dividing the step cannot divide two terms whose indices lie in `[0, p)`. -/
private theorem eq_of_prime_dvd_progression {p i j : ℕ} {a d : ℤ}
    (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ d) (hi : i < p) (hj : j < p)
    (hai : (p : ℤ) ∣ a + (i : ℤ) * d) (haj : (p : ℤ) ∣ a + (j : ℤ) * d) :
    i = j := by
  have hmul : (p : ℤ) ∣ ((j : ℤ) - (i : ℤ)) * d := by
    convert Int.dvd_sub haj hai using 1
    ring
  have hdiff : (p : ℤ) ∣ (j : ℤ) - (i : ℤ) :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hmul).resolve_right hd
  exact (Nat.modEq_iff_dvd.mpr hdiff).eq_of_lt_of_lt hi hj

/-- If every prime is larger than the number of primes, pigeonhole gives a survivor
among the first `P.card + 1` terms. -/
private theorem exists_avoiding_large_primes (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a d : ℤ)
    (hd : ∀ p ∈ P, ¬ (p : ℤ) ∣ d) (hlarge : ∀ p ∈ P, P.card < p) :
    ∃ i : ℕ, i < P.card + 1 ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ a + (i : ℤ) * d := by
  classical
  by_contra! h
  have hall : ∀ i : Fin (P.card + 1),
      ∃ p : P, ((p : ℕ) : ℤ) ∣ a + ((i : ℕ) : ℤ) * d := by
    intro i
    obtain ⟨p, hp, hpi⟩ := h (i : ℕ) i.isLt
    exact ⟨⟨p, hp⟩, hpi⟩
  choose f hf using hall
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have hdivj := hf j
    rw [← hij] at hdivj
    exact eq_of_prime_dvd_progression (hP _ (f i).property) (hd _ (f i).property)
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp i.isLt) (hlarge _ (f i).property))
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp j.isLt) (hlarge _ (f i).property))
      (hf i) hdivj
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega

/-- Uniform avoidance of a finite set of distinct primes along an integer arithmetic
progression. The start and step may be arbitrary integers, provided no prime in `P`
divides the step. -/
theorem exists_avoiding_primes_factorial (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (a d : ℤ) (hd : ∀ p ∈ P, ¬ (p : ℤ) ∣ d) :
    ∃ i : ℕ, i < (P.card + 1).factorial ∧
      ∀ p ∈ P, ¬ (p : ℤ) ∣ a + (i : ℤ) * d := by
  classical
  revert hP a d hd
  refine Finset.strongInductionOn P ?_
  intro P ih hP a d hd
  by_cases hsmall : ∃ p ∈ P, p ≤ P.card
  · obtain ⟨p, hp, hple⟩ := hsmall
    -- One of the first two terms is not divisible by `p`.
    have hoffset : ∃ j : ℕ, j ≤ 1 ∧ ¬ (p : ℤ) ∣ a + (j : ℤ) * d := by
      by_cases ha : (p : ℤ) ∣ a
      · refine ⟨1, le_rfl, ?_⟩
        simp only [Nat.cast_one, one_mul]
        intro had
        apply hd p hp
        simpa only [add_sub_cancel_left] using Int.dvd_sub had ha
      · exact ⟨0, by omega, by simpa using ha⟩
    obtain ⟨j, hj, hjavoid⟩ := hoffset
    -- Multiplying the step by `p` preserves admissibility for every other prime.
    have hstep : ∀ q ∈ P.erase p, ¬ (q : ℤ) ∣ (p : ℤ) * d := by
      intro q hq hqd
      obtain ⟨hqne, hqP⟩ := Finset.mem_erase.mp hq
      rcases (Nat.prime_iff_prime_int.mp (hP q hqP)).dvd_or_dvd hqd with hqp | hqd
      · exact hqne ((Nat.prime_dvd_prime_iff_eq (hP q hqP) (hP p hp)).mp
          (Int.natCast_dvd_natCast.mp hqp))
      · exact hd q hqP hqd
    obtain ⟨i, hi, hiavoid⟩ := ih (P.erase p) (Finset.erase_ssubset hp)
      (fun q hq => hP q (Finset.mem_of_mem_erase hq))
      (a + (j : ℤ) * d) ((p : ℤ) * d) hstep
    rw [Finset.card_erase_add_one hp] at hi
    refine ⟨j + p * i, ?_, ?_⟩
    · have hjp : j < p := lt_of_le_of_lt hj (hP p hp).one_lt
      calc
        j + p * i < p + p * i := Nat.add_lt_add_right hjp _
        _ = p * (i + 1) := by ring
        _ ≤ p * P.card.factorial := Nat.mul_le_mul_left p (by omega)
        _ ≤ (P.card + 1) * P.card.factorial := Nat.mul_le_mul_right _ (by omega)
        _ = (P.card + 1).factorial := (Nat.factorial_succ _).symm
    · intro q hq
      have hidx : a + ((j + p * i : ℕ) : ℤ) * d =
          (a + (j : ℤ) * d) + (i : ℤ) * ((p : ℤ) * d) := by
        push_cast
        ring
      rw [hidx]
      by_cases hqp : q = p
      · subst q
        intro hdiv
        apply hjavoid
        have hterm : (p : ℤ) ∣ (i : ℤ) * ((p : ℤ) * d) :=
          ⟨(i : ℤ) * d, by ring⟩
        simpa only [add_sub_cancel_right] using Int.dvd_sub hdiv hterm
      · exact hiavoid q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
  · have hlarge : ∀ p ∈ P, P.card < p := by
      intro p hp
      exact lt_of_not_ge (fun hle => hsmall ⟨p, hp, hle⟩)
    obtain ⟨i, hi, hiavoid⟩ := exists_avoiding_large_primes P hP a d hd hlarge
    exact ⟨i, hi.trans_le (Nat.self_le_factorial _), hiavoid⟩

/-- Every interval of `(k + 1)!` consecutive integers contains an integer coprime to
any positive `n` with at most `k` distinct prime factors.

In a file defining `IsJacobsthalBound` as in the specification, the desired bound is
`by exact JacobsthalBounds.factorial_uniform_bound k`.
-/
theorem factorial_uniform_bound (k : ℕ) :
    ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < (k + 1).factorial ∧ (a + i).natAbs.Coprime n := by
  intro n hn hk a
  obtain ⟨i, hi, hiavoid⟩ := exists_avoiding_primes_factorial n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) a 1 (by
      intro p hp hdiv
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        (Int.natCast_dvd_natCast.mp hdiv))
  refine ⟨i, hi.trans_le (Nat.factorial_le (Nat.add_le_add_right hk 1)), ?_⟩
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hpn hpi
  apply hiavoid p (hp.mem_primeFactors hpn hn.ne')
  simpa only [mul_one] using Int.natCast_dvd.mpr hpi

end JacobsthalBounds
