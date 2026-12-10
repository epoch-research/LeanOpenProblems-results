import Mathlib

/-!
# Prime-residue covers and uniform Jacobsthal bounds

`PrimeResidueCover k m` says that one residue class for each of at most `k`
distinct primes covers the natural indices `i < m`.

The main theorem `uniform_bound_iff_not_primeResidueCover` is an exact
combinatorial reformulation of the unfolded uniform Jacobsthal bound. It does
not establish any particular numerical bound. This file is independent of
`Submission.Spec` and makes no positivity assumptions on `k` or `m`.
-/

namespace JacobsthalBounds

/-- A cover of `[0, m)` by one residue class for each of at most `k` primes.
Residues need not be reduced modulo their primes. -/
def PrimeResidueCover (k m : ℕ) : Prop :=
  ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ P.card ≤ k ∧
    ∃ r : ℕ → ℕ, ∀ i : ℕ, i < m → ∃ p ∈ P, Nat.ModEq p i (r p)

/-- A prime-residue cover is equivalent to a length-`m` interval containing no
integer coprime to some positive integer with at most `k` distinct prime factors.

For the forward direction, the modulus is the product of the covering primes,
and the interval starts at the negative of a finite CRT solution. -/
theorem primeResidueCover_iff_exists_bad_interval (k m : ℕ) :
    PrimeResidueCover k m ↔
      ∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧
        ∃ a : ℤ, ∀ i : ℕ, i < m → ¬ (a + i).natAbs.Coprime n := by
  classical
  constructor
  · rintro ⟨P, hP, hcard, r, hcover⟩
    have hpair : Set.Pairwise (P : Set ℕ) Nat.Coprime := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
    obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset r id P
      (fun p hp => (hP p hp).ne_zero) hpair
    refine ⟨∏ p ∈ P, p, Finset.prod_pos (fun p hp => (hP p hp).pos), ?_,
      -(b : ℤ), ?_⟩
    · simpa only [Nat.primeFactors_prod hP] using hcard
    · intro i hi hcoprime
      obtain ⟨p, hp, hip⟩ := hcover i hi
      have hdiv : (p : ℤ) ∣ -(b : ℤ) + i := by
        simpa only [id_eq, sub_eq_add_neg, add_comm] using
          (Nat.modEq_iff_dvd.mp ((hb p hp).trans hip.symm))
      exact Nat.not_coprime_of_dvd_of_dvd (hP p hp).one_lt
        (Int.natCast_dvd.mp hdiv) (Finset.dvd_prod_of_mem id hp) hcoprime
  · rintro ⟨n, hn, hcard, a, hbad⟩
    refine ⟨n.primeFactors, fun p hp => Nat.prime_of_mem_primeFactors hp, hcard,
      fun p => ((-a) % (p : ℤ)).toNat, ?_⟩
    intro i hi
    obtain ⟨p, hp, hpi, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hbad i hi)
    refine ⟨p, hp.mem_primeFactors hpn hn.ne', ?_⟩
    apply Int.natCast_modEq_iff.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))]
    apply Int.ModEq.trans ?_ (Int.mod_modEq (-a) (p : ℤ)).symm
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    simpa only [sub_neg_eq_add, add_comm] using (Int.natCast_dvd.mpr hpi)

/-- Exact combinatorial reduction of the unfolded uniform Jacobsthal bound.
This equivalence holds also for `k = 0` and `m = 0`. -/
theorem uniform_bound_iff_not_primeResidueCover (k m : ℕ) :
    (∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
      ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n) ↔
      ¬ PrimeResidueCover k m := by
  constructor
  · intro hbound hcover
    obtain ⟨n, hn, hcard, a, hbad⟩ :=
      (primeResidueCover_iff_exists_bad_interval k m).mp hcover
    obtain ⟨i, hi, hcoprime⟩ := hbound n hn hcard a
    exact hbad i hi hcoprime
  · intro hcover n hn hcard a
    by_contra! hbad
    exact hcover ((primeResidueCover_iff_exists_bad_interval k m).mpr
      ⟨n, hn, hcard, a, hbad⟩)

/-- The empty interval is covered by the empty set of primes. -/
@[simp] theorem primeResidueCover_zero_length (k : ℕ) : PrimeResidueCover k 0 := by
  refine ⟨∅, by simp, by simp, fun _ => 0, ?_⟩
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

/-- With no primes available, precisely the empty interval can be covered. -/
@[simp] theorem primeResidueCover_zero_primes (m : ℕ) :
    PrimeResidueCover 0 m ↔ m = 0 := by
  constructor
  · rintro ⟨P, _, hcard, r, hcover⟩
    have hP : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    by_contra hm
    obtain ⟨p, hp, _⟩ := hcover 0 (Nat.pos_of_ne_zero hm)
    simp [hP] at hp
  · rintro rfl
    exact primeResidueCover_zero_length 0

end JacobsthalBounds
