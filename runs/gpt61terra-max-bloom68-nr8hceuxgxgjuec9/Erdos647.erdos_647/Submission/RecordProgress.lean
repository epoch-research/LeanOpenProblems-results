import Submission.PrimeProgress

/-!
# Weak-record reformulation of Erdős problem 647

This file proves an exact equivalence, not either side of it.  The record
predicate below ranges over the *entire* prefix up to `2*q`; it cannot be
replaced by an unchecked finite list of offsets.  In particular, none of
these theorems proves or disproves the existence of a witness above 24.
-/

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

namespace Erdos647RecordProgress

/-- The number `2*q` weakly records `m + σ 0 m` over its whole prefix.  When
`q > 11` is prime, its own value is `2*q+4` (see `semiprime_tau_four`). -/
def WeakSemiprimeRecord (q : ℕ) : Prop :=
  ∀ m : ℕ, m ≤ 2*q → m + σ 0 m ≤ 2*q+4

/-- The number of divisors of a prime is two. -/
theorem tau_prime (p : ℕ) (hp : p.Prime) : σ 0 p = 2 := by
  simpa using (sigma_zero_apply_prime_pow (p := p) (i := 1) hp)

/-- An odd prime times two has exactly four divisors. -/
theorem semiprime_tau_four (q : ℕ) (hq : q.Prime) (hlarge : 11 < q) :
    σ 0 (2*q) = 4 := by
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  rw [(isMultiplicative_sigma (k := 0)).map_mul_of_coprime
    (Nat.coprime_two_left.mpr hodd), tau_prime 2 Nat.prime_two, tau_prime q hq]
  norm_num

/-- The record plus primality of `2*q+1` implies the full bound at `2*q+2`.
The primality of `q` is not needed for this implication. -/
theorem record_and_safe_prime_implies_good (q : ℕ) (hsg : (2*q+1).Prime)
    (hr : WeakSemiprimeRecord q) :
    (⨆ m : Fin (2*q+2), (m : ℕ) + σ 0 m) ≤ (2*q+2)+2 := by
  apply (Erdos647Research.sup_iff _).mpr
  intro m hm
  by_cases h : m ≤ 2*q
  · have hh := hr m h
    omega
  · have heq : m = 2*q+1 := by omega
    rw [heq, tau_prime _ hsg]
    omega

/-- Pointwise characterization of every possible witness above 24. -/
theorem good_iff_sophie_weak_record (n : ℕ) (hn : 24 < n) :
    ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n+2) ↔
      ∃ q > 11, n = 2*q+2 ∧ q.Prime ∧ (2*q+1).Prime ∧ WeakSemiprimeRecord q := by
  constructor
  · intro hw
    have heven := Nat.even_iff.mp (Erdos647Research.witness_even n hn hw)
    have hp1 := Erdos647PrimeConsequence.witness_predecessor_prime n hn hw
    have hp2 : ((n-2)/2).Prime :=
      (Erdos647PrimeConsequence.witness_six_primes n hn hw).2.1
    let q := (n-2)/2
    have hnq : n = 2*q+2 := by dsimp [q]; omega
    refine ⟨q, by omega, hnq, ?_, ?_, ?_⟩
    · simpa only [q] using hp2
    · have heq : n-1 = 2*q+1 := by omega
      rw [← heq]
      exact hp1
    · intro m hm
      have hh := (Erdos647Research.sup_iff n).mp hw m (by omega)
      omega
  · rintro ⟨q, _, heq, _, hsg, hr⟩
    rw [heq]
    exact record_and_safe_prime_implies_good q hsg hr

/-- The original existential claim is equivalent to the existence of a
Sophie-Germain prime `q > 11` whose `2*q` is a weak record.  This is an
equivalence only and supplies no such `q`. -/
theorem exists_witness_iff_prime_weak_record :
    (∃ n > 24, (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n+2) ↔
      ∃ q > 11, q.Prime ∧ (2*q+1).Prime ∧ WeakSemiprimeRecord q := by
  constructor
  · rintro ⟨n, hn, hw⟩
    obtain ⟨q, hqbig, _, hq, hsg, hr⟩ :=
      (good_iff_sophie_weak_record n hn).mp hw
    exact ⟨q, hqbig, hq, hsg, hr⟩
  · rintro ⟨q, hqbig, _, hsg, hr⟩
    exact ⟨2*q+2, by omega, record_and_safe_prime_implies_good q hsg hr⟩

/-- Every such record is in the forced congruence class and size range. -/
theorem record_necessary_congruence_and_size (q : ℕ) (hbig : 11 < q)
    (hsg : (2*q+1).Prime) (hr : WeakSemiprimeRecord q) :
    180180 ∣ q+1 ∧ 1801799 ≤ q := by
  have hw := record_and_safe_prime_implies_good q hsg hr
  have h24 : 24 < 2*q+2 := by omega
  have hM := Erdos647More.witness_360360_dvd (2*q+2) h24 hw
  have heq : 2*q+2 = 2*(q+1) := by omega
  rw [heq] at hM
  have hdiv : 180180 ∣ q+1 :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (by simpa using hM)
  have hlower := Erdos647PrimeConsequence.witness_atleast_3603600 (2*q+2) h24 hw
  exact ⟨hdiv, by omega⟩

/-- For a prime `q > 11`, failure of the weak-record condition means there
is a *strictly earlier* value exceeding the height at `2*q`. -/
theorem not_record_iff_larger_predecessor (q : ℕ) (hq : q.Prime) (hbig : 11 < q) :
    ¬ WeakSemiprimeRecord q ↔ ∃ m < 2*q, 2*q+4 < m + σ 0 m := by
  constructor
  · intro hnot
    have hex : ∃ m : ℕ, m ≤ 2*q ∧ 2*q+4 < m + σ 0 m := by
      by_contra hnone
      apply hnot
      intro m hm
      by_contra hbad
      exact hnone ⟨m, hm, by omega⟩
    obtain ⟨m, hm, hbad⟩ := hex
    have hne : m ≠ 2*q := by
      intro heq
      rw [heq, semiprime_tau_four q hq hbig] at hbad
      omega
    exact ⟨m, by omega, hbad⟩
  · rintro ⟨m, hm, hbad⟩ hr
    have hbound := hr m (by omega)
    omega

/-- Exact negated formulation.  This equivalence does not establish the
left- or right-hand side. -/
theorem no_witness_iff_sophie_has_larger_predecessor :
    (¬ ∃ n > 24, (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n+2) ↔
      ∀ q > 11, q.Prime → (2*q+1).Prime →
        ∃ m < 2*q, 2*q+4 < m + σ 0 m := by
  rw [exists_witness_iff_prime_weak_record]
  constructor
  · intro h q hbig hq hsg
    apply (not_record_iff_larger_predecessor q hq hbig).mp
    intro hr
    exact h ⟨q, hbig, hq, hsg, hr⟩
  · intro h ⟨q, hbig, hq, hsg, hr⟩
    have hnot := (not_record_iff_larger_predecessor q hq hbig).mpr (h q hbig hq hsg)
    exact hnot hr

/-- The same precise disproof target can be restricted to the forced residue
class and lower range.  This result does not prove that the target holds. -/
theorem no_witness_iff_restricted_sophie_predecessor :
    (¬ ∃ n > 24, (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n+2) ↔
      ∀ q > 11, q.Prime → (2*q+1).Prime → 180180 ∣ q+1 → 1801799 ≤ q →
        ∃ m < 2*q, 2*q+4 < m + σ 0 m := by
  rw [no_witness_iff_sophie_has_larger_predecessor]
  constructor
  · intro h q hbig hq hsg _ _
    exact h q hbig hq hsg
  · intro h q hbig hq hsg
    apply (not_record_iff_larger_predecessor q hq hbig).mp
    intro hr
    have ⟨hmod, hlarge⟩ := record_necessary_congruence_and_size q hbig hsg hr
    obtain ⟨m, hm, hbad⟩ := h q hbig hq hsg hmod hlarge
    have hbound := hr m (by omega)
    omega

end Erdos647RecordProgress
