import Submission.Elementary
import Submission.Necessary

/-!
# An infinite family of even non-totients

For a prime `q > 3` with `q ≡ 1 mod 3`, the fiber over `2 * q` is empty.
Indeed, the predecessor of any prime factor of a putative preimage divides
`2 * q`, and the only possible prime factors of the preimage are 2 and 3.
Euler's product formula then shows that the prime `q` cannot divide the
corresponding totient. Dirichlet's theorem gives infinitely many such `q`.

The fiber is proved empty explicitly, so the zero count is not an artifact of
`Set.ncard` assigning zero to infinite sets. This module does not import the
problem specification or use either of its admitted statements. The result
is a restricted zero-fiber family, not a solution of Erdős Problem 821.
-/

namespace Erdos821.NonTotients

open Finset

/-- A divisor of twice a prime is one of the four evident possibilities. -/
theorem divisor_two_mul_prime {q d : ℕ} (hq : q.Prime) (hd : d ∣ 2 * q) :
    d = 1 ∨ d = 2 ∨ d = q ∨ d = 2 * q := by
  obtain ⟨a, b, ha, hb, h⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have ha' : a = 1 ∨ a = 2 := (Nat.dvd_prime Nat.prime_two).mp ha
  have hb' : b = 1 ∨ b = q := (Nat.dvd_prime hq).mp hb
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp_all

/-- The only prime predecessors dividing `2q` are 1 and 2: the two other
possibilities give an even number larger than 2, or a multiple of 3 larger
than 3. -/
theorem prime_with_predecessor_dvd {q p : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqmod : q ≡ 1 [MOD 3]) (hp : p.Prime) (hpred : p - 1 ∣ 2 * q) :
    p = 2 ∨ p = 3 := by
  have hp2 := hp.two_le
  have hqodd : Odd q := hq.odd_iff.mpr (by omega)
  have heven : 2 ∣ q + 1 := by
    obtain ⟨k, hk⟩ := hqodd
    exact ⟨k + 1, by omega⟩
  have hqmod' : q % 3 = 1 := by simpa [Nat.ModEq] using hqmod
  have hthree : 3 ∣ 2 * q + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  rcases divisor_two_mul_prime hq hpred with h | h | h | h
  · left; omega
  · right; omega
  · have hform : p = q + 1 := by omega
    have h2p : 2 ∣ p := by rw [hform]; exact heven
    have := (Nat.dvd_prime hp).mp h2p
    omega
  · have hform : p = 2 * q + 1 := by omega
    have h3p : 3 ∣ p := by rw [hform]; exact hthree
    have := (Nat.dvd_prime hp).mp h3p
    omega

/-- Euler's product formula: a prime dividing `φ(m)` divides `m` or divides
`p - 1` for some prime factor `p` of `m`. -/
theorem prime_dvd_totient_or_predecessor {m q : ℕ} (hq : q.Prime)
    (h : q ∣ Nat.totient m) :
    q ∣ m ∨ ∃ p ∈ m.primeFactors, q ∣ p - 1 := by
  rw [Nat.totient_eq_div_primeFactors_mul] at h
  rcases hq.dvd_mul.mp h with hquot | hprod
  · exact Or.inl (hquot.trans (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd m)))
  · exact Or.inr ((hq.prime.dvd_finsetProd_iff (fun p : ℕ => p - 1)).mp hprod)

/-- No natural number has totient twice a prime `q > 3` congruent to 1 mod 3. -/
theorem not_totient_two_mul_prime {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqmod : q ≡ 1 [MOD 3]) (m : ℕ) : Nat.totient m ≠ 2 * q := by
  intro hm
  have hsupp : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 := by
    intro p hp hpm
    exact prime_with_predecessor_dvd hq hq3 hqmod hp
      (Erdos821Necessary.prime_predecessor_dvd_fibre hm hp hpm)
  have hqphi : q ∣ Nat.totient m := by rw [hm]; exact dvd_mul_left q 2
  rcases prime_dvd_totient_or_predecessor hq hqphi with hqm | ⟨p, hpm, hqp⟩
  · have := hsupp q hq hqm
    omega
  · have hp := Nat.prime_of_mem_primeFactors hpm
    have hpm' := Nat.dvd_of_mem_primeFactors hpm
    rcases hsupp p hp hpm' with rfl | rfl
    · simp at hqp
      omega
    · have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) (by simpa using hqp)
      omega

/-- The fiber is genuinely empty. -/
theorem totient_fiber_two_mul_prime_empty {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqmod : q ≡ 1 [MOD 3]) :
    {m : ℕ | Nat.totient m = 2 * q} = ∅ := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact not_totient_two_mul_prime hq hq3 hqmod m

/-- Finiteness of every totient fiber makes a zero count equivalent to actual
emptiness, rather than to the infinite-set convention for `Set.ncard`. -/
theorem fiberCount_eq_zero_iff_empty (n : ℕ) :
    fiberCount n = 0 ↔ {m : ℕ | Nat.totient m = n} = ∅ := by
  change {m : ℕ | Nat.totient m = n}.ncard = 0 ↔ _
  exact Set.ncard_eq_zero (totient_fiber_finite n)

/-- Consequently the local count, definitionally equal to the specified `g`,
is zero. -/
theorem fiberCount_two_mul_prime_eq_zero {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hqmod : q ≡ 1 [MOD 3]) : fiberCount (2 * q) = 0 := by
  unfold fiberCount
  rw [totient_fiber_two_mul_prime_empty hq hq3 hqmod]
  exact Set.ncard_empty ℕ

/-- The explicit family of even non-totients produced by the prime parameter. -/
def primeFamily : Set ℕ :=
  {n | ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ≡ 1 [MOD 3] ∧ n = 2 * q}

/-- The search for a larger qualifying prime terminates, by Dirichlet. -/
theorem exists_large_prime_one_mod_three (B : ℕ) :
    ∃ q : ℕ, max B 3 < q ∧ q.Prime ∧ q ≡ 1 [MOD 3] :=
  Nat.forall_exists_prime_gt_and_modEq (max B 3) (q := 3) (a := 1)
    (by norm_num) (by norm_num)

/-- The least prime greater than `B` and 3, congruent to 1 mod 3.
This definition is executable: it searches a decidable predicate, with
termination certified by Dirichlet's theorem. -/
def nextPrime (B : ℕ) : ℕ := Nat.find (exists_large_prime_one_mod_three B)

theorem nextPrime_spec (B : ℕ) :
    max B 3 < nextPrime B ∧ (nextPrime B).Prime ∧ nextPrime B ≡ 1 [MOD 3] :=
  Nat.find_spec (exists_large_prime_one_mod_three B)

/-- `nextPrime` really is the least such prime. -/
theorem nextPrime_le {B q : ℕ} (hB : B < q) (h3 : 3 < q)
    (hq : q.Prime) (hmod : q ≡ 1 [MOD 3]) : nextPrime B ≤ q :=
  Nat.find_min' (exists_large_prime_one_mod_three B) ⟨max_lt hB h3, hq, hmod⟩

theorem nextPrime_conditions (B : ℕ) :
    (nextPrime B).Prime ∧ 3 < nextPrime B ∧ nextPrime B ≡ 1 [MOD 3] := by
  have h := nextPrime_spec B
  exact ⟨h.2.1, (le_max_right B 3).trans_lt h.1, h.2.2⟩

/-- The increasing, executable sequence of primes 1 mod 3 greater than 3. -/
def primeSequence : ℕ → ℕ
  | 0 => nextPrime 0
  | k + 1 => nextPrime (primeSequence k)

theorem primeSequence_conditions (k : ℕ) :
    (primeSequence k).Prime ∧ 3 < primeSequence k ∧ primeSequence k ≡ 1 [MOD 3] := by
  cases k with
  | zero => exact nextPrime_conditions 0
  | succ k => exact nextPrime_conditions (primeSequence k)

theorem primeSequence_strictMono : StrictMono primeSequence := by
  apply strictMono_nat_of_lt_succ
  intro k
  change primeSequence k < nextPrime (primeSequence k)
  exact (le_max_left (primeSequence k) 3).trans_lt (nextPrime_spec (primeSequence k)).1

/-- A computable sequence of distinct even non-totients. -/
def nonTotientSequence (k : ℕ) : ℕ := 2 * primeSequence k

theorem nonTotientSequence_strictMono : StrictMono nonTotientSequence := by
  intro a b hab
  have h := primeSequence_strictMono hab
  dsimp [nonTotientSequence]
  omega

/-- Every member of the computable sequence has an actually empty fiber. -/
theorem nonTotientSequence_fiber_empty (k : ℕ) :
    {m : ℕ | Nat.totient m = nonTotientSequence k} = ∅ := by
  obtain ⟨hq, h3, hmod⟩ := primeSequence_conditions k
  exact totient_fiber_two_mul_prime_empty hq h3 hmod

/-- Every member of the computable sequence has local count zero. -/
theorem nonTotientSequence_fiberCount_zero (k : ℕ) :
    fiberCount (nonTotientSequence k) = 0 := by
  obtain ⟨hq, h3, hmod⟩ := primeSequence_conditions k
  exact fiberCount_two_mul_prime_eq_zero hq h3 hmod

/-- Dirichlet's theorem supplies arbitrarily large members of the family. -/
theorem primeFamily_infinite : primeFamily.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨q, hqB, hq, hqmod⟩ := exists_large_prime_one_mod_three B
  refine ⟨2 * q, ⟨q, hq, by omega, hqmod, rfl⟩, ?_⟩
  omega

/-- Every member of the exhibited prime family has an empty fiber. -/
theorem primeFamily_subset_empty_fibers :
    primeFamily ⊆ {n : ℕ | {m : ℕ | Nat.totient m = n} = ∅} := by
  rintro n ⟨q, hq, hq3, hqmod, rfl⟩
  exact totient_fiber_two_mul_prime_empty hq hq3 hqmod

/-- Infinitely many natural numbers have an empty totient fiber. -/
theorem infinite_empty_totient_fibers :
    {n : ℕ | {m : ℕ | Nat.totient m = n} = ∅}.Infinite :=
  Set.Infinite.mono primeFamily_subset_empty_fibers primeFamily_infinite

/-- Infinitely many values of the local inverse-totient count are zero. -/
theorem infinite_fiberCount_eq_zero : {n : ℕ | fiberCount n = 0}.Infinite := by
  apply Set.Infinite.mono _ primeFamily_infinite
  rintro n ⟨q, hq, hq3, hqmod, rfl⟩
  exact fiberCount_two_mul_prime_eq_zero hq hq3 hqmod

end Erdos821.NonTotients

#print axioms Erdos821.NonTotients.not_totient_two_mul_prime
#print axioms Erdos821.NonTotients.totient_fiber_two_mul_prime_empty
#print axioms Erdos821.NonTotients.fiberCount_eq_zero_iff_empty
#print axioms Erdos821.NonTotients.fiberCount_two_mul_prime_eq_zero
#print axioms Erdos821.NonTotients.nonTotientSequence_strictMono
#print axioms Erdos821.NonTotients.nonTotientSequence_fiber_empty
#print axioms Erdos821.NonTotients.primeFamily_infinite
#print axioms Erdos821.NonTotients.infinite_fiberCount_eq_zero
