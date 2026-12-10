/-
Copyright 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Covering

/-!
# An exponential bound for avoiding prime residues

One forbidden residue at each of at most `k` distinct primes can be avoided
by a natural number strictly below `2 ^ k` (the exponential Kanold bound).
This improves the factorial bound but does not prove a quadratic bound.
This file does not import `Submission.Spec` or use its conjectural statements.

The algebraic core is a zero-prefix lemma for finite exponential sums.
Taking `f(n + 1) - b * f(n)` removes a summand with base `b`, so induction
works even when bases repeat or vanish. Expanding a product of `s.card`
exponential differences gives `2 ^ s.card` indexed summands.

Primitive roots of unity turn residue equalities into vanishing factors.
Consequently, for any finite family of positive moduli, one uncovered point
implies an uncovered point below `2 ^ card`. For distinct primes, the existing
factorial theorem supplies the required uncovered point.
-/

namespace PrimeCovering

/-- A finite exponential sum vanishing for as many initial terms as there are
summands vanishes everywhere. Bases need not be distinct or nonzero. -/
theorem exponential_sum_eq_zero_of_prefix
    {ι R : Type*} [CommRing R] (s : Finset ι) (a b : ι → R)
    (h : ∀ n : ℕ, n < s.card → ∑ j ∈ s, a j * b j ^ n = 0) :
    ∀ n : ℕ, ∑ j ∈ s, a j * b j ^ n = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert x s hx ih =>
    have hdiff (n : ℕ) :
        (∑ j ∈ insert x s, a j * b j ^ (n + 1)) -
          b x * (∑ j ∈ insert x s, a j * b j ^ n) =
        ∑ j ∈ s, (a j * (b j - b x)) * b j ^ n := by
      rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add]
      have ht : a x * b x ^ (n + 1) = b x * (a x * b x ^ n) := by
        rw [pow_succ]
        ring
      rw [ht]
      rw [add_sub_add_left_eq_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      ring
    have hg : ∀ n : ℕ, ∑ j ∈ s, (a j * (b j - b x)) * b j ^ n = 0 := by
      apply ih
      intro n hn
      rw [← hdiff, h (n + 1) (by simp only [Finset.card_insert_of_notMem hx]; omega),
        h n (by simp only [Finset.card_insert_of_notMem hx]; omega)]
      simp
    intro n
    induction n with
    | zero => exact h 0 (by simp only [Finset.card_insert_of_notMem hx]; omega)
    | succ n hn =>
      have hd := hdiff n
      rw [hg, hn, mul_zero, sub_zero] at hd
      exact hd

/-- The powerset expansion has exactly `2 ^ s.card` indexed summands. -/
theorem prod_pow_sub_eq_sum
    {ι R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (b c : ι → R) (n : ℕ) :
    (∏ j ∈ s, (b j ^ n - c j)) =
      ∑ t ∈ s.powerset, (∏ j ∈ s \ t, -c j) * (∏ j ∈ t, b j) ^ n := by
  simp only [sub_eq_add_neg, Finset.prod_add, Finset.prod_pow, mul_comm]

/-- A product of `s.card` exponential differences cannot have a zero prefix
of length `2 ^ s.card` unless it is identically zero. -/
theorem prod_pow_sub_eq_zero_of_prefix
    {ι R : Type*} [CommRing R] (s : Finset ι) (b c : ι → R)
    (h : ∀ n : ℕ, n < 2 ^ s.card → ∏ j ∈ s, (b j ^ n - c j) = 0) :
    ∀ n : ℕ, ∏ j ∈ s, (b j ^ n - c j) = 0 := by
  classical
  simp_rw [prod_pow_sub_eq_sum] at h ⊢
  apply exponential_sum_eq_zero_of_prefix s.powerset
  simpa only [Finset.card_powerset] using h

/-- Equality of powers of a primitive root detects equality of residues. -/
theorem primitiveRoot_pow_eq_iff
    {M : Type*} [CommMonoid M] {m : ℕ} [NeZero m] {z : M}
    (hz : IsPrimitiveRoot z m) (n : ℕ) (r : ZMod m) :
    z ^ n = z ^ r.val ↔ (n : ZMod m) = r := by
  rw [(hz.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq, ← hz.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff n r.val m, ZMod.natCast_zmod_val]

/-- For any finite family of positive moduli with one forbidden residue per
modulus, if an avoiding natural number exists, there is one below `2 ^ card`.
Neither primality nor pairwise coprimality is assumed here. -/
theorem exists_lt_two_pow_avoiding_of_exists
    {ι : Type*} [Fintype ι] (m : ι → ℕ) (hm : ∀ j, 0 < m j)
    (r : (j : ι) → ZMod (m j))
    (havoid : ∃ n : ℕ, ∀ j, (n : ZMod (m j)) ≠ r j) :
    ∃ i : ℕ, i < 2 ^ Fintype.card ι ∧ ∀ j, (i : ZMod (m j)) ≠ r j := by
  classical
  have hroots : ∀ j, ∃ z : ℂ, IsPrimitiveRoot z (m j) := by
    intro j
    let : NeZero (m j) := ⟨(hm j).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (m j)
  choose z hz using hroots
  have hfactor (n : ℕ) (j : ι) :
      z j ^ n - z j ^ (r j).val = 0 ↔ (n : ZMod (m j)) = r j := by
    let : NeZero (m j) := ⟨(hm j).ne'⟩
    rw [sub_eq_zero, primitiveRoot_pow_eq_iff (hz j)]
  by_contra! h
  have hprefix : ∀ n : ℕ, n < 2 ^ (Finset.univ : Finset ι).card →
      ∏ j ∈ (Finset.univ : Finset ι), (z j ^ n - z j ^ (r j).val) = 0 := by
    intro n hn
    obtain ⟨j, hj⟩ := h n (by simpa only [Finset.card_univ] using hn)
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hfactor n j).mpr hj)
  obtain ⟨n, hn⟩ := havoid
  have hzero := prod_pow_sub_eq_zero_of_prefix Finset.univ z
    (fun j => z j ^ (r j).val) hprefix n
  have hnonzero : ∏ j ∈ (Finset.univ : Finset ι), (z j ^ n - z j ^ (r j).val) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj heq
    exact hn j ((hfactor n j).mp heq)
  exact hnonzero hzero

/-- One arbitrary forbidden residue for each of at most `k` distinct primes
can be avoided by a natural number strictly below `2 ^ k`. -/
theorem exists_lt_two_pow_avoiding
    (k : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : S.card ≤ k) (r : (p : S) → ZMod (p : ℕ)) :
    ∃ i : ℕ, i < 2 ^ k ∧ ∀ p : S, (i : ZMod (p : ℕ)) ≠ r p := by
  obtain ⟨n, _, hn⟩ := exists_lt_factorial_avoiding k S hprime hcard r
  obtain ⟨i, hi, hgood⟩ := exists_lt_two_pow_avoiding_of_exists
    (fun p : S => (p : ℕ)) (fun p => (hprime p p.property).pos) r ⟨n, hn⟩
  refine ⟨i, hi.trans_le ?_, hgood⟩
  simpa only [Fintype.card_coe] using
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hcard)

/-- The exponential avoidance bound with residues indexed by all naturals.
Only the residues at primes in `S` matter. -/
theorem exists_lt_two_pow_residues
    (k : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : S.card ≤ k) (r : (p : ℕ) → ZMod p) :
    ∃ i : ℕ, i < 2 ^ k ∧ ∀ p ∈ S, (i : ZMod p) ≠ r p := by
  obtain ⟨i, hi, hgood⟩ := exists_lt_two_pow_avoiding k S hprime hcard (fun p => r p)
  exact ⟨i, hi, fun p hp => hgood ⟨p, hp⟩⟩

/-- Nonconstant affine maps over at most `k` distinct prime fields are
simultaneously nonzero at some natural number strictly below `2 ^ k`. -/
theorem exists_lt_two_pow_affine
    (k : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : S.card ≤ k) (a b : (p : ℕ) → ZMod p)
    (hb : ∀ p ∈ S, b p ≠ 0) :
    ∃ i : ℕ, i < 2 ^ k ∧ ∀ p ∈ S, a p + b p * (i : ZMod p) ≠ 0 := by
  obtain ⟨i, hi, hgood⟩ := exists_lt_two_pow_avoiding k S hprime hcard
    (fun p =>
      let : Fact (Nat.Prime (p : ℕ)) := ⟨hprime p p.property⟩;
      -a p / b p)
  refine ⟨i, hi, ?_⟩
  intro p hp hzero
  let : Fact (Nat.Prime p) := ⟨hprime p hp⟩
  apply hgood ⟨p, hp⟩
  change (i : ZMod p) = -a p / b p
  apply (eq_div_iff (hb p hp)).mpr
  apply eq_neg_iff_add_eq_zero.mpr
  simpa only [mul_comm, add_comm] using hzero

/-- Integer affine form of the exponential bound: if no prime in `S` divides
`b`, some `a + b * i` with `i < 2 ^ k` is divisible by none of those primes. -/
theorem exists_lt_two_pow_not_dvd
    (k : ℕ) (S : Finset ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcard : S.card ≤ k) (a b : ℤ) (hb : ∀ p ∈ S, ¬ (p : ℤ) ∣ b) :
    ∃ i : ℕ, i < 2 ^ k ∧ ∀ p ∈ S, ¬ (p : ℤ) ∣ a + b * (i : ℤ) := by
  have hb' : ∀ p ∈ S, (b : ZMod p) ≠ 0 := by
    intro p hp
    simpa only [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] using hb p hp
  obtain ⟨i, hi, hgood⟩ := exists_lt_two_pow_affine k S hprime hcard
    (fun p => (a : ZMod p)) (fun p => (b : ZMod p)) hb'
  refine ⟨i, hi, ?_⟩
  intro p hp
  simpa only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul,
    Int.cast_natCast] using hgood p hp

/-- Every interval of `2 ^ k` consecutive integers contains a number coprime
to any positive `n` having at most `k` distinct prime factors. This is the
exponential Kanold bound, stated without the conjecture's target definitions. -/
theorem exists_lt_two_pow_coprime
    (k n : ℕ) (hn : 0 < n) (hcard : n.primeFactors.card ≤ k) (a : ℤ) :
    ∃ i : ℕ, i < 2 ^ k ∧ (a + i).natAbs.Coprime n := by
  obtain ⟨i, hi, hgood⟩ := exists_lt_two_pow_not_dvd k n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard a 1 (by
      intro p hp
      simpa only [Int.natCast_dvd, Int.natAbs_one, Nat.dvd_one] using
        (Nat.prime_of_mem_primeFactors hp).ne_one)
  refine ⟨i, hi, Nat.coprime_comm.mp ?_⟩
  apply Nat.coprime_of_dvd
  intro p hp hpn hpi
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  apply hgood p hmem
  simpa only [one_mul] using Int.natCast_dvd.mpr hpi

end PrimeCovering
