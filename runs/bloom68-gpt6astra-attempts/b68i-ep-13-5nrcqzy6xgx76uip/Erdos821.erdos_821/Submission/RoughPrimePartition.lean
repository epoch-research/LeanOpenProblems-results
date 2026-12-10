import Submission.RoughPrimeCover

/-!
# Exact largest-prime-factor partition of rough primes

For `2 ≤ y` and `X ≤ A * y`, each rough prime `p ≤ X` is represented exactly
once as `a * q + 1`, with even `a ∈ [1,A]`, `y < q`, and `q` the largest
prime factor of `p - 1`. The condition on the cofactor is that every prime
divisor of `a` is at most `q`; it allows `q ∣ a` (no coprimality condition).
The endpoint `(X - 1) / a` ensures the actual bound `a * q + 1 ≤ X`.

`card_roughPrimes_eq_sum` counts these pairs without overcounting.
`largestPairs_subset_primePairs` recovers the older unconditioned majorant.
Improving that majorant using this partition requires bounds on the
*conditioned* pairs, not merely the existing ordinary prime-pair sieve bounds.
This is a finite identity, not a solution of the original Erdős problem 821.
-/

set_option autoImplicit false

namespace Erdos821.RoughPrimePartition

open Finset PrimePairCertificate RoughPrimeCover

/-- Largest-factor pairs with the exact endpoint. Repeated largest factors in
`a * q` are permitted: the cofactor condition is non-strict. -/
noncomputable def largestPairs (X y a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 ((X - 1) / a)).filter fun q =>
    Nat.Prime q ∧ Nat.Prime (a * q + 1) ∧ y < q ∧
      ∀ r, Nat.Prime r → r ∣ a → r ≤ q

/-- The count source is precisely the cardinality of `largestPairs`. -/
noncomputable def largestPairCount (X y a : ℕ) : ℕ := (largestPairs X y a).card

@[simp] theorem mem_largestPairs {X y a q : ℕ} :
    q ∈ largestPairs X y a ↔
      1 ≤ q ∧ q ≤ (X - 1) / a ∧ Nat.Prime q ∧ Nat.Prime (a * q + 1) ∧
        y < q ∧ ∀ r, Nat.Prime r → r ∣ a → r ≤ q := by
  classical
  simp [largestPairs, and_assoc]

/-- Prime divisibility of a product turns the cofactor condition into the
largest-prime-factor condition on the entire product. -/
theorem prime_le_of_dvd_mul {a q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (hmax : ∀ s, Nat.Prime s → s ∣ a → s ≤ q) (hd : r ∣ a * q) : r ≤ q := by
  rcases hr.dvd_mul.mp hd with ha | hqdiv
  · exact hmax r hr ha
  · exact Nat.le_of_dvd hq.pos hqdiv

/-- Two largest-factor representations of the same predecessor coincide.
This uses prime-product divisibility, and does not assume squarefreeness. -/
theorem largest_factor_unique {a b q r : ℕ} (hq : Nat.Prime q) (hr : Nat.Prime r)
    (ha : ∀ s, Nat.Prime s → s ∣ a → s ≤ q)
    (hb : ∀ s, Nat.Prime s → s ∣ b → s ≤ r)
    (h : a * q + 1 = b * r + 1) : a = b ∧ q = r := by
  have he : a * q = b * r := Nat.add_right_cancel h
  have hqr : q ≤ r := prime_le_of_dvd_mul hr hq hb (he ▸ Nat.dvd_mul_left q a)
  have hrq : r ≤ q := prime_le_of_dvd_mul hq hr ha (he.symm ▸ Nat.dvd_mul_left r b)
  have hqeq : q = r := le_antisymm hqr hrq
  subst r
  exact ⟨Nat.eq_of_mul_eq_mul_right hq.pos he, rfl⟩

/-- The interval endpoint really implies `p ≤ X`, including truncated
subtraction at `X = 0`. Positivity excludes the zero-cofactor degeneracy. -/
theorem largestPairs_value_le {X y a q : ℕ} (ha : 0 < a)
    (h : q ∈ largestPairs X y a) : a * q + 1 ≤ X := by
  obtain ⟨_, hqX, hq, _⟩ := mem_largestPairs.mp h
  have hmul : a * q ≤ X - 1 := by
    simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le ha).mp hqX
  have hpos : 0 < a * q := Nat.mul_pos ha hq.pos
  omega

/-- Every counted pair supplies a rough prime, not just a prime at most `X+1`. -/
theorem largestPairs_mem_roughPrimes {X y a q : ℕ} (ha : 0 < a)
    (h : q ∈ largestPairs X y a) : a * q + 1 ∈ roughPrimes X y := by
  obtain ⟨_, _, hq, hp, hyq, _⟩ := mem_largestPairs.mp h
  exact mem_roughPrimes.mpr ⟨largestPairs_value_le ha h, hp, q, hq,
    by simpa only [Nat.add_sub_cancel] using Nat.dvd_mul_left q a, hyq⟩

/-- Existence is obtained by taking the maximum of `primeFactors (p - 1)`.
The quotient and parity arguments give the even positive cofactor. -/
theorem roughPrime_largest_factorization (X y A p : ℕ) (hy : 2 ≤ y)
    (hX : X ≤ A * y) (hp : p ∈ roughPrimes X y) :
    ∃ a q : ℕ, Even a ∧ 2 ≤ a ∧ a ≤ A ∧
      a = (p - 1) / q ∧ p = a * q + 1 ∧ q ∈ largestPairs X y a := by
  obtain ⟨hpX, hprime, r, hr, hrdvd, hyr⟩ := mem_roughPrimes.mp hp
  have hn : p - 1 ≠ 0 := by have := hprime.two_le; omega
  have hrmem : r ∈ (p - 1).primeFactors := hr.mem_primeFactors hrdvd hn
  let hs : (p - 1).primeFactors.Nonempty := ⟨r, hrmem⟩
  let q := (p - 1).primeFactors.max' hs
  have hqmem : q ∈ (p - 1).primeFactors := max'_mem _ hs
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem
  have hdvd : q ∣ p - 1 := Nat.dvd_of_mem_primeFactors hqmem
  have hyq : y < q := hyr.trans_le ((p - 1).primeFactors.le_max' r hrmem)
  have hqle : q ≤ p - 1 := Nat.le_of_mem_primeFactors hqmem
  let a := (p - 1) / q
  have ha : 0 < a := Nat.div_pos hqle hq.pos
  have haq : a * q = p - 1 := Nat.div_mul_cancel hdvd
  have hpform : p = a * q + 1 := by have := hprime.two_le; omega
  have hevenprod : Even (a * q) := by
    rw [haq]
    exact hprime.even_sub_one (by omega)
  have heven : Even a := (Nat.even_mul.mp hevenprod).resolve_right (by
    intro he
    have := hq.even_iff.mp he
    omega)
  have ha2 : 2 ≤ a := by
    have ha1 : a ≠ 1 := fun h => Nat.not_even_one (h ▸ heven)
    omega
  have haA : a ≤ A := by
    apply Nat.le_of_mul_le_mul_right (c := y) _ (by omega)
    calc
      a * y ≤ a * q := Nat.mul_le_mul_left a hyq.le
      _ ≤ A * y := by omega
  have hqX : q ≤ (X - 1) / a := (Nat.le_div_iff_mul_le ha).mpr (by
    rw [Nat.mul_comm, haq]
    omega)
  have hmax : ∀ s, Nat.Prime s → s ∣ a → s ≤ q := by
    intro s hsprime hsa
    have hsdiv : s ∣ p - 1 := hsa.trans (haq ▸ Nat.dvd_mul_right a q)
    exact (p - 1).primeFactors.le_max' s (hsprime.mem_primeFactors hsdiv hn)
  exact ⟨a, q, heven, ha2, haA, rfl, hpform,
    mem_largestPairs.mpr ⟨hq.one_le, hqX, hq, hpform ▸ hprime, hyq, hmax⟩⟩

/-- The sigma count is a genuine bijection under `(a,q) ↦ a*q+1`. -/
theorem card_sigma_largestPairs (X y A : ℕ) (hy : 2 ≤ y) (hX : X ≤ A * y) :
    (((Icc 1 A).filter Even).sigma (largestPairs X y)).card =
      (roughPrimes X y).card := by
  classical
  apply card_bij (fun (v : Σ _ : ℕ, ℕ) _ => v.1 * v.2 + 1)
  · intro v hv
    obtain ⟨ha, hq⟩ := mem_sigma.mp hv
    exact largestPairs_mem_roughPrimes (by
      have := (mem_Icc.mp (mem_filter.mp ha).1).1
      omega) hq
  · rintro ⟨a, q⟩ hv ⟨b, r⟩ hw he
    have hq := mem_largestPairs.mp (mem_sigma.mp hv).2
    have hr := mem_largestPairs.mp (mem_sigma.mp hw).2
    obtain ⟨hab, hqr⟩ := largest_factor_unique hq.2.2.1 hr.2.2.1
      hq.2.2.2.2.2 hr.2.2.2.2.2 he
    exact Sigma.ext hab (heq_of_eq hqr)
  · intro p hp
    obtain ⟨a, q, heven, ha2, haA, _, hpform, hq⟩ :=
      roughPrime_largest_factorization X y A p hy hX hp
    refine ⟨⟨a, q⟩, mem_sigma.mpr ⟨?_, hq⟩, hpform.symm⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans ha2, haA⟩, heven⟩

/-- Exact partition identity, with no divisor multiplicity or endpoint error. -/
theorem card_roughPrimes_eq_sum (X y A : ℕ) (hy : 2 ≤ y) (hX : X ≤ A * y) :
    (roughPrimes X y).card =
      ∑ a ∈ (Icc 1 A).filter Even, (largestPairs X y a).card := by
  rw [← card_sigma_largestPairs X y A hy hX, card_sigma]

/-- Named-count version of the same identity. -/
theorem card_roughPrimes_eq_sum_largestPairCount (X y A : ℕ)
    (hy : 2 ≤ y) (hX : X ≤ A * y) :
    (roughPrimes X y).card =
      ∑ a ∈ (Icc 1 A).filter Even, largestPairCount X y a :=
  card_roughPrimes_eq_sum X y A hy hX

/-- Forgetting the largest-factor and roughness conditions, and enlarging the
endpoint, gives the pairs counted by the old cover. -/
theorem largestPairs_subset_primePairs (X y a : ℕ) :
    largestPairs X y a ⊆ primePairs a (X / a) := by
  intro q hq
  obtain ⟨hq1, hqX, hprime, hp, _⟩ := mem_largestPairs.mp hq
  exact mem_filter.mpr ⟨mem_Icc.mpr
    ⟨hq1, hqX.trans (Nat.div_le_div_right (Nat.sub_le X 1))⟩, hprime, hp⟩

/-- Termwise comparison with the old count; it alone is not an improved sieve. -/
theorem largestPairCount_le_primePairCount (X y a : ℕ) :
    largestPairCount X y a ≤ primePairCount a (X / a) :=
  card_le_card (largestPairs_subset_primePairs X y a)

/-- Recovery of the old upper bound, now through the exact partition. -/
theorem card_roughPrimes_le_sum_primePairCount (X y A : ℕ)
    (hy : 2 ≤ y) (hX : X ≤ A * y) :
    (roughPrimes X y).card ≤
      ∑ a ∈ (Icc 1 A).filter Even, primePairCount a (X / a) := by
  rw [card_roughPrimes_eq_sum_largestPairCount X y A hy hX]
  exact sum_le_sum fun a _ => largestPairCount_le_primePairCount X y a

/-- Prime counting splits exactly into smooth primes and conditioned pairs. -/
theorem primeCounting_eq_smooth_add_sum (X y A : ℕ) (hy : 2 ≤ y)
    (hX : X ≤ A * y) :
    Nat.primeCounting X = (smoothPrimes X y).card +
      ∑ a ∈ (Icc 1 A).filter Even, largestPairCount X y a := by
  rw [← card_roughPrimes_eq_sum_largestPairCount X y A hy hX]
  exact (card_smoothPrimes_add_card_roughPrimes X y).symm

/-- To exploit the partition, upper-bound the *conditioned* pair counts.
Using ordinary `primePairCount` upper bounds here just recovers the old bound. -/
theorem le_card_smoothPrimes_of_largestPair_bounds (X y A K : ℕ) (U : ℕ → ℝ)
    (hy : 2 ≤ y) (hX : X ≤ A * y)
    (hU : ∀ a ∈ (Icc 1 A).filter Even, (largestPairCount X y a : ℝ) ≤ U a)
    (hK : (K : ℝ) + (∑ a ∈ (Icc 1 A).filter Even, U a) ≤ Nat.primeCounting X) :
    K ≤ (smoothPrimes X y).card := by
  have he : (Nat.primeCounting X : ℝ) = (smoothPrimes X y).card +
      ∑ a ∈ (Icc 1 A).filter Even, (largestPairCount X y a : ℝ) := by
    exact_mod_cast primeCounting_eq_smooth_add_sum X y A hy hX
  have hsum := sum_le_sum hU
  exact_mod_cast (show (K : ℝ) ≤ (smoothPrimes X y).card by linarith)

end Erdos821.RoughPrimePartition
