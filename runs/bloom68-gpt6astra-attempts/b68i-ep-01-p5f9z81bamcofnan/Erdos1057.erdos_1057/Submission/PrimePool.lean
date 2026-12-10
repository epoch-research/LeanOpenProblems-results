import Submission.CarmichaelCriteria

/-!
# Finite prime pools for Carmichael numbers

A set of at least two distinct primes gives a Carmichael number when each prime
predecessor divides a common natural number `M`, and `M` divides the predecessor
of the product. No positivity assumption on `M` is needed for this implication.

Products distinguish subsets of a prime pool. Consequently, any finite family
of qualifying subsets with products at most a real number `x` embeds into the
exact set `{n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}` and gives a lower bound on its
`ncard`. These are finite constructions, not an infinitude or asymptotic result.
-/

open Nat

namespace Erdos1057.Auxiliary

/-- A product over a finite set of primes is squarefree. -/
lemma squarefree_prod_of_primes {s : Finset ℕ}
    (hprime : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq ↦ ?_) (fun p hp ↦ (hprime p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp
    ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq)

/-- The prime divisors of a product of distinct primes are exactly its factors. -/
lemma prime_dvd_prod_iff_mem {s : Finset ℕ} {p : ℕ}
    (hprime : ∀ q ∈ s, q.Prime) (hp : p.Prime) :
    p ∣ (∏ q ∈ s, q) ↔ p ∈ s := by
  constructor
  · intro hdiv
    have hzero : (∏ q ∈ s, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun q hq ↦ (hprime q hq).ne_zero)
    have hmem := hp.mem_primeFactors hdiv hzero
    rwa [Nat.primeFactors_prod hprime] at hmem
  · exact fun hmem ↦ Finset.dvd_prod_of_mem (fun q : ℕ ↦ q) hmem

/-- A nonempty product of primes is greater than one. -/
lemma one_lt_prod_of_primes {s : Finset ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hne : s.Nonempty) :
    1 < ∏ p ∈ s, p := by
  rw [← Nat.nonempty_primeFactors, Nat.primeFactors_prod hprime]
  exact hne

/-- A product of at least two distinct primes is not prime. -/
lemma not_prime_prod_of_primes {s : Finset ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hcard : 2 ≤ s.card) :
    ¬ Nat.Prime (∏ p ∈ s, p) := by
  intro hp
  have hcard' := congrArg Finset.card (Nat.primeFactors_prod hprime)
  rw [hp.primeFactors, Finset.card_singleton] at hcard'
  omega

/-- Finite prime-pool sufficiency via Korselt's criterion.

All members of `s` are prime, and the cardinality hypothesis supplies at least
two distinct factors. In particular, `M` is allowed to be zero. -/
theorem isCarmichael_prod_of_prime_pool {s : Finset ℕ} {M : ℕ}
    (hprime : ∀ p ∈ s, p.Prime)
    (hcard : 2 ≤ s.card)
    (hdiv : ∀ p ∈ s, p - 1 ∣ M)
    (hprod : M ∣ (∏ p ∈ s, p) - 1) :
    IsCarmichael (∏ p ∈ s, p) := by
  apply isCarmichael_iff_korselt.mpr
  refine ⟨one_lt_prod_of_primes hprime (Finset.card_pos.mp (by omega)),
    not_prime_prod_of_primes hprime hcard, squarefree_prod_of_primes hprime, ?_⟩
  intro p hp hpn
  exact (hdiv p ((prime_dvd_prod_iff_mem hprime hp).mp hpn)).trans hprod

/-- Equal products of finite sets of primes have equal sets of factors.
This includes the empty set, whose product is one. -/
theorem prime_prod_eq_iff {s t : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ s, p) = (∏ p ∈ t, p) ↔ s = t := by
  constructor
  · intro h
    have hfactors := congrArg Nat.primeFactors h
    simpa only [Nat.primeFactors_prod hs, Nat.primeFactors_prod ht] using hfactors
  · rintro rfl
    rfl

/-- The subset-product map is injective on the entire powerset of a prime pool. -/
theorem prime_subset_prod_injOn {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun s : Finset ℕ ↦ ∏ p ∈ s, p)
      (↑P.powerset : Set (Finset ℕ)) := by
  intro s hs t ht hprod
  exact (prime_prod_eq_iff
    (fun p hp ↦ hprime p (Finset.mem_powerset.mp hs hp))
    (fun p hp ↦ hprime p (Finset.mem_powerset.mp ht hp))).mp hprod

/-- The exact Carmichael counting set is finite for every real cutoff, including
negative cutoffs. This finiteness is needed when comparing natural cardinalities. -/
lemma finite_carmichael_le (x : ℝ) :
    {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  refine (Set.finite_Iio N).subset ?_
  intro n hn
  have hnN : (n : ℝ) < N := hn.2.trans_lt hN
  change n < N
  exact_mod_cast hnN

/-- A qualifying finite family of subsets embeds, by taking products, into the
exact counted set of Carmichael numbers. No positivity of `M` or `x` is assumed. -/
def primePoolFamilyEmbedding {P : Finset ℕ} {M : ℕ}
    {F : Finset (Finset ℕ)} {x : ℝ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, p - 1 ∣ M)
    (hsub : ∀ s ∈ F, s ⊆ P)
    (hcard : ∀ s ∈ F, 2 ≤ s.card)
    (hprod : ∀ s ∈ F, M ∣ (∏ p ∈ s, p) - 1)
    (hbound : ∀ s ∈ F, ((∏ p ∈ s, p : ℕ) : ℝ) ≤ x) :
    {s : Finset ℕ // s ∈ F} ↪ {n : ℕ // IsCarmichael n ∧ (n : ℝ) ≤ x} where
  toFun s := ⟨∏ p ∈ s.val, p,
    isCarmichael_prod_of_prime_pool
      (fun p hp ↦ hprime p (hsub s.val s.property hp))
      (hcard s.val s.property)
      (fun p hp ↦ hdiv p (hsub s.val s.property hp))
      (hprod s.val s.property),
    hbound s.val s.property⟩
  inj' s t h := by
    apply Subtype.ext
    exact prime_subset_prod_injOn hprime
      (Finset.mem_powerset.mpr (hsub s.val s.property))
      (Finset.mem_powerset.mpr (hsub t.val t.property))
      (congrArg Subtype.val h)

/-- Distinct qualifying subsets give distinct Carmichael numbers at most `x`,
so their number is bounded by the exact natural cardinality in the problem. -/
theorem prime_pool_family_card_le {P : Finset ℕ} {M : ℕ}
    {F : Finset (Finset ℕ)} {x : ℝ}
    (hprime : ∀ p ∈ P, p.Prime)
    (hdiv : ∀ p ∈ P, p - 1 ∣ M)
    (hsub : ∀ s ∈ F, s ⊆ P)
    (hcard : ∀ s ∈ F, 2 ≤ s.card)
    (hprod : ∀ s ∈ F, M ∣ (∏ p ∈ s, p) - 1)
    (hbound : ∀ s ∈ F, ((∏ p ∈ s, p : ℕ) : ℝ) ≤ x) :
    F.card ≤ {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard := by
  let e := primePoolFamilyEmbedding hprime hdiv hsub hcard hprod hbound
  let : Finite {n : ℕ // IsCarmichael n ∧ (n : ℝ) ≤ x} :=
    (finite_carmichael_le x).to_subtype
  calc
    F.card = Nat.card {s : Finset ℕ // s ∈ F} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Nat.card {n : ℕ // IsCarmichael n ∧ (n : ℝ) ≤ x} :=
      Nat.card_le_card_of_injective e e.injective
    _ = {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard :=
      Nat.card_coe_set_eq _

end Erdos1057.Auxiliary

