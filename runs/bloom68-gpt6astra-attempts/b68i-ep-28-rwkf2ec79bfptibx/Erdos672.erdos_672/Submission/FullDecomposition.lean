import Submission.PrimeAnchor
import Mathlib.Data.Nat.Prime.Factorial

/-!
# All-term coefficient/root transfer for a primitive AP power product

This is an auxiliary decomposition, not a nonexistence theorem. No terms are
removed. Each active prime (a prime factor of `q`) is assigned a maximal-valuation
anchor. Its entire part of `q` goes to the root at that anchor. Off-anchor
valuations go to the numerators, and their sum goes to the anchor's denominator.
Thus the rational coefficients are encoded by coprime positive integers.

The numerator and denominator constructions have no power-exponent parameter:
they depend only on the AP, the active prime set, and the anchor map. The exact
gap/factorial formulas below make this independence explicit.
-/

set_option autoImplicit false

namespace Erdos672FullDecomposition

open scoped BigOperators

/-- One maximal-valuation index for each active prime. Inactive primes impose
no conditions on the map. -/
def IsMaximalAnchorMap (n d k q : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ p ∈ q.primeFactors, c p < k ∧ ∀ i < k,
    padicValNat p (n + i * d) ≤ padicValNat p (n + c p * d)

/-- The total valuation away from the anchor of `p`. -/
def offAnchorExponent (n d k : ℕ) (c : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ i ∈ (Finset.range k).erase (c p), (n + i * d).factorization p

/-- The numerator keeps precisely the off-anchor valuations of active primes. -/
def numerator (n d q : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p ^ (if c p = i then 0 else (n + i * d).factorization p)

/-- All off-anchor valuations of a prime are collected at its anchor. -/
def denominator (n d k q : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p ^ (if c p = i then offAnchorExponent n d k c p else 0)

/-- Assign the entire `p`-part of the root `q` to the anchor of `p`. -/
def anchorRoot (q : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors, p ^ (if c p = i then q.factorization p else 0)

private theorem prime_prod_pos (q : ℕ) (e : ℕ → ℕ) :
    0 < ∏ p ∈ q.primeFactors, p ^ e p :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private theorem factorization_prime_prod (q : ℕ) (e : ℕ → ℕ) (p : ℕ) :
    (∏ t ∈ q.primeFactors, t ^ e t).factorization p =
      if p ∈ q.primeFactors then e p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun t ht =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors ht).ne_zero)]
  calc
    (∑ t ∈ q.primeFactors, (t ^ e t).factorization p) =
        ∑ t ∈ q.primeFactors, if t = p then e p else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      have htprime := Nat.prime_of_mem_primeFactors ht
      by_cases htp : t = p
      · subst t
        rw [if_pos rfl]
        exact Nat.factorization_pow_self htprime
      · simp [htprime.factorization_pow, htp, Ne.symm htp]
    _ = _ := by simp

theorem numerator_pos (n d q : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    0 < numerator n d q c i := prime_prod_pos _ _

theorem denominator_pos (n d k q : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    0 < denominator n d k q c i := prime_prod_pos _ _

theorem anchorRoot_pos (q : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    0 < anchorRoot q c i := prime_prod_pos _ _

theorem factorization_numerator (n d q : ℕ) (c : ℕ → ℕ) (i p : ℕ) :
    (numerator n d q c i).factorization p =
      if p ∈ q.primeFactors then
        if c p = i then 0 else (n + i * d).factorization p
      else 0 := by
  exact factorization_prime_prod _ _ _

theorem factorization_denominator (n d k q : ℕ) (c : ℕ → ℕ) (i p : ℕ) :
    (denominator n d k q c i).factorization p =
      if p ∈ q.primeFactors then
        if c p = i then offAnchorExponent n d k c p else 0
      else 0 := by
  exact factorization_prime_prod _ _ _

theorem factorization_anchorRoot (q : ℕ) (c : ℕ → ℕ) (i p : ℕ) :
    (anchorRoot q c i).factorization p =
      if c p = i then q.factorization p else 0 := by
  rw [anchorRoot, factorization_prime_prod]
  by_cases hp : p ∈ q.primeFactors
  · simp [hp]
  · have hz : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hp, hz]

/-- The fractions are reduced even before using any AP hypotheses. -/
theorem numerator_coprime_denominator (n d k q : ℕ) (c : ℕ → ℕ) (i : ℕ) :
    Nat.Coprime (numerator n d q c i) (denominator n d k q c i) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpC
  have ha := hp.factorization_pos_of_dvd (numerator_pos n d q c i).ne' hpa
  have hC := hp.factorization_pos_of_dvd (denominator_pos n d k q c i).ne' hpC
  by_cases hi : c p = i
  · simp [factorization_numerator, hi] at ha
  · simp [factorization_denominator, hi] at hC

/-- Each active prime is assigned to only one root. -/
theorem anchorRoot_coprime (q : ℕ) (c : ℕ → ℕ) {i j : ℕ} (hij : i ≠ j) :
    Nat.Coprime (anchorRoot q c i) (anchorRoot q c j) := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hi := hp.factorization_pos_of_dvd (anchorRoot_pos q c i).ne' hpi
  have hj := hp.factorization_pos_of_dvd (anchorRoot_pos q c j).ne' hpj
  have hci : c p = i := by
    by_contra h
    simp [factorization_anchorRoot, h] at hi
  have hcj : c p = j := by
    by_contra h
    simp [factorization_anchorRoot, h] at hj
  exact hij (hci.symm.trans hcj)

/-- Each active prime is assigned to only one denominator. -/
theorem denominator_coprime (n d k q : ℕ) (c : ℕ → ℕ) {i j : ℕ} (hij : i ≠ j) :
    Nat.Coprime (denominator n d k q c i) (denominator n d k q c j) := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hi := hp.factorization_pos_of_dvd (denominator_pos n d k q c i).ne' hpi
  have hj := hp.factorization_pos_of_dvd (denominator_pos n d k q c j).ne' hpj
  have hci : c p = i := by
    by_contra h
    simp [factorization_denominator, h] at hi
  have hcj : c p = j := by
    by_contra h
    simp [factorization_denominator, h] at hj
  exact hij (hci.symm.trans hcj)

private theorem sum_off_anchor (k c : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range k, if c = i then 0 else f i) =
      ∑ i ∈ (Finset.range k).erase c, f i := by
  rw [← Finset.sum_erase (Finset.range k)
    (f := fun i => if c = i then 0 else f i) (a := c) (if_pos rfl)]
  apply Finset.sum_congr rfl
  intro i hi
  exact if_neg (Ne.symm (Finset.mem_erase.mp hi).1)

/-- The numerator product has exactly the off-anchor exponent at every active prime. -/
theorem factorization_prod_numerator (n d k q : ℕ) (c : ℕ → ℕ) (p : ℕ) :
    (∏ i ∈ Finset.range k, numerator n d q c i).factorization p =
      if p ∈ q.primeFactors then offAnchorExponent n d k c p else 0 := by
  rw [Nat.factorization_prod_apply (fun i _ => (numerator_pos n d q c i).ne')]
  by_cases hp : p ∈ q.primeFactors
  · simp only [factorization_numerator, if_pos hp]
    exact sum_off_anchor _ _ _
  · simp [factorization_numerator, hp]

/-- The denominator product has the same exponent budget. -/
theorem factorization_prod_denominator {n d k q : ℕ} {c : ℕ → ℕ}
    (hc : IsMaximalAnchorMap n d k q c) (p : ℕ) :
    (∏ i ∈ Finset.range k, denominator n d k q c i).factorization p =
      if p ∈ q.primeFactors then offAnchorExponent n d k c p else 0 := by
  rw [Nat.factorization_prod_apply (fun i _ => (denominator_pos n d k q c i).ne')]
  by_cases hp : p ∈ q.primeFactors
  · simp [factorization_denominator, hp, Finset.mem_range, (hc p hp).1]
  · simp [factorization_denominator, hp]

/-- No prime contribution is lost: numerator and denominator products coincide. -/
theorem prod_numerator_eq_prod_denominator {n d k q : ℕ} {c : ℕ → ℕ}
    (hc : IsMaximalAnchorMap n d k q c) :
    (∏ i ∈ Finset.range k, numerator n d q c i) =
      ∏ i ∈ Finset.range k, denominator n d k q c i := by
  apply Nat.eq_of_factorization_eq
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (numerator_pos n d q c i).ne'))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (denominator_pos n d k q c i).ne'))
  intro p
  rw [factorization_prod_numerator, factorization_prod_denominator hc]

/-- Every prime-power factor of `q`, including the small ones, is retained. -/
theorem prod_anchorRoot {n d k q : ℕ} {c : ℕ → ℕ}
    (hq : 0 < q) (hc : IsMaximalAnchorMap n d k q c) :
    (∏ i ∈ Finset.range k, anchorRoot q c i) = q := by
  apply Nat.eq_of_factorization_eq
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (anchorRoot_pos q c i).ne')) hq.ne'
  intro p
  rw [Nat.factorization_prod_apply (fun i _ => (anchorRoot_pos q c i).ne')]
  by_cases hp : p ∈ q.primeFactors
  · simp [factorization_anchorRoot, Finset.mem_range, (hc p hp).1]
  · have hz : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [factorization_anchorRoot, hz]

private theorem factorization_sum_of_product_pow {n d k q r : ℕ}
    (hn : 0 < n) (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) (p : ℕ) :
    (∑ i ∈ Finset.range k, (n + i * d).factorization p) = r * q.factorization p := by
  have h := congrArg (fun m : ℕ => m.factorization p) hpow
  rw [Nat.factorization_prod_apply (by intros; omega), Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at h
  exact h

private theorem term_factorization_zero_of_inactive {n d k q r i p : ℕ}
    (hn : 0 < n) (hi : i < k)
    (hpow : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ r)
    (hp : p ∉ q.primeFactors) : (n + i * d).factorization p = 0 := by
  have hs := factorization_sum_of_product_pow hn hpow p
  have hz : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  rw [hz, mul_zero] at hs
  exact (Finset.sum_eq_zero_iff.mp hs) i (Finset.mem_range.mpr hi)

/-- Exact integer-encoded rational coefficient identity at every original index. -/
theorem term_mul_denominator {n d k q r : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n)
    (hpow : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ r) {i : ℕ} (hi : i < k) :
    (n + i * d) * denominator n d k q c i =
      numerator n d q c i * anchorRoot q c i ^ r := by
  apply Nat.eq_of_factorization_eq
    (mul_ne_zero (by omega) (denominator_pos n d k q c i).ne')
    (mul_ne_zero (numerator_pos n d q c i).ne'
      (pow_ne_zero _ (anchorRoot_pos q c i).ne'))
  intro p
  rw [Nat.factorization_mul (by omega) (denominator_pos n d k q c i).ne',
    Nat.factorization_mul (numerator_pos n d q c i).ne'
      (pow_ne_zero _ (anchorRoot_pos q c i).ne'),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul,
    factorization_numerator, factorization_denominator, factorization_anchorRoot]
  by_cases hp : p ∈ q.primeFactors
  · by_cases hci : c p = i
    · simp only [if_pos hp, if_pos hci, zero_add]
      calc
        (n + i * d).factorization p + offAnchorExponent n d k c p =
            ∑ j ∈ Finset.range k, (n + j * d).factorization p := by
          simpa only [offAnchorExponent, hci] using
            (Finset.add_sum_erase (Finset.range k)
              (fun j => (n + j * d).factorization p) (Finset.mem_range.mpr hi))
        _ = _ := factorization_sum_of_product_pow hn hpow p
    · simp [hp, hci]
  · have hz := term_factorization_zero_of_inactive hn hi hpow hp
    have hqz : q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hp, hz, hqz]

/-- Every active prime actually divides its maximal-valuation anchor. -/
theorem active_prime_dvd_anchor {n d k q r p : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hr : 0 < r)
    (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r)
    (hc : IsMaximalAnchorMap n d k q c) (hp : p ∈ q.primeFactors) :
    p ∣ n + c p * d := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_contra hdiv
  have hz := padicValNat.eq_zero_of_not_dvd hdiv
  have hs0 : (∑ i ∈ Finset.range k, (n + i * d).factorization p) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.factorization_def _ hprime]
    have hle := (hc p hp).2 i (Finset.mem_range.mp hi)
    omega
  have hs := factorization_sum_of_product_pow hn hpow p
  have hqv : 0 < q.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hpos := Nat.mul_pos hr hqv
  omega

/-- A large active prime has zero exponent at every non-anchor index. Thus
assigning its whole part of `q` to the anchor agrees with large-prime uniqueness. -/
theorem large_prime_off_anchor_factorization_zero {n d k q r p i : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hr : 0 < r) (hcop : n.gcd d = 1)
    (hpow : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ r)
    (hc : IsMaximalAnchorMap n d k q c) (hp : p ∈ q.primeFactors)
    (hkp : k ≤ p) (hi : i < k) (hic : i ≠ c p) :
    (n + i * d).factorization p = 0 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpc := active_prime_dvd_anchor hn hr hpow hc hp
  rw [Nat.factorization_def _ hprime]
  exact Erdos672PrimeAnchor.large_prime_valuation_zero_of_ne hprime
    (Erdos672PrimeAnchor.prime_not_dvd_step_of_dvd_term hcop hprime hpc)
    hkp (hc p hp).1 hi hic hpc

/-- The off-anchor exponent is exactly the valuation of the two factorials
on either side of the anchor. This lemma has no root or power-exponent parameter. -/
theorem offAnchorExponent_eq_factorials {n d k p : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hc : c p < k)
    (hmax : ∀ i < k,
      padicValNat p (n + i * d) ≤ padicValNat p (n + c p * d)) :
    offAnchorExponent n d k c p =
      ((c p).factorial * (k - 1 - c p).factorial).factorization p := by
  calc
    offAnchorExponent n d k c p =
        (∏ i ∈ (Finset.range k).erase (c p), (n + i * d)).factorization p := by
      exact (Nat.factorization_prod_apply (by intros; omega)).symm
    _ = _ := by
      simp only [Nat.factorization_def _ hp]
      exact Erdos672PrimeAnchor.valuation_prod_erase_eq_factorials hn hp hpd hc hmax

/-- At an off-anchor index, the numerator exponent is exactly the valuation
of the index gap. All inactive primes are excluded. -/
theorem factorization_numerator_gap {n d k q r : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hr : 0 < r) (hcop : n.gcd d = 1)
    (hpow : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ r)
    (hc : IsMaximalAnchorMap n d k q c) {i : ℕ} (hi : i < k) (p : ℕ) :
    (numerator n d q c i).factorization p =
      if p ∈ q.primeFactors then
        if c p = i then 0 else (Nat.dist i (c p)).factorization p
      else 0 := by
  rw [factorization_numerator]
  by_cases hp : p ∈ q.primeFactors
  · by_cases hci : c p = i
    · simp [hp, hci]
    · simp only [if_pos hp, if_neg hci]
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpd := Erdos672PrimeAnchor.prime_not_dvd_step_of_dvd_term hcop hprime
        (active_prime_dvd_anchor hn hr hpow hc hp)
      simp only [Nat.factorization_def _ hprime]
      exact Erdos672PrimeAnchor.valuation_eq_dist_of_maximal hn hprime hpd
        (hc p hp).1 hi (Ne.symm hci) (hc p hp).2
  · simp [hp]

/-- At the anchor, the denominator exponent is exactly the factorial correction;
at every other index it is zero. All inactive primes are excluded. -/
theorem factorization_denominator_factorials {n d k q r : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hr : 0 < r) (hcop : n.gcd d = 1)
    (hpow : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ r)
    (hc : IsMaximalAnchorMap n d k q c) (i p : ℕ) :
    (denominator n d k q c i).factorization p =
      if p ∈ q.primeFactors then
        if c p = i then ((c p).factorial * (k - 1 - c p).factorial).factorization p
        else 0
      else 0 := by
  rw [factorization_denominator]
  by_cases hp : p ∈ q.primeFactors
  · simp only [if_pos hp]
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Erdos672PrimeAnchor.prime_not_dvd_step_of_dvd_term hcop hprime
      (active_prime_dvd_anchor hn hr hpow hc hp)
    rw [offAnchorExponent_eq_factorials hn hprime hpd (hc p hp).1 (hc p hp).2]
  · simp [hp]

/-- The entire denominator product, not a product on a deleted subset, divides
`(k - 1)!`. The prime-by-prime budget is the exact factorial correction. -/
theorem prod_denominator_dvd_factorial {n d k q r : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hr : 0 < r) (hcop : n.gcd d = 1)
    (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r)
    (hc : IsMaximalAnchorMap n d k q c) :
    (∏ i ∈ Finset.range k, denominator n d k q c i) ∣ (k - 1).factorial := by
  apply (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (denominator_pos n d k q c i).ne'))
    (Nat.factorial_ne_zero _)).mp
  intro p
  rw [factorization_prod_denominator hc]
  by_cases hp : p ∈ q.primeFactors
  · rw [if_pos hp]
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Erdos672PrimeAnchor.prime_not_dvd_step_of_dvd_term hcop hprime
      (active_prime_dvd_anchor hn hr hpow hc hp)
    rw [offAnchorExponent_eq_factorials hn hprime hpd (hc p hp).1 (hc p hp).2]
    exact (Nat.factorization_le_iff_dvd
      (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_mul_factorial_dvd_factorial (by have := (hc p hp).1; omega)) p
  · simp [hp]

private theorem prime_lt_of_dvd_prod_factorial {k i p : ℕ} {f : ℕ → ℕ}
    (hk : 0 < k) (hi : i < k) (hp : p.Prime) (hpi : p ∣ f i)
    (hfact : (∏ j ∈ Finset.range k, f j) ∣ (k - 1).factorial) : p < k := by
  have hdiv := hpi.trans ((Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hi)).trans hfact)
  have hle := hp.dvd_factorial.mp hdiv
  omega

/-- The active prime set is intrinsic to the AP product, independent of the
chosen positive power exponent and root. -/
theorem active_primes_eq_product_primeFactors {n d k q r : ℕ}
    (hr : 0 < r) (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) :
    q.primeFactors = (∏ i ∈ Finset.range k, (n + i * d)).primeFactors := by
  rw [hpow, Nat.primeFactors_pow q hr.ne']

/-- Choose maximal anchors for all active primes, including those at least `k`. -/
theorem exists_maximal_anchor_map (n d q : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ c : ℕ → ℕ, IsMaximalAnchorMap n d k q c := by
  classical
  refine ⟨fun p => Classical.choose
    (Erdos672PrimeAnchor.exists_valuation_anchor n d p hk), ?_⟩
  intro p _
  exact Classical.choose_spec (Erdos672PrimeAnchor.exists_valuation_anchor n d p hk)

/-- All-term signed coefficient/root transfer, expressed entirely in naturals.
The last field records the exact prime-anchor prescription, not just smoothness.
`Nat.Coprime` means that the corresponding natural-number gcd is one. -/
structure Decomposition (n d k q r : ℕ) (a z C : ℕ → ℕ) : Prop where
  pos : ∀ i < k, 0 < a i ∧ 0 < z i ∧ 0 < C i
  term_eq : ∀ i < k, (n + i * d) * C i = a i * z i ^ r
  numerator_smooth : ∀ i < k, ∀ p, p.Prime → p ∣ a i → p < k
  denominator_smooth : ∀ i < k, ∀ p, p.Prime → p ∣ C i → p < k
  reduced : ∀ i < k, Nat.Coprime (a i) (C i)
  roots_coprime : ∀ i < k, ∀ j < k, i ≠ j → Nat.Coprime (z i) (z j)
  denominators_coprime : ∀ i < k, ∀ j < k, i ≠ j → Nat.Coprime (C i) (C j)
  root_prod : (∏ i ∈ Finset.range k, z i) = q
  coefficient_prod_eq : (∏ i ∈ Finset.range k, a i) = ∏ i ∈ Finset.range k, C i
  numerator_prod_dvd_factorial : (∏ i ∈ Finset.range k, a i) ∣ (k - 1).factorial
  denominator_prod_dvd_factorial : (∏ i ∈ Finset.range k, C i) ∣ (k - 1).factorial
  anchors : ∃ c : ℕ → ℕ, IsMaximalAnchorMap n d k q c ∧
    (∀ i < k, ∀ p, (a i).factorization p =
      if p ∈ q.primeFactors then
        if c p = i then 0 else (Nat.dist i (c p)).factorization p
      else 0) ∧
    (∀ i p, (C i).factorization p =
      if p ∈ q.primeFactors then
        if c p = i then ((c p).factorial * (k - 1 - c p).factorial).factorization p
        else 0
      else 0) ∧
    (∀ i p, (z i).factorization p = if c p = i then q.factorization p else 0)

/-- For any maximal anchor map, the explicit constructions satisfy all the
all-term conclusions. In particular, the coefficient constructions contain no `r`. -/
theorem full_decomposition_of_anchors {n d k q r : ℕ} {c : ℕ → ℕ}
    (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (hcop : n.gcd d = 1)
    (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r)
    (hc : IsMaximalAnchorMap n d k q c) :
    Decomposition n d k q r (numerator n d q c) (anchorRoot q c)
      (denominator n d k q c) := by
  have hq : 0 < q := by
    have hprod : 0 < ∏ i ∈ Finset.range k, (n + i * d) :=
      Finset.prod_pos (fun i _ => by omega)
    rw [hpow] at hprod
    by_contra h
    have hq0 : q = 0 := by omega
    simp [hq0, hr.ne'] at hprod
  have hC := prod_denominator_dvd_factorial hn hr hcop hpow hc
  have heq := prod_numerator_eq_prod_denominator hc
  have ha : (∏ i ∈ Finset.range k, numerator n d q c i) ∣ (k - 1).factorial := by
    rw [heq]
    exact hC
  refine {
    pos := fun i _ => ⟨numerator_pos n d q c i, anchorRoot_pos q c i,
      denominator_pos n d k q c i⟩
    term_eq := fun _ hi => term_mul_denominator hn hpow hi
    numerator_smooth := fun _ hi _ hp hpi => prime_lt_of_dvd_prod_factorial hk hi hp hpi ha
    denominator_smooth := fun _ hi _ hp hpi => prime_lt_of_dvd_prod_factorial hk hi hp hpi hC
    reduced := fun i _ => numerator_coprime_denominator n d k q c i
    roots_coprime := fun _ _ _ _ hij => anchorRoot_coprime q c hij
    denominators_coprime := fun _ _ _ _ hij => denominator_coprime n d k q c hij
    root_prod := prod_anchorRoot hq hc
    coefficient_prod_eq := heq
    numerator_prod_dvd_factorial := ha
    denominator_prod_dvd_factorial := hC
    anchors := ⟨c, hc, ?_, ?_, ?_⟩ }
  · intro i hi p
    exact factorization_numerator_gap hn hr hcop hpow hc hi p
  · intro i p
    exact factorization_denominator_factorials hn hr hcop hpow hc i p
  · intro i p
    exact factorization_anchorRoot q c i p

/-- A positive primitive AP whose full product is a positive-exponent power
admits an exact coefficient/root transfer at EVERY index. This includes `q = 1`.
No nonexistence or target-settlement assertion is made. -/
theorem exists_full_decomposition {n d k q r : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (hcop : n.gcd d = 1)
    (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r) :
    ∃ a z C : ℕ → ℕ, Decomposition n d k q r a z C := by
  obtain ⟨c, hc⟩ := exists_maximal_anchor_map n d q hk
  exact ⟨numerator n d q c, anchorRoot q c, denominator n d k q c,
    full_decomposition_of_anchors hn hk hr hcop hpow hc⟩

/-- Multiplying the all-term identities recovers the original perfect-power equation.
Thus the coefficient transfer has not discarded the full-product condition. -/
theorem Decomposition.product_eq {n d k q r : ℕ} {a z C : ℕ → ℕ}
    (h : Decomposition n d k q r a z C) :
    (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r := by
  have hC : (∏ i ∈ Finset.range k, C i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi =>
      (h.pos i (Finset.mem_range.mp hi)).2.2.ne'
  apply mul_right_cancel₀ hC
  calc
    (∏ i ∈ Finset.range k, (n + i * d)) * (∏ i ∈ Finset.range k, C i) =
        ∏ i ∈ Finset.range k, ((n + i * d) * C i) :=
      Finset.prod_mul_distrib.symm
    _ = ∏ i ∈ Finset.range k, (a i * z i ^ r) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact h.term_eq i (Finset.mem_range.mp hi)
    _ = (∏ i ∈ Finset.range k, a i) * (∏ i ∈ Finset.range k, z i) ^ r := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ = q ^ r * (∏ i ∈ Finset.range k, C i) := by
      rw [h.coefficient_prod_eq, h.root_prod, mul_comm]

/-- Under the original positivity and primitivity hypotheses, the all-term system
is equivalent to, rather than merely implied by, the original product equation. -/
theorem exists_full_decomposition_iff {n d k q r : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hr : 0 < r) (hcop : n.gcd d = 1) :
    (∃ a z C : ℕ → ℕ, Decomposition n d k q r a z C) ↔
      (∏ i ∈ Finset.range k, (n + i * d)) = q ^ r := by
  constructor
  · rintro ⟨a, z, C, h⟩
    exact h.product_eq
  · exact exists_full_decomposition hn hk hr hcop

end Erdos672FullDecomposition
