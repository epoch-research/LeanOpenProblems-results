/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Progression

/-!
# Valuation reductions for primitive arithmetic progressions

These are conditional arithmetic reductions for a product of positive progression
terms which is an `l`th power. They do not assert any impossibility theorem.

* A prime at least as large as the length divides at most one term, so each
  individual valuation at that prime is divisible by `l`.
* Canonical extraction of valuation quotients and remainders gives positive
  roots and coefficients supported on primes strictly below the length. For
  `l > 0` the coefficients are `l`th-power-free, and their product is exactly
  `(q / (∏ i ∈ Finset.range k, X i)) ^ l`.
* At any maximal-valuation anchor for a prime not dividing the difference,
  all other valuations equal those of the natural index distances. The whole
  product has valuation equal to the anchor valuation plus that of
  `h! * (k - 1 - h)!`, giving an exact equality and a congruence modulo `l`.

All index bounds and positivity conditions are explicit. The common difference
is natural; these reductions do not require it to be strictly positive.
The large-prime and anchor congruence lemmas allow `l = 0`; the power-free and
positive quotient-root conclusions are stated for `l > 0`.
-/

namespace Erdos672Valuations

/-- Every term is positive when the initial term is positive. -/
theorem term_pos {n d : ℕ} (hn : 0 < n) (i : ℕ) : 0 < n + i * d := by omega

/-- Primitivity is preserved between every term and the common difference. -/
theorem term_coprime_difference {n d : ℕ} (hnd : n.gcd d = 1) (i : ℕ) :
    (n + i * d).Coprime d := by
  simpa only [Nat.Coprime, Nat.gcd_add_mul_right_left] using hnd

/-- Any prime dividing a term of a primitive progression is coprime to the
difference, as required by the maximal-anchor lemmas below. -/
theorem prime_not_dvd_difference_of_dvd_term {n d p i : ℕ}
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpi : p ∣ n + i * d) : ¬ p ∣ d := by
  intro hpd
  apply hp.not_dvd_one
  have hdiv := Nat.dvd_gcd hpi hpd
  rwa [(term_coprime_difference hnd i).gcd_eq_one] at hdiv

/-- Primes in the common difference have zero valuation in every term of a
primitive progression. -/
theorem factorization_eq_zero_of_prime_dvd_difference {n d p : ℕ}
    (hnd : n.gcd d = 1) (hp : p.Prime) (hpd : p ∣ d) (i : ℕ) :
    (n + i * d).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hpi
  exact prime_not_dvd_difference_of_dvd_term hnd hp hpi hpd

/-- A divisor at least as large as the length divides at most one term of a
primitive progression. Primality of the divisor is not needed. -/
theorem large_divisor_dvd_at_most_one {n d k p i j : ℕ}
    (hnd : n.gcd d = 1) (hkp : k ≤ p) (hi : i < k) (hj : j < k)
    (hpi : p ∣ n + i * d) (hpj : p ∣ n + j * d) : i = j := by
  have bound {a b : ℕ} (hab : a < b) (hb : b < k)
      (hpa : p ∣ n + a * d) (hpb : p ∣ n + b * d) : False := by
    have hsub : p ∣ b - a :=
      (Nat.dvd_gcd hpa hpb).trans (Erdos672Aux.gcd_terms_dvd_sub hnd a b)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hsub
    omega
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (bound hij hj hpi hpj).elim
  · exact hij
  · exact (bound hji hi hpj hpi).elim

/-- Taking the factorization at any natural `p` turns the product equation into
an exact sum of exponents. -/
theorem progression_factorization_sum {n d k l q : ℕ} (hn : 0 < n)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) (p : ℕ) :
    (∑ i ∈ Finset.range k, (n + i * d).factorization p) = l * q.factorization p := by
  rw [← Nat.factorization_prod_apply (fun i _ => ne_of_gt (term_pos hn i)), heq]
  simp

/-- A large prime occurring in a term receives the entire exponent from the
product. This statement also holds for composite `p`, whose factorization
coordinate is zero. -/
theorem large_prime_factorization_eq {n d k l q p i : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1)
    (heq : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l)
    (hkp : k ≤ p) (hi : i < k) (hpi : p ∣ n + i * d) :
    (n + i * d).factorization p = l * q.factorization p := by
  rw [← progression_factorization_sum hn heq p]
  symm
  apply Finset.sum_eq_single i
  · intro j hj hji
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpj
    exact hji (large_divisor_dvd_at_most_one hnd hkp (Finset.mem_range.mp hj) hi hpj hpi)
  · intro hi'
    exact (hi' (Finset.mem_range.mpr hi)).elim

/-- For every term and every prime `p ≥ k`, the individual valuation is a
multiple of `l`. No positivity assumption on `l` is required. -/
theorem large_prime_factorization_dvd {n d k l q p i : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1)
    (heq : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l)
    (hkp : k ≤ p) (hi : i < k) : l ∣ (n + i * d).factorization p := by
  by_cases hpi : p ∣ n + i * d
  · rw [large_prime_factorization_eq hn hnd heq hkp hi hpi]
    exact dvd_mul_right _ _
  · rw [Nat.factorization_eq_zero_of_not_dvd hpi]
    exact dvd_zero _

/-- The same large-prime divisibility result using `multiplicity`. -/
theorem large_prime_multiplicity_dvd {n d k l q p i : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1)
    (heq : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l)
    (hp : p.Prime) (hkp : k ≤ p) (hi : i < k) :
    l ∣ multiplicity p (n + i * d) := by
  rw [Nat.multiplicity_eq_factorization hp (ne_of_gt (term_pos hn i))]
  exact large_prime_factorization_dvd hn hnd heq hkp hi

/-- The part left after reducing all prime exponents modulo `l`.
For `l = 0` the exponents are unchanged. -/
noncomputable def powerResidue (l m : ℕ) : ℕ :=
  (m.factorization.mapRange (· % l) (Nat.zero_mod l)).prod (· ^ ·)

/-- The root obtained by dividing all prime exponents by `l`.
It is always positive, including when `l = 0`. -/
noncomputable def powerQuotient (l m : ℕ) : ℕ :=
  (m.factorization.mapRange (· / l) (Nat.zero_div l)).prod (· ^ ·)

theorem powerResidue_pos (l m : ℕ) : 0 < powerResidue l m := by
  apply Nat.pos_of_ne_zero
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)).ne_zero

theorem powerQuotient_pos (l m : ℕ) : 0 < powerQuotient l m := by
  apply Nat.pos_of_ne_zero
  apply Finsupp.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)).ne_zero

theorem factorization_powerResidue (l m p : ℕ) :
    (powerResidue l m).factorization p = m.factorization p % l := by
  unfold powerResidue
  rw [Nat.prod_pow_factorization_eq_self]
  · rfl
  · intro r hr
    exact Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hr)

theorem factorization_powerQuotient (l m p : ℕ) :
    (powerQuotient l m).factorization p = m.factorization p / l := by
  unfold powerQuotient
  rw [Nat.prod_pow_factorization_eq_self]
  · rfl
  · intro r hr
    exact Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hr)

/-- Canonical extraction of an `l`th power from a positive natural number. -/
theorem eq_powerResidue_mul_powerQuotient_pow {m : ℕ} (hm : 0 < m) (l : ℕ) :
    m = powerResidue l m * powerQuotient l m ^ l := by
  apply Nat.eq_of_factorization_eq (ne_of_gt hm)
    (mul_ne_zero (ne_of_gt (powerResidue_pos l m))
      (pow_ne_zero _ (ne_of_gt (powerQuotient_pos l m))))
  intro p
  simp only [Nat.factorization_mul (ne_of_gt (powerResidue_pos l m))
      (pow_ne_zero _ (ne_of_gt (powerQuotient_pos l m))),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    factorization_powerResidue, factorization_powerQuotient]
  exact (Nat.mod_add_div _ _).symm

/-- If `l > 0`, every valuation of the residue is strictly less than `l`. -/
theorem powerResidue_factorization_lt {l : ℕ} (hl : 0 < l) (m p : ℕ) :
    (powerResidue l m).factorization p < l := by
  rw [factorization_powerResidue]
  exact Nat.mod_lt _ hl

/-- The residue of a term in a primitive power-product progression has no
prime divisor at least `k`. -/
theorem progression_powerResidue_prime_lt {n d k l q i p : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1)
    (heq : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l)
    (hi : i < k) (hp : p.Prime) (hpa : p ∣ powerResidue l (n + i * d)) : p < k := by
  by_contra hpk
  have hz := Nat.mod_eq_zero_of_dvd
    (large_prime_factorization_dvd hn hnd heq (Nat.le_of_not_gt hpk) hi)
  have hpos := hp.factorization_pos_of_dvd
    (ne_of_gt (powerResidue_pos l (n + i * d))) hpa
  rw [factorization_powerResidue, hz] at hpos
  omega

/-- Explicit support containment for the small-prime coefficient. -/
theorem progression_powerResidue_support {n d k l q i : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1)
    (heq : (∏ j ∈ Finset.range k, (n + j * d)) = q ^ l) (hi : i < k) :
    (powerResidue l (n + i * d)).factorization.support ⊆ Finset.range k := by
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact Finset.mem_range.mpr (progression_powerResidue_prime_lt hn hnd heq hi hp.1 hp.2.1)

/-- Multiplying termwise power decompositions gives a power decomposition of
the full product. -/
theorem prod_eq_coeff_mul_root_pow {n d k l q : ℕ} {A X : ℕ → ℕ}
    (hterm : ∀ i < k, n + i * d = A i * X i ^ l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (∏ i ∈ Finset.range k, A i) * (∏ i ∈ Finset.range k, X i) ^ l = q ^ l := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← heq]
  apply Finset.prod_congr rfl
  intro i hi
  exact (hterm i (Finset.mem_range.mp hi)).symm

/-- For a positive exponent, the product of the extracted roots divides `q`,
and the coefficient product is exactly the `l`th power of the quotient.
This lemma applies to any positive termwise decomposition, not only the
canonical one above. -/
theorem coefficient_product_eq_quotient_pow {n d k l q : ℕ} {A X : ℕ → ℕ}
    (hn : 0 < n) (hl : 0 < l)
    (hX : ∀ i < k, 0 < X i)
    (hterm : ∀ i < k, n + i * d = A i * X i ^ l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (∏ i ∈ Finset.range k, X i) ∣ q ∧
      0 < q / (∏ i ∈ Finset.range k, X i) ∧
      (∏ i ∈ Finset.range k, A i) = (q / (∏ i ∈ Finset.range k, X i)) ^ l := by
  have hP : 0 < ∏ i ∈ Finset.range k, X i :=
    Finset.prod_pos (fun i hi => hX i (Finset.mem_range.mp hi))
  have hmul := prod_eq_coeff_mul_root_pow hterm heq
  have hdiv : (∏ i ∈ Finset.range k, X i) ∣ q := by
    apply (Nat.pow_dvd_pow_iff (ne_of_gt hl)).mp
    rw [← hmul]
    exact dvd_mul_left _ _
  have hq : 0 < q := by
    have hqpow : 0 < q ^ l := by
      rw [← heq]
      exact Finset.prod_pos (fun i _ => term_pos hn i)
    exact Nat.pos_of_ne_zero (by intro hz; simp [hz, ne_of_gt hl] at hqpow)
  refine ⟨hdiv, Nat.div_pos (Nat.le_of_dvd hq hdiv) hP, ?_⟩
  rw [Nat.div_pow hdiv, ← hmul, Nat.mul_div_cancel _ (pow_pos hP l)]

/-- Fully quantified smooth-coefficient decomposition. The roots are positive
but are not required to exceed one. This version works even for exponent zero. -/
theorem exists_smooth_power_decomposition {n d k l q : ℕ} (hn : 0 < n)
    (hnd : n.gcd d = 1)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∃ A X : ℕ → ℕ, ∀ i < k,
      0 < A i ∧ 0 < X i ∧ n + i * d = A i * X i ^ l ∧
      (A i).factorization.support ⊆ Finset.range k := by
  refine ⟨fun i => powerResidue l (n + i * d),
    fun i => powerQuotient l (n + i * d), ?_⟩
  intro i hi
  exact ⟨powerResidue_pos _ _, powerQuotient_pos _ _,
    eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l,
    progression_powerResidue_support hn hnd heq hi⟩

/-- For `l > 0` one can simultaneously choose all coefficients `l`th-power-free
and supported on primes below `k`, with their total product an `l`th power. -/
theorem exists_power_free_decomposition {n d k l q : ℕ} (hn : 0 < n)
    (hl : 0 < l) (hnd : n.gcd d = 1)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∃ A X : ℕ → ℕ,
      (∀ i < k, 0 < A i ∧ 0 < X i ∧ n + i * d = A i * X i ^ l ∧
        (A i).factorization.support ⊆ Finset.range k ∧
        (∀ p : ℕ, (A i).factorization p < l)) ∧
      (∏ i ∈ Finset.range k, X i) ∣ q ∧
      0 < q / (∏ i ∈ Finset.range k, X i) ∧
      (∏ i ∈ Finset.range k, A i) = (q / (∏ i ∈ Finset.range k, X i)) ^ l := by
  refine ⟨fun i => powerResidue l (n + i * d),
    fun i => powerQuotient l (n + i * d), ?_, ?_⟩
  · intro i hi
    exact ⟨powerResidue_pos _ _, powerQuotient_pos _ _,
      eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l,
      progression_powerResidue_support hn hnd heq hi,
      fun p => powerResidue_factorization_lt hl _ p⟩
  · exact coefficient_product_eq_quotient_pow hn hl
      (fun _ _ => powerQuotient_pos _ _)
      (fun i _ => eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l) heq

/-- Subtracting a divisible term, using the natural absolute difference. -/
theorem dvd_dist_iff_of_dvd_right {c a b : ℕ} (hb : c ∣ b) :
    c ∣ Nat.dist a b ↔ c ∣ a := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact Nat.dvd_sub_iff_right hab hb
  · rw [Nat.dist_eq_sub_of_le_right hba]
    exact Nat.dvd_sub_iff_left hba hb

/-- Distances between progression terms are the index distances times `d`. -/
theorem dist_terms (n d i h : ℕ) :
    Nat.dist (n + i * d) (n + h * d) = Nat.dist i h * d := by
  rw [Nat.dist_add_add_left, Nat.dist_mul_right]

/-- For a modulus coprime to `d`, divisibility of an anchor term identifies
divisibility of all other terms with divisibility of their index distances. -/
theorem dvd_term_iff_dvd_index_dist {n d c i h : ℕ}
    (hcd : c.Coprime d) (hh : c ∣ n + h * d) :
    c ∣ n + i * d ↔ c ∣ Nat.dist i h := by
  rw [← dvd_dist_iff_of_dvd_right hh, dist_terms]
  constructor
  · exact hcd.dvd_of_dvd_mul_right
  · intro hi
    exact dvd_mul_of_dvd_left hi d

/-- A progression with invertible difference meets zero modulo `m` within
its first `m` indices. -/
theorem exists_dvd_term_lt_of_coprime {d m : ℕ} (hm : 0 < m)
    (hdm : d.Coprime m) (n : ℕ) : ∃ i < m, m ∣ n + i * d := by
  let : NeZero m := ⟨ne_of_gt hm⟩
  let z : ZMod m := -(n : ZMod m) * (d : ZMod m)⁻¹
  refine ⟨z.val, ZMod.val_lt z, ?_⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [z]
  calc
    (n : ZMod m) + -(n : ZMod m) * (d : ZMod m)⁻¹ * (d : ZMod m) =
        (n : ZMod m) + -(n : ZMod m) * ((d : ZMod m) * (d : ZMod m)⁻¹) := by ring
    _ = 0 := by rw [ZMod.coe_mul_inv_eq_one d hdm]; ring

/-- If an anchor has maximal `p`-valuation, the progression is shorter than
the next power of `p`. This also handles ties for the maximum. -/
theorem maximal_factorization_length_lt_pow {n d k p h : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p) :
    k < p ^ ((n + h * d).factorization p + 1) := by
  by_contra hk
  have hcop : d.Coprime (p ^ ((n + h * d).factorization p + 1)) :=
    ((hp.coprime_iff_not_dvd.mpr hpd).symm).pow_right _
  obtain ⟨i, hi, hdiv⟩ := exists_dvd_term_lt_of_coprime
    (pow_pos hp.pos _) hcop n
  have hile : i < k := lt_of_lt_of_le hi (Nat.le_of_not_gt hk)
  have hval := (hp.pow_dvd_iff_le_factorization (ne_of_gt (term_pos hn i))).mp hdiv
  have := hmax i hile
  omega

/-- Every non-anchor valuation equals the valuation of its index distance
from a maximal anchor. The maximum need not be unique. -/
theorem maximal_anchor_factorization {n d k p h i : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hh : h < k)
    (hmax : ∀ j < k, (n + j * d).factorization p ≤ (n + h * d).factorization p)
    (hi : i < k) (hih : i ≠ h) :
    (n + i * d).factorization p = (Nat.dist i h).factorization p := by
  have hdist : 0 < Nat.dist i h := Nat.dist_pos_of_ne hih
  have hbound : Nat.dist i h < p ^ ((n + h * d).factorization p + 1) := by
    have hk := maximal_factorization_length_lt_pow hn hp hpd hmax
    have : Nat.dist i h < k := by unfold Nat.dist; omega
    omega
  have hvaldist : (Nat.dist i h).factorization p ≤ (n + h * d).factorization p := by
    by_contra hle
    have hdiv : p ^ ((n + h * d).factorization p + 1) ∣ Nat.dist i h :=
      (hp.pow_dvd_iff_le_factorization (ne_of_gt hdist)).mpr (by omega)
    have := Nat.le_of_dvd hdist hdiv
    omega
  have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
  apply Nat.le_antisymm
  · apply (hp.pow_dvd_iff_le_factorization (ne_of_gt hdist)).mp
    apply (dvd_term_iff_dvd_index_dist (hcop.pow_left _) ?_).mp
      (Nat.ordProj_dvd (n + i * d) p)
    exact (hp.pow_dvd_iff_le_factorization (ne_of_gt (term_pos hn h))).mpr (hmax i hi)
  · apply (hp.pow_dvd_iff_le_factorization (ne_of_gt (term_pos hn i))).mp
    apply (dvd_term_iff_dvd_index_dist (hcop.pow_left _) ?_).mpr
      (Nat.ordProj_dvd (Nat.dist i h) p)
    exact (hp.pow_dvd_iff_le_factorization (ne_of_gt (term_pos hn h))).mpr hvaldist


/-- The product of the nonzero index distances from `h` is the product of
the factorials on the two sides of `h`. -/
theorem prod_index_dist_eq_factorials {k h : ℕ} (hh : h < k) :
    (∏ i ∈ (Finset.range k).erase h, Nat.dist i h) =
      h.factorial * (k - 1 - h).factorial := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hhk : h = k
    · subst h
      rw [Finset.range_add_one, Finset.erase_insert (by simp)]
      simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero, mul_one]
      calc
        (∏ i ∈ Finset.range k, Nat.dist i k) = ∏ i ∈ Finset.range k, (k - i) := by
          apply Finset.prod_congr rfl
          intro i hi
          exact Nat.dist_eq_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hi))
        _ = k.factorial := by rw [← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    · have hh' : h < k := by omega
      rw [Finset.range_add_one, Finset.erase_insert_of_ne (Ne.symm hhk),
        Finset.prod_insert (by simp), ih hh', Nat.dist_eq_sub_of_le_right (Nat.le_of_lt hh')]
      have hsub : k - h = (k - 1 - h) + 1 := by omega
      simp only [Nat.add_sub_cancel]
      rw [hsub, Nat.factorial_succ]
      ring

/-- Exact normal form for the valuation of the whole product at a maximal
anchor. This lemma does not assume that the product is a perfect power. -/
theorem maximal_anchor_product_factorization {n d k p h : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hh : h < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p) :
    (∏ i ∈ Finset.range k, (n + i * d)).factorization p =
      (n + h * d).factorization p +
        (h.factorial * (k - 1 - h).factorial).factorization p := by
  rw [Nat.factorization_prod_apply (fun i _ => ne_of_gt (term_pos hn i)),
    ← Finset.add_sum_erase (Finset.range k) (fun i => (n + i * d).factorization p)
      (Finset.mem_range.mpr hh)]
  congr 1
  calc
    (∑ i ∈ (Finset.range k).erase h, (n + i * d).factorization p) =
        ∑ i ∈ (Finset.range k).erase h, (Nat.dist i h).factorization p := by
      apply Finset.sum_congr rfl
      intro i hi
      exact maximal_anchor_factorization hn hp hpd hh hmax
        (Finset.mem_range.mp (Finset.mem_erase.mp hi).2) (Finset.mem_erase.mp hi).1
    _ = (∏ i ∈ (Finset.range k).erase h, Nat.dist i h).factorization p := by
      rw [Nat.factorization_prod_apply]
      intro i hi
      exact ne_of_gt (Nat.dist_pos_of_ne (Finset.mem_erase.mp hi).1)
    _ = (h.factorial * (k - 1 - h).factorial).factorization p := by
      rw [prod_index_dist_eq_factorials hh]

/-- Under the perfect-power product equation, the anchor valuation plus the
factorial correction is exactly `l` times the valuation of `q`. -/
theorem maximal_anchor_factorization_eq {n d k l q p h : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hh : h < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (n + h * d).factorization p +
        (h.factorial * (k - 1 - h).factorial).factorization p = l * q.factorization p := by
  rw [← maximal_anchor_product_factorization hn hp hpd hh hmax, heq]
  simp

/-- The anchor-plus-factorial valuation is zero modulo `l`. -/
theorem maximal_anchor_factorization_modEq {n d k l q p h : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hh : h < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (n + h * d).factorization p +
        (h.factorial * (k - 1 - h).factorial).factorization p ≡ 0 [MOD l] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  exact ⟨q.factorization p, maximal_anchor_factorization_eq hn hp hpd hh hmax heq⟩

/-- A maximal-valuation index exists in every nonempty finite progression. -/
theorem exists_maximal_anchor (n d p : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ h < k, ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p := by
  obtain ⟨h, hh, hmax⟩ := (Finset.range k).exists_max_image
    (fun i => (n + i * d).factorization p)
    (Finset.nonempty_range_iff.mpr (ne_of_gt hk))
  exact ⟨h, Finset.mem_range.mp hh, fun i hi => hmax i (Finset.mem_range.mpr hi)⟩

/-- A packaged existential normal form, with all non-anchor valuations and
the whole-product congruence at a prime not dividing the common difference. -/
theorem exists_maximal_anchor_normal_form {n d k l q p : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∃ h < k,
      (∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p) ∧
      (∀ i < k, i ≠ h → (n + i * d).factorization p = (Nat.dist i h).factorization p) ∧
      (n + h * d).factorization p +
        (h.factorial * (k - 1 - h).factorial).factorization p = l * q.factorization p ∧
      (n + h * d).factorization p +
        (h.factorial * (k - 1 - h).factorial).factorization p ≡ 0 [MOD l] := by
  obtain ⟨h, hh, hmax⟩ := exists_maximal_anchor n d p hk
  exact ⟨h, hh, hmax, fun i hi hih => maximal_anchor_factorization hn hp hpd hh hmax hi hih,
    maximal_anchor_factorization_eq hn hp hpd hh hmax heq,
    maximal_anchor_factorization_modEq hn hp hpd hh hmax heq⟩

end Erdos672Valuations

#print axioms Erdos672Valuations.term_coprime_difference
#print axioms Erdos672Valuations.prime_not_dvd_difference_of_dvd_term
#print axioms Erdos672Valuations.factorization_eq_zero_of_prime_dvd_difference
#print axioms Erdos672Valuations.large_divisor_dvd_at_most_one
#print axioms Erdos672Valuations.progression_factorization_sum
#print axioms Erdos672Valuations.large_prime_factorization_eq
#print axioms Erdos672Valuations.large_prime_factorization_dvd
#print axioms Erdos672Valuations.large_prime_multiplicity_dvd
#print axioms Erdos672Valuations.factorization_powerResidue
#print axioms Erdos672Valuations.factorization_powerQuotient
#print axioms Erdos672Valuations.eq_powerResidue_mul_powerQuotient_pow
#print axioms Erdos672Valuations.powerResidue_factorization_lt
#print axioms Erdos672Valuations.progression_powerResidue_prime_lt
#print axioms Erdos672Valuations.progression_powerResidue_support
#print axioms Erdos672Valuations.coefficient_product_eq_quotient_pow
#print axioms Erdos672Valuations.exists_smooth_power_decomposition
#print axioms Erdos672Valuations.exists_power_free_decomposition
#print axioms Erdos672Valuations.dvd_term_iff_dvd_index_dist
#print axioms Erdos672Valuations.exists_dvd_term_lt_of_coprime
#print axioms Erdos672Valuations.maximal_factorization_length_lt_pow
#print axioms Erdos672Valuations.maximal_anchor_factorization
#print axioms Erdos672Valuations.prod_index_dist_eq_factorials
#print axioms Erdos672Valuations.maximal_anchor_product_factorization
#print axioms Erdos672Valuations.maximal_anchor_factorization_eq
#print axioms Erdos672Valuations.maximal_anchor_factorization_modEq
#print axioms Erdos672Valuations.exists_maximal_anchor
#print axioms Erdos672Valuations.exists_maximal_anchor_normal_form
