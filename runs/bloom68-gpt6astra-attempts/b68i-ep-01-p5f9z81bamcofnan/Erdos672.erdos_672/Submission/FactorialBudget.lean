/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Valuations

/-!
# Uniform factorial budgets for primitive arithmetic progressions

Deleting a maximal-valuation index for each prime dividing a progression product
leaves a product dividing `(k - 1)!`. For a perfect-power product, the sum of
canonical residue valuations is bounded by `l * ((v_p((k - 1)!) + l - 1) / l)`.
Consequently the positive quotient of the total root by the extracted roots
divides an explicit finite product of prime powers with these ceiling exponents.
A coarser corollary bounds the coefficient product by the factorial times the
`(l - 1)`st power of its radical, again as divisibility.
All results are uniform in the length and exponent. The common difference may
be zero. No uniqueness of the maximal anchors is required.
-/

namespace Erdos672FactorialBudget

open Erdos672Valuations

/-- The two factorials on either side of an index divide the full factorial.
This is the divisibility underlying the integral binomial coefficient. -/
theorem anchor_factorials_dvd {k h : ℕ} (hh : h < k) :
    h.factorial * (k - 1 - h).factorial ∣ (k - 1).factorial := by
  exact Nat.factorial_mul_factorial_dvd_factorial (by omega)

/-- Exact off-anchor valuation sum, with no perfect-power hypothesis. -/
theorem maximal_anchor_off_sum_eq {n d k p h : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hh : h < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p) :
    (∑ i ∈ (Finset.range k).erase h, (n + i * d).factorization p) =
      (h.factorial * (k - 1 - h).factorial).factorization p := by
  have he := maximal_anchor_product_factorization hn hp hpd hh hmax
  rw [Nat.factorization_prod_apply (fun i _ => ne_of_gt (term_pos hn i)),
    ← Finset.add_sum_erase (Finset.range k) (fun i => (n + i * d).factorization p)
      (Finset.mem_range.mpr hh)] at he
  exact Nat.add_left_cancel he

/-- The off-anchor valuation budget is at most the valuation of `(k - 1)!`. -/
theorem maximal_anchor_off_sum_le {n d k p h : ℕ}
    (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d) (hh : h < k)
    (hmax : ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p) :
    (∑ i ∈ (Finset.range k).erase h, (n + i * d).factorization p) ≤
      (k - 1).factorial.factorization p := by
  rw [maximal_anchor_off_sum_eq hn hp hpd hh hmax]
  exact (Nat.factorization_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr (anchor_factorials_dvd hh) p

/-- Every prime of the progression product is coprime to the difference. -/
theorem prime_not_dvd_difference_of_dvd_prod {n d k p : ℕ}
    (hnd : n.gcd d = 1) (hp : p.Prime)
    (hpP : p ∣ ∏ i ∈ Finset.range k, (n + i * d)) : ¬ p ∣ d := by
  obtain ⟨i, _, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpP
  exact prime_not_dvd_difference_of_dvd_term hnd hp hpi

/-- Maximal-prime deletion. It suffices that `H` contain some maximal anchor
for each prime dividing the whole product. Extra indices in `H` are harmless;
no hypothesis `H ⊆ range k` is needed. This also holds for an empty range. -/
theorem maximal_prime_deletion_dvd_factorial {n d k : ℕ} {H : Finset ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1)
    (hH : ∀ p : ℕ, p.Prime → p ∣ (∏ i ∈ Finset.range k, (n + i * d)) →
      ∃ h < k, h ∈ H ∧
        ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p) :
    (∏ i ∈ Finset.range k \ H, (n + i * d)) ∣ (k - 1).factorial := by
  apply (Nat.factorization_prime_le_iff_dvd
    (ne_of_gt (Finset.prod_pos (fun i _ => term_pos hn i)))
    (Nat.factorial_ne_zero _)).mp
  intro p hp
  rw [Nat.factorization_prod_apply (fun i _ => ne_of_gt (term_pos hn i))]
  by_cases hpP : p ∣ ∏ i ∈ Finset.range k, (n + i * d)
  · obtain ⟨h, hh, hhH, hmax⟩ := hH p hp hpP
    have hsub : Finset.range k \ H ⊆ (Finset.range k).erase h := by
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hik, hiH⟩
      exact Finset.mem_erase.mpr ⟨by intro he; exact hiH (he ▸ hhH), hik⟩
    exact (Finset.sum_le_sum_of_subset hsub).trans
      (maximal_anchor_off_sum_le hn hp
        (prime_not_dvd_difference_of_dvd_prod hnd hp hpP) hh hmax)
  · have hz : ∀ i ∈ Finset.range k \ H, (n + i * d).factorization p = 0 := by
      intro i hi
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpi
      exact hpP (hpi.trans (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mp hi).1))
    simp only [Finset.sum_eq_zero hz, Nat.zero_le]

/-- Before rounding, the anchor contributes at most `l - 1` and all other
residues together contribute at most `v_p((k - 1)!)`. This estimate needs no
perfect-power equation and holds at every natural factorization coordinate. -/
theorem residue_sum_le_factorial_add {n d k l : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k) (hl : 0 < l) (p : ℕ) :
    (∑ i ∈ Finset.range k, (n + i * d).factorization p % l) ≤
      (k - 1).factorial.factorization p + l - 1 := by
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · simp only [factorization_eq_zero_of_prime_dvd_difference hnd hp hpd,
        Nat.zero_mod, Finset.sum_const_zero, Nat.zero_le]
    · obtain ⟨h, hh, hmax⟩ := exists_maximal_anchor n d p hk
      have hoff : (∑ i ∈ (Finset.range k).erase h, (n + i * d).factorization p % l) ≤
          (k - 1).factorial.factorization p :=
        (Finset.sum_le_sum (fun i _ => Nat.mod_le _ _)).trans
          (maximal_anchor_off_sum_le hn hp hpd hh hmax)
      rw [← Finset.add_sum_erase (Finset.range k)
        (fun i => (n + i * d).factorization p % l) (Finset.mem_range.mpr hh)]
      have ha := Nat.mod_lt ((n + h * d).factorization p) hl
      omega
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.zero_mod,
      Finset.sum_const_zero, Nat.zero_le]

/-- The whole residue valuation sum is a multiple of the exponent. -/
theorem exponent_dvd_residue_sum {n d k l q : ℕ} (hn : 0 < n)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) (p : ℕ) :
    l ∣ ∑ i ∈ Finset.range k, (n + i * d).factorization p % l := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Finset.sum_nat_mod, progression_factorization_sum hn heq p]
  exact Nat.mul_mod_right _ _

/-- Exact prime-ceiling valuation budget for the powerfree coefficient
product. The statement also covers nonprime coordinates, which vanish. -/
theorem residue_sum_le_factorial_ceil {n d k l q : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) (p : ℕ) :
    (∑ i ∈ Finset.range k, (n + i * d).factorization p % l) ≤
      l * (((k - 1).factorial.factorization p + l - 1) / l) := by
  calc
    (∑ i ∈ Finset.range k, (n + i * d).factorization p % l) =
        l * ((∑ i ∈ Finset.range k, (n + i * d).factorization p % l) / l) :=
      (Nat.mul_div_cancel' (exponent_dvd_residue_sum hn heq p)).symm
    _ ≤ l * (((k - 1).factorial.factorization p + l - 1) / l) :=
      Nat.mul_le_mul_left l (Nat.div_le_div_right
        (residue_sum_le_factorial_add hn hnd hk hl p))

/-- Specialization of the canonical coefficient identity, including the
positivity of the quotient root. -/
theorem canonical_coefficient_product {n d k l q : ℕ} (hn : 0 < n) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (∏ i ∈ Finset.range k, powerQuotient l (n + i * d)) ∣ q ∧
      0 < q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d)) ∧
      (∏ i ∈ Finset.range k, powerResidue l (n + i * d)) =
        (q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d))) ^ l := by
  exact coefficient_product_eq_quotient_pow hn hl
    (fun _ _ => powerQuotient_pos _ _)
    (fun i _ => eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l) heq

/-- Factorization of the coefficient product is the residue sum. -/
theorem coefficient_product_factorization (n d k l p : ℕ) :
    (∏ i ∈ Finset.range k, powerResidue l (n + i * d)).factorization p =
      ∑ i ∈ Finset.range k, (n + i * d).factorization p % l := by
  rw [Nat.factorization_prod_apply (fun i _ => ne_of_gt (powerResidue_pos _ _))]
  simp only [factorization_powerResidue]

/-- The quotient-root valuation multiplied by `l` is exactly the residue sum. -/
theorem coefficient_root_factorization_mul {n d k l q : ℕ}
    (hn : 0 < n) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) (p : ℕ) :
    l * (q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d))).factorization p =
      ∑ i ∈ Finset.range k, (n + i * d).factorization p % l := by
  rw [← coefficient_product_factorization, (canonical_coefficient_product hn hl heq).2.2]
  simp

/-- The positive quotient root obeys the exact prime-ceiling bound. -/
theorem coefficient_root_factorization_le {n d k l q : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) (p : ℕ) :
    (q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d))).factorization p ≤
      ((k - 1).factorial.factorization p + l - 1) / l := by
  apply Nat.le_of_mul_le_mul_left (c := l) _ hl
  rw [coefficient_root_factorization_mul hn hl heq p]
  exact residue_sum_le_factorial_ceil hn hnd hk hl heq p

/-- Every prime of the quotient root is below `k` and does not divide `d`. -/
theorem coefficient_root_prime_support {n d k l q p : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l)
    (hp : p.Prime)
    (hpB : p ∣ q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d))) :
    p < k ∧ ¬ p ∣ d := by
  have hpA : p ∣ ∏ i ∈ Finset.range k, powerResidue l (n + i * d) := by
    rw [(canonical_coefficient_product hn hl heq).2.2]
    exact hpB.trans (dvd_pow_self _ (ne_of_gt hl))
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpA
  refine ⟨progression_powerResidue_prime_lt hn hnd heq (Finset.mem_range.mp hi) hp hpi, ?_⟩
  apply prime_not_dvd_difference_of_dvd_term hnd hp (i := i)
  apply hpi.trans
  exact ⟨_, eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l⟩

/-- Factorization of a finite product of powers of distinct primes. -/
theorem factorization_prod_prime_powers {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℕ) (p : ℕ) :
    (∏ r ∈ s, r ^ e r).factorization p = if p ∈ s then e p else 0 := by
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hs r hr).ne_zero)]
  calc
    (∑ r ∈ s, (r ^ e r).factorization p) =
        ∑ r ∈ s, if r = p then e r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(hs r hr).factorization_pow]
      simp only [Finsupp.single_apply]
    _ = if p ∈ s then e p else 0 := Finset.sum_ite_eq' _ _ _

/-- The explicit prime-ceiling budget. For `l > 0` its exponent is
`ceil(v_p((k - 1)!) / l)`, written using natural division. -/
noncomputable def factorialPrimeBudget (k d l : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range k).filter (fun p => p.Prime ∧ ¬ p ∣ d),
    p ^ (((k - 1).factorial.factorization p + l - 1) / l)

/-- The finite prime budget is always positive. -/
theorem factorialPrimeBudget_pos (k d l : ℕ) : 0 < factorialPrimeBudget k d l := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Finset.mem_filter.mp hp).2.1.pos _

/-- Exact factorization of the explicit budget. -/
theorem factorialPrimeBudget_factorization (k d l p : ℕ) :
    (factorialPrimeBudget k d l).factorization p =
      if p ∈ (Finset.range k).filter (fun p => p.Prime ∧ ¬ p ∣ d)
      then ((k - 1).factorial.factorization p + l - 1) / l else 0 := by
  exact factorization_prod_prime_powers (fun _ hp => (Finset.mem_filter.mp hp).2.1) _ _

/-- The quotient root divides the exact finite prime-ceiling budget. -/
theorem coefficient_root_dvd_factorialPrimeBudget {n d k l q : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d)) ∣
      factorialPrimeBudget k d l := by
  apply (Nat.factorization_prime_le_iff_dvd
    (ne_of_gt (canonical_coefficient_product hn hl heq).2.1)
    (ne_of_gt (factorialPrimeBudget_pos k d l))).mp
  intro p hp
  rw [factorialPrimeBudget_factorization]
  split_ifs with hps
  · exact coefficient_root_factorization_le hn hnd hk hl heq p
  · have hpB : ¬ p ∣ q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d)) := by
      intro hdiv
      have hs := coefficient_root_prime_support hn hnd hl heq hp hdiv
      exact hps (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs.1, hp, hs.2⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hpB]

/-- Explicit finite-product budget, with all positivity and coefficient
identities exposed. In particular the quotient root is at most this product. -/
theorem powerfree_coefficient_budget {n d k l q : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    let B := q / (∏ i ∈ Finset.range k, powerQuotient l (n + i * d))
    let C := ∏ p ∈ (Finset.range k).filter (fun p => p.Prime ∧ ¬ p ∣ d),
      p ^ (((k - 1).factorial.factorization p + l - 1) / l)
    (∏ i ∈ Finset.range k, powerQuotient l (n + i * d)) ∣ q ∧
      0 < B ∧ 0 < C ∧
      (∏ i ∈ Finset.range k, powerResidue l (n + i * d)) = B ^ l ∧
      B ∣ C ∧ B ≤ C := by
  dsimp only
  have hc := canonical_coefficient_product hn hl heq
  have hd := coefficient_root_dvd_factorialPrimeBudget hn hnd hk hl heq
  exact ⟨hc.1, hc.2.1, factorialPrimeBudget_pos k d l, hc.2.2, hd,
    Nat.le_of_dvd (factorialPrimeBudget_pos k d l) hd⟩

/-- The full coefficient product also divides the `l`th power of the exact
finite prime budget. -/
theorem coefficient_product_dvd_factorialPrimeBudget_pow {n d k l q : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (∏ i ∈ Finset.range k, powerResidue l (n + i * d)) ∣
      factorialPrimeBudget k d l ^ l := by
  rw [(canonical_coefficient_product hn hl heq).2.2]
  exact pow_dvd_pow_of_dvd (coefficient_root_dvd_factorialPrimeBudget hn hnd hk hl heq) l

/-- The coarser radical budget, with the radical written explicitly as the
product of the distinct prime divisors of `(k - 1)!`. No extraneous primes
occur when the factorial valuation is zero. -/
theorem coefficient_product_dvd_factorial_mul_radical_pow {n d k l q : ℕ}
    (hn : 0 < n) (hnd : n.gcd d = 1) (hk : 0 < k) (hl : 0 < l)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    (∏ i ∈ Finset.range k, powerResidue l (n + i * d)) ∣
      (k - 1).factorial *
        (∏ p ∈ (k - 1).factorial.primeFactors, p) ^ (l - 1) := by
  have hR : 0 < ∏ p ∈ (k - 1).factorial.primeFactors, p :=
    Finset.prod_pos (fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply (Nat.factorization_prime_le_iff_dvd
    (ne_of_gt (Finset.prod_pos (fun _ _ => powerResidue_pos _ _)))
    (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (ne_of_gt hR)))).mp
  intro p hp
  have hRval : (∏ r ∈ (k - 1).factorial.primeFactors, r).factorization p =
      if p ∈ (k - 1).factorial.primeFactors then 1 else 0 := by
    simpa only [pow_one] using
      factorization_prod_prime_powers (fun _ hr => Nat.prime_of_mem_primeFactors hr)
        (fun _ => 1) p
  rw [coefficient_product_factorization,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (pow_ne_zero _ (ne_of_gt hR)),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hRval]
  by_cases hpF : p ∈ (k - 1).factorial.primeFactors
  · rw [if_pos hpF, mul_one, ← Nat.add_sub_assoc (by omega : 1 ≤ l)]
    exact residue_sum_le_factorial_add hn hnd hk hl p
  · have hnot : ¬ p ∣ (k - 1).factorial := by
      intro hd
      exact hpF (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.factorial_ne_zero _⟩)
    have hz := Nat.factorization_eq_zero_of_not_dvd hnot
    have hdiv : (l - 1) / l = 0 := Nat.div_eq_of_lt (by omega)
    have hb := residue_sum_le_factorial_ceil hn hnd hk hl heq p
    simpa only [if_neg hpF, hz, zero_add, mul_zero, hdiv] using hb

end Erdos672FactorialBudget
