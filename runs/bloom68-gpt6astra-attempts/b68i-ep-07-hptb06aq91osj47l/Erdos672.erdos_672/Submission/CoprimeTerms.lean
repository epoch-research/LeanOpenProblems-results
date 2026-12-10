import Submission.ProgressionCore

/-!
# Pairwise-coprime terms in arithmetic progressions

A square product of pairwise-coprime natural numbers has square factors.
For a positive arithmetic progression of length at least four, Euler's
four-term theorem therefore excludes square products and all even powers.

If `n` and `d` are coprime and every prime below the length divides `d`, the
terms are pairwise coprime. In particular, it suffices that `(k - 1)!` or
the least common multiple of `1, ..., k - 1` divides `d`.

These are supporting reductions only: they do not settle Erdős 672 for
general coprime `n,d`, nor do they address odd exponents.
-/

set_option autoImplicit false

namespace Erdos672

/-- A product of pairwise-coprime natural numbers is a square exactly when
all its factors are squares. No positivity assumption is needed. -/
lemma isSquare_prod_iff_of_pairwise_coprime {ι : Type*} {s : Finset ι} {f : ι → ℕ}
    (hc : (s : Set ι).Pairwise (fun i j => Nat.Coprime (f i) (f j))) :
    IsSquare (∏ i ∈ s, f i) ↔ ∀ i ∈ s, IsSquare (f i) := by
  classical
  refine ⟨?_, Finset.isSquare_prod f⟩
  intro hs i hi
  have hcop : Nat.Coprime (f i) (∏ j ∈ s.erase i, f j) := by
    apply Nat.Coprime.prod_right
    intro j hj
    exact hc hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  obtain ⟨q, hq⟩ := hs.exists_sq
  apply (isSquare_iff_exists_sq _).mpr
  apply exists_eq_pow_of_mul_eq_pow (c := q)
  · rw [gcd_eq_nat_gcd, hcop]
    exact isUnit_one
  · exact (Finset.mul_prod_erase s f hi).trans hq

/-- Euler's four-term obstruction extends to any length at least four
when the terms are pairwise coprime. -/
lemma ap_product_not_isSquare_of_pairwise_coprime {k n d : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hc : (Finset.range k : Set ℕ).Pairwise
      (fun i j => Nat.Coprime (n + i * d) (n + j * d))) :
    ¬ IsSquare (∏ i ∈ Finset.range k, (n + i * d)) := by
  intro hs
  have hterms := (isSquare_prod_iff_of_pairwise_coprime hc).mp hs
  have hfour : IsSquare (∏ i ∈ Finset.range 4, (n + i * d)) := by
    apply Finset.isSquare_prod
    intro i hi
    exact hterms i (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hk))
  apply APFourSquares.not_isSquare_four_ap hn hd
  simpa [Finset.prod_range_succ, mul_assoc] using hfour

/-- Pairwise-coprime positive progression terms cannot have an even-power
product, for any length at least four (including exponent zero). -/
lemma ap_product_ne_even_power_of_pairwise_coprime {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d)
    (hc : (Finset.range k : Set ℕ).Pairwise
      (fun i j => Nat.Coprime (n + i * d) (n + j * d)))
    (hl : Even l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l := by
  intro h
  apply ap_product_not_isSquare_of_pairwise_coprime hk hn hd hc
  rw [h]
  exact hl.isSquare_pow q

/-- If every prime below the length divides the common difference, a
primitive progression has pairwise-coprime terms. This holds for every
length, without positivity assumptions. -/
lemma ap_pairwise_coprime_of_primes_dvd {k n d : ℕ}
    (hnd : n.Coprime d) (hpr : ∀ p : ℕ, p.Prime → p < k → p ∣ d) :
    (Finset.range k : Set ℕ).Pairwise
      (fun i j => Nat.Coprime (n + i * d) (n + j * d)) := by
  suffices h : ∀ i j : ℕ, i < j → j < k →
      Nat.Coprime (n + i * d) (n + j * d) by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact h i j hij (Finset.mem_range.mp hj)
    · exact (h j i hji (Finset.mem_range.mp hi)).symm
  intro i j hij hj
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hpc : p.Coprime d :=
    ((Nat.coprime_add_mul_right_left n d i).mpr hnd).of_dvd_left hpi
  have hdiff : p ∣ (j - i) * d := by
    simpa only [Nat.sub_mul, Nat.add_sub_add_left] using Nat.dvd_sub hpj hpi
  have hpij : p ∣ j - i := hpc.dvd_of_dvd_mul_right hdiff
  have hpk : p < k :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hpij).trans_lt
      ((Nat.sub_le j i).trans_lt hj)
  exact hp.coprime_iff_not_dvd.mp hpc (hpr p hp hpk)

/-- Divisibility of `d` by the lcm of `1, ..., k - 1` is sufficient for
pairwise coprimality of a primitive progression. -/
lemma ap_pairwise_coprime_of_lcm_dvd {k n d : ℕ}
    (hnd : n.Coprime d) (hdiv : (Finset.Ico 1 k).lcm id ∣ d) :
    (Finset.range k : Set ℕ).Pairwise
      (fun i j => Nat.Coprime (n + i * d) (n + j * d)) := by
  apply ap_pairwise_coprime_of_primes_dvd hnd
  intro p hp hpk
  exact (Finset.dvd_lcm (f := id) (Finset.mem_Ico.mpr ⟨hp.one_lt.le, hpk⟩)).trans hdiv

/-- Divisibility of `d` by `(k - 1)!` is sufficient for pairwise
coprimality of a primitive progression. -/
lemma ap_pairwise_coprime_of_factorial_dvd {k n d : ℕ}
    (hnd : n.Coprime d) (hdiv : (k - 1).factorial ∣ d) :
    (Finset.range k : Set ℕ).Pairwise
      (fun i j => Nat.Coprime (n + i * d) (n + j * d)) := by
  apply ap_pairwise_coprime_of_primes_dvd hnd
  intro p hp hpk
  exact (Nat.dvd_factorial hp.pos (by omega)).trans hdiv

/-- The even-power obstruction under the small-prime divisibility criterion. -/
lemma ap_product_ne_even_power_of_primes_dvd {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hpr : ∀ p : ℕ, p.Prime → p < k → p ∣ d) (hl : Even l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l :=
  ap_product_ne_even_power_of_pairwise_coprime hk hn hd
    (ap_pairwise_coprime_of_primes_dvd hnd hpr) hl q

/-- The even-power obstruction when the lcm of `1, ..., k - 1` divides `d`. -/
lemma ap_product_ne_even_power_of_lcm_dvd {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hdiv : (Finset.Ico 1 k).lcm id ∣ d) (hl : Even l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l :=
  ap_product_ne_even_power_of_pairwise_coprime hk hn hd
    (ap_pairwise_coprime_of_lcm_dvd hnd hdiv) hl q

/-- The even-power obstruction when `(k - 1)!` divides `d`, for all `k ≥ 4`. -/
lemma ap_product_ne_even_power_of_factorial_dvd {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hdiv : (k - 1).factorial ∣ d) (hl : Even l) (q : ℕ) :
    (∏ i ∈ Finset.range k, (n + i * d)) ≠ q ^ l :=
  ap_product_ne_even_power_of_pairwise_coprime hk hn hd
    (ap_pairwise_coprime_of_factorial_dvd hnd hdiv) hl q

/-- The prime-divisibility obstruction in the finite-set formulation. -/
lemma ap_finset_product_ne_even_power_of_primes_dvd {s : Finset ℕ} {k n d l : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1)
    (hpr : ∀ p : ℕ, p.Prime → p < k → p ∣ d)
    (hAP : Set.IsAPOfLengthWith s k n d) (hl : Even l) (q : ℕ) :
    (∏ x ∈ s, x) ≠ q ^ l := by
  rw [ap_product hd hAP]
  exact ap_product_ne_even_power_of_primes_dvd hk hn hd hnd hpr hl q

/-- A hypothetical even-power product must leave some prime below the
length out of the common difference. -/
lemma ap_even_power_forces_missing_small_prime {k n d l q : ℕ}
    (hk : 4 ≤ k) (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hl : Even l) (hpow : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ l) :
    ∃ p : ℕ, p.Prime ∧ p < k ∧ ¬p ∣ d := by
  by_contra h
  push Not at h
  exact ap_product_ne_even_power_of_primes_dvd hk hn hd hnd h hl q hpow

end Erdos672
