import FormalConjecturesUtil

/-!
# Arithmetic-progression products

Exact reductions and necessary conditions for a positive primitive arithmetic progression
whose product is a perfect power. No nonexistence conjecture is assumed here.
-/

namespace Erdos672

/-- The product of the first `k` terms of the progression starting at `n`, with difference `d`. -/
def apProduct (n d k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + i * d)

/-- The corresponding finite set of terms. -/
def apTerms (n d k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun i => n + i * d)

lemma apTerms_card {n d k : ℕ} (hd : 0 < d) : (apTerms n d k).card = k := by
  unfold apTerms
  calc
    _ = (Finset.range k).card := Finset.card_image_iff.mpr (by
      intro i hi j hj hij
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij))
    _ = k := Finset.card_range k

lemma apTerms_isAP {n d k : ℕ} (hd : 0 < d) :
    Set.IsAPOfLengthWith (apTerms n d k) k n d := by
  constructor
  · simpa using congrArg (fun a : ℕ => (a : ℕ∞)) (apTerms_card (n := n) (k := k) hd)
  · ext x
    simp [apTerms]

lemma eq_apTerms {s : Finset ℕ} {k n d : ℕ}
    (h : Set.IsAPOfLengthWith s k n d) : s = apTerms n d k := by
  ext x
  change x ∈ (s : Set ℕ) ↔ _
  rw [h.2]
  simp [apTerms]

lemma apTerms_prod {n d k : ℕ} (hd : 0 < d) :
    (∏ x ∈ apTerms n d k, x) = apProduct n d k := by
  unfold apTerms apProduct
  rw [Finset.prod_image]
  intro i hi j hj hij
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)

lemma prod_eq_apProduct {s : Finset ℕ} {k n d : ℕ}
    (hd : 0 < d) (h : Set.IsAPOfLengthWith s k n d) :
    (∏ x ∈ s, x) = apProduct n d k := by
  rw [eq_apTerms h, apTerms_prod hd]

lemma apProduct_pos {n d k : ℕ} (hn : 0 < n) : 0 < apProduct n d k := by
  exact Finset.prod_pos (fun i hi => by omega)

lemma apTerm_coprime {n d : ℕ} (hnd : n.Coprime d) (i : ℕ) :
    (n + i * d).Coprime d :=
  (Nat.coprime_add_mul_right_left n d i).mpr hnd

lemma apProduct_coprime {n d k : ℕ} (hnd : n.Coprime d) :
    (apProduct n d k).Coprime d := by
  exact Nat.coprime_prod_left_iff.mpr (fun i hi => apTerm_coprime hnd i)

/-- A common divisor of two terms, when coprime to the difference, divides the index gap. -/
lemma dvd_index_gap {n d r i j : ℕ} (hrd : r.Coprime d)
    (hi : r ∣ n + i * d) (hj : r ∣ n + j * d) : r ∣ j - i := by
  apply hrd.dvd_of_dvd_mul_right
  have h := Nat.dvd_sub hj hi
  simpa only [Nat.add_sub_add_left, Nat.mul_sub_right_distrib] using h

/-- A prime dividing one term of a primitive progression does not divide its difference. -/
lemma prime_not_dvd_difference {n d r i : ℕ} (hr : r.Prime) (hnd : n.Coprime d)
    (hi : r ∣ n + i * d) : ¬ r ∣ d := by
  intro hd
  have h := Nat.dvd_gcd hi hd
  rw [(apTerm_coprime hnd i).gcd_eq_one] at h
  exact hr.not_dvd_one h

/-- A prime at least the length divides at most one term. -/
lemma large_prime_unique_index {n d k r i j : ℕ} (hr : r.Prime) (hkr : k ≤ r)
    (hnd : n.Coprime d) (hi : i < k) (hj : j < k)
    (hri : r ∣ n + i * d) (hrj : r ∣ n + j * d) : i = j := by
  have hrd := hr.coprime_iff_not_dvd.mpr (prime_not_dvd_difference hr hnd hri)
  have hij := dvd_index_gap hrd hri hrj
  have hji := dvd_index_gap hrd hrj hri
  have hij0 : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hij (by omega)
  have hji0 : i - j = 0 := Nat.eq_zero_of_dvd_of_lt hji (by omega)
  omega

/-- The large-prime valuation of the whole product equals its valuation in its unique term. -/
lemma large_prime_factorization {n d k r i : ℕ} (hn : 0 < n)
    (hr : r.Prime) (hkr : k ≤ r) (hnd : n.Coprime d) (hi : i < k)
    (hri : r ∣ n + i * d) :
    (apProduct n d k).factorization r = (n + i * d).factorization r := by
  unfold apProduct
  rw [Nat.factorization_prod_apply (fun j hj => by omega)]
  apply Finset.sum_eq_single i
  · intro j hj hji
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hrj
    exact hji (large_prime_unique_index hr hkr hnd (Finset.mem_range.mp hj) hi hrj hri)
  · intro hi'
    exact (hi' (Finset.mem_range.mpr hi)).elim

/-- In a perfect-power product, every large-prime valuation in an individual term is
itself a multiple of the exponent. -/
lemma exponent_dvd_large_prime_factorization {n d k q l r i : ℕ} (hn : 0 < n)
    (hr : r.Prime) (hkr : k ≤ r) (hnd : n.Coprime d) (hi : i < k)
    (hpow : apProduct n d k = q ^ l) : l ∣ (n + i * d).factorization r := by
  by_cases hri : r ∣ n + i * d
  · rw [← large_prime_factorization hn hr hkr hnd hi hri, hpow, Nat.factorization_pow]
    simp
  · rw [Nat.factorization_eq_zero_of_not_dvd hri]
    exact dvd_zero l

/-- Any nontrivial perfect power can be replaced by one with a prime exponent. -/
lemma exists_prime_power_of_power {m q l : ℕ} (hl : 1 < l) (hm : m = q ^ l) :
    ∃ p Q : ℕ, p.Prime ∧ p ∣ l ∧ m = Q ^ p := by
  obtain ⟨p, hp, a, ha⟩ := Nat.exists_prime_and_dvd (by omega : l ≠ 1)
  refine ⟨p, q ^ a, hp, ⟨a, ha⟩, ?_⟩
  rw [hm, ha, mul_comm p a, pow_mul]

end Erdos672
