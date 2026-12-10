import FormalConjecturesUtil

/-!
# Preparatory reductions for Erdős problem 672

Finite arithmetic progressions can be indexed by a range, perfect powers can be reduced
to prime exponents, and common divisors of primitive progression terms divide the index gap.
These lemmas do not resolve the conjecture or its negation.
-/

namespace Erdos672.Reduction

/-- A progression with positive common difference has distinct terms. -/
theorem ap_term_injective (n : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i : ℕ => n + i * d) := by
  intro i j h
  exact Nat.mul_right_cancel hd (Nat.add_left_cancel h)

/-- The underlying finset of an AP is the image of its index range. -/
theorem ap_eq_image {s : Finset ℕ} {k n d : ℕ}
    (hs : Set.IsAPOfLengthWith s k n d) :
    s = (Finset.range k).image (fun i => n + i * d) := by
  apply Finset.coe_injective
  rw [hs.eq]
  ext x
  simp

/-- A positive-step progression indexed by `range k` has exactly `k` terms. -/
theorem card_ap_image (k n : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.range k).image (fun i => n + i * d)).card = k := by
  rw [Finset.card_image_of_injective _ (ap_term_injective n hd), Finset.card_range]

/-- The range image satisfies the original set-based AP predicate. -/
theorem isAPOfLengthWith_image (k n : ℕ) {d : ℕ} (hd : 0 < d) :
    Set.IsAPOfLengthWith ((Finset.range k).image (fun i => n + i * d)) k n d := by
  constructor
  · simp only [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, card_ap_image k n hd]
  · ext x
    simp

/-- With positive step, the set-based and indexed descriptions of an AP are equivalent. -/
theorem isAPOfLengthWith_iff_eq_image {s : Finset ℕ} {k n d : ℕ} (hd : 0 < d) :
    Set.IsAPOfLengthWith s k n d ↔ s = (Finset.range k).image (fun i => n + i * d) := by
  constructor
  · exact ap_eq_image
  · rintro rfl
    exact isAPOfLengthWith_image k n hd

/-- Reindex the product of the terms of an AP without repetitions. -/
theorem prod_eq_prod_range {s : Finset ℕ} {k n d : ℕ} (hd : 0 < d)
    (hs : Set.IsAPOfLengthWith s k n d) :
    (∏ i ∈ s, i) = ∏ i ∈ Finset.range k, (n + i * d) := by
  rw [ap_eq_image hs]
  exact Finset.prod_image (ap_term_injective n hd).injOn

/-- A power with exponent greater than one has a prime exponent dividing the given exponent. -/
theorem exists_prime_exponent_of_pow {P q l : ℕ} (hl : 1 < l) (hP : P = q ^ l) :
    ∃ p r : ℕ, Nat.Prime p ∧ p ∣ l ∧ P = r ^ p := by
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (ne_of_gt hl)
  obtain ⟨m, hm⟩ := hpl
  refine ⟨p, q ^ m, hp, ⟨m, hm⟩, ?_⟩
  rw [hP, hm, mul_comm p m, pow_mul]

/-- Perfect powers (allowing bases `0` and `1`) are exactly powers with prime exponent. -/
theorem exists_power_iff_exists_prime_exponent (P : ℕ) :
    (∃ l q : ℕ, 1 < l ∧ P = q ^ l) ↔ ∃ p r : ℕ, Nat.Prime p ∧ P = r ^ p := by
  constructor
  · rintro ⟨l, q, hl, hP⟩
    obtain ⟨p, r, hp, _, hpr⟩ := exists_prime_exponent_of_pow hl hP
    exact ⟨p, r, hp, hpr⟩
  · rintro ⟨p, r, hp, hP⟩
    exact ⟨p, r, hp.one_lt, hP⟩

/-- Every term of a primitive progression is coprime to its common difference. -/
theorem coprime_ap_term {n d : ℕ} (hnd : n.gcd d = 1) (i : ℕ) :
    (n + i * d).Coprime d := by
  change (n + i * d).gcd d = 1
  rw [Nat.gcd_add_mul_right_left, hnd]

/-- The gcd of two primitive progression terms is the gcd of the first and the index gap. -/
theorem gcd_ap_terms {n d i j : ℕ} (hnd : n.gcd d = 1) (hij : i ≤ j) :
    (n + i * d).gcd (n + j * d) = (n + i * d).gcd (j - i) := by
  rw [← Nat.gcd_sub_self_right (Nat.add_le_add_left (Nat.mul_le_mul_right d hij) n),
    Nat.add_sub_add_left, ← Nat.sub_mul]
  exact Nat.Coprime.gcd_mul_right_cancel_right (j - i) (coprime_ap_term hnd i).symm

/-- A common divisor of two primitive progression terms divides their index gap. -/
theorem gcd_ap_terms_dvd_sub {n d i j : ℕ} (hnd : n.gcd d = 1) (hij : i ≤ j) :
    (n + i * d).gcd (n + j * d) ∣ j - i := by
  rw [gcd_ap_terms hnd hij]
  exact Nat.gcd_dvd_right _ _

end Erdos672.Reduction
