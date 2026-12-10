/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FormalConjecturesUtil

/-!
# Arithmetic-progression helpers for Erdős problem 672

These lemmas identify finite arithmetic progressions and their products, reduce a
nontrivial perfect power to a prime exponent, and bound common divisors of two
progression terms. They do not assert or refute the full conjecture.
-/

namespace Erdos672Aux

/-- With positive common difference, the progression terms have distinct indices. -/
theorem progression_term_injective (n : ℕ) {d : ℕ} (hd : 0 < d) :
    Function.Injective (fun i : ℕ => n + i * d) := by
  intro i j hij
  exact Nat.mul_right_cancel hd (Nat.add_left_cancel hij)

/-- The image of the first `k` indices has cardinality `k` if the difference is positive. -/
theorem progression_card (n d k : ℕ) (hd : 0 < d) :
    ((Finset.range k).image (fun i => n + i * d)).card = k := by
  simpa only [Finset.card_range] using
    Finset.card_image_of_injective (Finset.range k) (progression_term_injective n hd)

/-- The usual finite image is an arithmetic progression in the set-based definition. -/
theorem progression_isAPOfLengthWith (n d k : ℕ) (hd : 0 < d) :
    Set.IsAPOfLengthWith
      (((Finset.range k).image (fun i => n + i * d)) : Set ℕ) k n d := by
  constructor
  · simpa only [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard, ENat.natCast_inj]
      using progression_card n d k hd
  · ext x
    simp

/-- Recover the natural-number finset cardinality from the set-based AP hypothesis. -/
theorem card_of_isAPOfLengthWith {s : Finset ℕ} {k n d : ℕ}
    (hs : Set.IsAPOfLengthWith (s : Set ℕ) k n d) : s.card = k := by
  simpa using hs.card

/-- Every finset satisfying the AP predicate is the corresponding image of `range k`.
No positivity assumption on the common difference is needed. -/
theorem eq_image_of_isAPOfLengthWith {s : Finset ℕ} {k n d : ℕ}
    (hs : Set.IsAPOfLengthWith (s : Set ℕ) k n d) :
    s = (Finset.range k).image (fun i => n + i * d) := by
  apply Finset.coe_inj.mp
  rw [hs.eq]
  ext x
  simp

/-- Reindex the product of an AP by its indices. The cardinality clause of the AP
predicate ensures injectivity on `range k`, even without assuming `d > 0`. -/
theorem prod_eq_prod_range_of_isAPOfLengthWith {s : Finset ℕ} {k n d : ℕ}
    (hs : Set.IsAPOfLengthWith (s : Set ℕ) k n d) :
    (∏ x ∈ s, x) = ∏ i ∈ Finset.range k, (n + i * d) := by
  have heq := eq_image_of_isAPOfLengthWith hs
  have hinj : Set.InjOn (fun i : ℕ => n + i * d) (Finset.range k : Set ℕ) := by
    apply Finset.card_image_iff.mp
    rw [← heq, Finset.card_range, card_of_isAPOfLengthWith hs]
  rw [heq]
  exact Finset.prod_image hinj

/-- A natural perfect power with exponent greater than one is a perfect power
with prime exponent; the new exponent can be chosen to divide the original one. -/
theorem exists_prime_exponent_dvd {X q l : ℕ} (hX : X = q ^ l) (hl : 1 < l) :
    ∃ p Q : ℕ, p.Prime ∧ p ∣ l ∧ X = Q ^ p := by
  obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd (ne_of_gt hl)
  obtain ⟨m, hm⟩ := hpl
  refine ⟨p, q ^ m, hp, ⟨m, hm⟩, ?_⟩
  rw [hX, hm, Nat.mul_comm p m, pow_mul]

/-- For coprime initial term and common difference, the gcd of two terms divides
the difference of their indices. This holds for all indices: when `j < i`, the
natural-number difference `j - i` is zero, so in particular it covers `i ≤ j`. -/
theorem gcd_terms_dvd_sub {n d : ℕ} (hnd : n.gcd d = 1) (i j : ℕ) :
    (n + i * d).gcd (n + j * d) ∣ j - i := by
  have hterm : Nat.Coprime (n + i * d) d := by
    simpa only [Nat.Coprime, Nat.gcd_add_mul_right_left] using hnd
  have hg : Nat.Coprime ((n + i * d).gcd (n + j * d)) d :=
    hterm.of_dvd_left (Nat.gcd_dvd_left _ _)
  apply hg.dvd_of_dvd_mul_right
  have hsub := Nat.dvd_sub (Nat.gcd_dvd_right (n + i * d) (n + j * d))
    (Nat.gcd_dvd_left (n + i * d) (n + j * d))
  simpa only [Nat.add_sub_add_left, ← Nat.mul_sub_right_distrib] using hsub

end Erdos672Aux

#print axioms Erdos672Aux.progression_term_injective
#print axioms Erdos672Aux.progression_card
#print axioms Erdos672Aux.progression_isAPOfLengthWith
#print axioms Erdos672Aux.card_of_isAPOfLengthWith
#print axioms Erdos672Aux.eq_image_of_isAPOfLengthWith
#print axioms Erdos672Aux.prod_eq_prod_range_of_isAPOfLengthWith
#print axioms Erdos672Aux.exists_prime_exponent_dvd
#print axioms Erdos672Aux.gcd_terms_dvd_sub
