import Submission.Harmonic
import Submission.Valuations

/-!
# Conditional exclusion of a common small-prime anchor

A primitive positive arithmetic progression with square product and length at
least `14401` cannot have one index maximizing the valuation at every prime
`p < k` not dividing its difference. Primes dividing the difference are zero
rows; no maximality hypothesis is imposed on them.

The two constructions use the primitive four-term progression `(11,18,25,32)`
and its reciprocal offsets `(2475,3168,4400,7200)`. We use the ordinary offsets
when `11 ∣ d`, and the reciprocal offsets otherwise. Either the right or the
left of an anchor has enough room. This is a conditional common-anchor
exclusion, not an assertion that the prime-by-prime anchors coincide.
-/

namespace Erdos672CommonAnchor

open Erdos672Valuations Erdos672Harmonic

/-- The primitive four-term progression used in the zero-11-row case. -/
theorem ordinary_offsets_data :
    Nat.Coprime 11 7 ∧
    (11 : ℕ) + 7 = 18 ∧ 18 + 7 = 25 ∧ 25 + 7 = 32 ∧
    (11 : ℕ) * 18 * 25 * 32 = 11 * 120 ^ 2 := by
  norm_num [Nat.Coprime]

/-- The common denominator, ordered reciprocal offsets, and their gaps. -/
theorem reciprocal_offsets_data :
    Nat.lcm (Nat.lcm (Nat.lcm 11 18) 25) 32 = 79200 ∧
    (79200 : ℕ) / 32 = 2475 ∧ 79200 / 25 = 3168 ∧
    (79200 : ℕ) / 18 = 4400 ∧ 79200 / 11 = 7200 ∧
    (3168 : ℕ) - 2475 = 693 ∧ 4400 - 3168 = 1232 ∧ 7200 - 4400 = 2800 := by
  norm_num [Nat.lcm]

/-- Both orientations of the reciprocal offsets are harmonic. -/
theorem reciprocal_cross_ratios :
    (3 : ℕ) * (693 + 1232) * (1232 + 2800) =
      4 * 1232 * (693 + 1232 + 2800) ∧
    (3 : ℕ) * (2800 + 1232) * (1232 + 693) =
      4 * 1232 * (2800 + 1232 + 693) := by
  norm_num

theorem ordinary_offsets_product :
    (11 : ℕ) * 18 * 25 * 32 = 11 * 120 ^ 2 := by norm_num

theorem reciprocal_offsets_product :
    (2475 : ℕ) * 3168 * 4400 * 7200 = 11 * 4752000 ^ 2 := by norm_num

theorem reciprocal_twist : (693 : ℕ) * 2800 = 11 * 420 ^ 2 := by norm_num

/-- The twist cancels the squareclass of the reciprocal offsets. -/
theorem reciprocal_twisted_product :
    (693 : ℕ) * 2800 * (2475 * 3168 * 4400 * 7200) = 21954240000 ^ 2 := by
  norm_num

/-- In subtraction-free form, the right weighted difference is `-539*T_h`. -/
theorem reciprocal_right_weighted_identity (n d h : ℕ) :
    (2 * 1232) * (n + (h + 2475) * d) =
      (693 + 1232) * (n + (h + 2475 + 693) * d) + 539 * (n + h * d) := by
  ring

/-- Reversing the right weights gives left weighted difference `539*T_h`. -/
theorem reciprocal_left_reversed_identity {n d h : ℕ} (hroom : 7200 ≤ h) :
    1386 * (n + (h - 7200 + 2800) * d) =
      847 * (n + (h - 7200) * d) + 539 * (n + h * d) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hroom
  simp only [Nat.add_sub_cancel_left]
  ring

/-- The canonical harmonic weights on the left are `32/11` times the reversed
right weights, so their positive difference is `1568*T_h`. -/
theorem reciprocal_left_weighted_identity {n d h : ℕ} (hroom : 7200 ≤ h) :
    (2800 + 1232) * (n + (h - 7200 + 2800) * d) =
      (2 * 1232) * (n + (h - 7200) * d) + 1568 * (n + h * d) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hroom
  simp only [Nat.add_sub_cancel_left]
  ring

private theorem eleven_factorization_eq_zero {p : ℕ} (hp : p ≠ 11) :
    (11 : ℕ).factorization p = 0 := by
  simp [Nat.Prime.factorization (by norm_num : Nat.Prime 11), Ne.symm hp]

private theorem ordinary_offset_factorization_even {p : ℕ} (hp : p ≠ 11) :
    ((7 : ℕ).factorization p + (7 : ℕ).factorization p +
      (11 : ℕ).factorization p + (18 : ℕ).factorization p +
      (25 : ℕ).factorization p + (32 : ℕ).factorization p) % 2 = 0 := by
  have hv := congrArg (fun m : ℕ => m.factorization p) ordinary_offsets_product
  simp (disch := norm_num) only [Nat.factorization_mul, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv
  rw [eleven_factorization_eq_zero hp] at hv ⊢
  omega

private theorem reciprocal_offset_factorization_even (p : ℕ) :
    ((693 : ℕ).factorization p + (2800 : ℕ).factorization p +
      (2475 : ℕ).factorization p + (3168 : ℕ).factorization p +
      (4400 : ℕ).factorization p + (7200 : ℕ).factorization p) % 2 = 0 := by
  have hv := congrArg (fun m : ℕ => m.factorization p) reciprocal_twisted_product
  simp (disch := norm_num) only [Nat.factorization_mul, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv
  omega

private theorem reciprocal_twist_factorization_even {p : ℕ} (hp : p ≠ 11) :
    ((693 : ℕ).factorization p + (2800 : ℕ).factorization p) % 2 = 0 := by
  have hv := congrArg (fun m : ℕ => m.factorization p) reciprocal_twist
  simp (disch := norm_num) only [Nat.factorization_mul, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv
  rw [eleven_factorization_eq_zero hp] at hv
  omega

private theorem dist_add (h c : ℕ) : Nat.dist (h + c) h = c := by
  unfold Nat.dist
  omega

private theorem ordinary_nonconstant {n d a : ℕ} (hd : 0 < d) :
    (2 * 7) * (n + a * d) ≠ (7 + 7) * (n + (a + 7) * d) := by
  intro he
  nlinarith

/-- A common anchor makes the nonzero rows equal to distance rows. Zero rows
are handled separately, only through the parity of the twist. -/
private theorem harmonic_contradiction {n d k q h a x y z : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ 2) (hh : h < k)
    (hmax : ∀ p : ℕ, p.Prime → p < k → ¬ p ∣ d →
      ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hb : a + x + y + z < k)
    (hcross : 3 * (x + y) * (y + z) = 4 * y * (x + y + z))
    (hD : (2 * y) * (n + a * d) ≠ (x + y) * (n + (a + x) * d))
    (ha : a ≠ h) (hab : a + x ≠ h) (hac : a + x + y ≠ h)
    (hae : a + x + y + z ≠ h)
    (hnonzero : ∀ p : ℕ, p.Prime → p < k → ¬ p ∣ d →
      (x.factorization p + z.factorization p + (Nat.dist a h).factorization p +
        (Nat.dist (a + x) h).factorization p +
        (Nat.dist (a + x + y) h).factorization p +
        (Nat.dist (a + x + y + z) h).factorization p) % 2 = 0)
    (hzero : ∀ p : ℕ, p.Prime → p < k → p ∣ d →
      (x.factorization p + z.factorization p) % 2 = 0) : False := by
  obtain ⟨p, hp, hpk, hodd⟩ :=
    harmonic_small_prime_obstruction hn hd hnd heq hx hy hz hb hcross hD
  by_cases hpd : p ∣ d
  · have hv (i : ℕ) := factorization_eq_zero_of_prime_dvd_difference hnd hp hpd i
    simp only [hv, add_zero] at hodd
    have heven := hzero p hp hpk hpd
    omega
  · have hv (i : ℕ) (hi : i < k) (hih : i ≠ h) :=
      maximal_anchor_factorization hn hp hpd hh (hmax p hp hpk hpd) hi hih
    rw [hv a (by omega) ha, hv (a + x) (by omega) hab,
      hv (a + x + y) (by omega) hac, hv (a + x + y + z) hb hae] at hodd
    have heven := hnonzero p hp hpk hpd
    omega

/-- The right-hand ordinary or reciprocal quadruple excludes a common anchor
whenever all offsets through `7200` fit to its right. -/
theorem no_common_anchor_of_right_room {n d k q h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ 2) (hh : h < k)
    (hmax : ∀ p : ℕ, p.Prime → p < k → ¬ p ∣ d →
      ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p)
    (hroom : h + 7200 < k) : False := by
  by_cases h11 : 11 ∣ d
  · refine harmonic_contradiction hn hd hnd heq hh hmax
      (a := h + 11) (x := 7) (y := 7) (z := 7)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
      (ordinary_nonconstant hd) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · intro p _ _ hpd
      have hp11 : p ≠ 11 := by rintro rfl; exact hpd h11
      simpa [Nat.add_assoc, dist_add] using ordinary_offset_factorization_even hp11
    · intro p _ _ _
      omega
  · have hD : (2 * 1232) * (n + (h + 2475) * d) ≠
        (693 + 1232) * (n + (h + 2475 + 693) * d) := by
      have hid := reciprocal_right_weighted_identity n d h
      have hpos : 0 < 539 * (n + h * d) := by positivity
      apply ne_of_gt
      rw [hid]
      exact Nat.lt_add_of_pos_right hpos
    refine harmonic_contradiction hn hd hnd heq hh hmax
      (a := h + 2475) (x := 693) (y := 1232) (z := 2800)
      (by norm_num) (by norm_num) (by norm_num) (by omega)
      reciprocal_cross_ratios.1 hD (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · intro p _ _ _
      simpa [Nat.add_assoc, dist_add] using reciprocal_offset_factorization_even p
    · intro p _ _ hpd
      have hp11 : p ≠ 11 := by rintro rfl; exact h11 hpd
      exact reciprocal_twist_factorization_even hp11

/-- The left-hand sorted quadruples have indices
`h-32,h-25,h-18,h-11` or `h-7200,h-4400,h-3168,h-2475`. -/
theorem no_common_anchor_of_left_room {n d k q h : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ 2) (hh : h < k)
    (hmax : ∀ p : ℕ, p.Prime → p < k → ¬ p ∣ d →
      ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p)
    (hroom : 7200 ≤ h) : False := by
  by_cases h11 : 11 ∣ d
  · refine harmonic_contradiction hn hd hnd heq hh hmax
      (a := h - 32) (x := 7) (y := 7) (z := 7)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
      (ordinary_nonconstant hd) (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · intro p _ _ hpd
      have hp11 : p ≠ 11 := by rintro rfl; exact hpd h11
      rw [show Nat.dist (h - 32) h = 32 by unfold Nat.dist; omega,
        show Nat.dist (h - 32 + 7) h = 25 by unfold Nat.dist; omega,
        show Nat.dist (h - 32 + 7 + 7) h = 18 by unfold Nat.dist; omega,
        show Nat.dist (h - 32 + 7 + 7 + 7) h = 11 by unfold Nat.dist; omega]
      simpa only [add_comm, add_left_comm, add_assoc] using
        ordinary_offset_factorization_even hp11
    · intro p _ _ _
      omega
  · have hD : (2 * 1232) * (n + (h - 7200) * d) ≠
        (2800 + 1232) * (n + (h - 7200 + 2800) * d) := by
      have hid := reciprocal_left_weighted_identity (n := n) (d := d) hroom
      have hpos : 0 < 1568 * (n + h * d) := by positivity
      apply ne_of_lt
      rw [hid]
      exact Nat.lt_add_of_pos_right hpos
    refine harmonic_contradiction hn hd hnd heq hh hmax
      (a := h - 7200) (x := 2800) (y := 1232) (z := 693)
      (by norm_num) (by norm_num) (by norm_num) (by omega)
      reciprocal_cross_ratios.2 hD (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · intro p _ _ _
      rw [show Nat.dist (h - 7200) h = 7200 by unfold Nat.dist; omega,
        show Nat.dist (h - 7200 + 2800) h = 4400 by unfold Nat.dist; omega,
        show Nat.dist (h - 7200 + 2800 + 1232) h = 3168 by unfold Nat.dist; omega,
        show Nat.dist (h - 7200 + 2800 + 1232 + 693) h = 2475 by unfold Nat.dist; omega]
      simpa only [add_comm, add_left_comm, add_assoc] using
        reciprocal_offset_factorization_even p
    · intro p _ _ hpd
      have hp11 : p ≠ 11 := by rintro rfl; exact h11 hpd
      simpa only [add_comm] using reciprocal_twist_factorization_even hp11

/-- Conditional uniform exclusion: no single index maximizes every small-prime
valuation outside the zero rows `p ∣ d`. No synchronization of independently
chosen prime anchors is assumed or deduced from the product equation. -/
theorem no_common_maximal_anchor {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1) (hk : 14401 ≤ k)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ 2) :
    ¬ ∃ h < k, ∀ p : ℕ, p.Prime → p < k → ¬ p ∣ d →
      ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p := by
  rintro ⟨h, hh, hmax⟩
  by_cases hroom : h + 7200 < k
  · exact no_common_anchor_of_right_room hn hd hnd heq hh hmax hroom
  · exact no_common_anchor_of_left_room hn hd hnd heq hh hmax (by omega)

/-- Equivalently, every proposed anchor fails at some nonzero small-prime row. -/
theorem exists_small_prime_not_maximized {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : n.gcd d = 1) (hk : 14401 ≤ k)
    (heq : (∏ i ∈ Finset.range k, (n + i * d)) = q ^ 2) (h : ℕ) (hh : h < k) :
    ∃ p : ℕ, p.Prime ∧ p < k ∧ ¬ p ∣ d ∧
      ∃ i < k, (n + h * d).factorization p < (n + i * d).factorization p := by
  have hnot : ¬ (∀ p : ℕ, p.Prime → p < k → ¬ p ∣ d →
      ∀ i < k, (n + i * d).factorization p ≤ (n + h * d).factorization p) := by
    intro hmax
    exact no_common_maximal_anchor hn hd hnd hk heq ⟨h, hh, hmax⟩
  push Not at hnot
  exact hnot

end Erdos672CommonAnchor
