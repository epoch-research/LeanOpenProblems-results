/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Valuations

/-!
# Saturation of an anchored power-free twist

This formalizes the elementary saturation argument in Sections 1--3 of
`arithmetic_descent_latest.md`.

* `projective_classification_four` and `projective_power_class_separation_ratio`
  give the rational projective power-class statements.
* `anchored_twist_saturation` works for any positive anchored power-free
  decomposition; `canonical_twist_saturation` specializes to `powerResidue`.
* `canonical_twist_saturation_int` allows signed integral roots.
* `canonical_twist_content_four_square` gives the exceptional content bound.
* `canonical_marked_normalization` and `canonical_marked_primitive_AP` preserve
  the marked perfect-power product under primitive normalization.

Root primitivity is expressed prime by prime, with no finset gcd convention.
All term values are unbounded. The only finite tables are the eight residues of
squares modulo eight, checked by kernel `decide`. The five-term obstruction is
proved from the endpoint identities, not a finite truncation of AP values.

No perfect-power product hypothesis is used for saturation or projective
separation. Differences are natural and may even be zero; thus positive
increasing APs are included. These results do not settle Erdős problem 672,
or assert the existence of a new root tuple.
-/

namespace Erdos672Saturation

open Erdos672Valuations

/-- Two primitive progressions have a common unit position among `0,1,2`
at every odd prime. -/
theorem odd_prime_common_unit {n d N D p : ℕ}
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ i < 3, ¬ p ∣ n + i * d ∧ ¬ p ∣ N + i * D := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ht : ∀ {i j : ℕ}, i < 3 → j < 3 → p ∣ n + i * d → p ∣ n + j * d → i = j :=
    fun hi hj => large_divisor_dvd_at_most_one hnd hp3 hi hj
  have hs : ∀ {i j : ℕ}, i < 3 → j < 3 → p ∣ N + i * D → p ∣ N + j * D → i = j :=
    fun hi hj => large_divisor_dvd_at_most_one hND hp3 hi hj
  by_contra h
  push Not at h
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have t01 : ¬ (p ∣ n + 0 * d ∧ p ∣ n + 1 * d) := by
    rintro ⟨ha, hb⟩; have := ht (by omega) (by omega) ha hb; omega
  have t02 : ¬ (p ∣ n + 0 * d ∧ p ∣ n + 2 * d) := by
    rintro ⟨ha, hb⟩; have := ht (by omega) (by omega) ha hb; omega
  have t12 : ¬ (p ∣ n + 1 * d ∧ p ∣ n + 2 * d) := by
    rintro ⟨ha, hb⟩; have := ht (by omega) (by omega) ha hb; omega
  have s01 : ¬ (p ∣ N + 0 * D ∧ p ∣ N + 1 * D) := by
    rintro ⟨ha, hb⟩; have := hs (by omega) (by omega) ha hb; omega
  have s02 : ¬ (p ∣ N + 0 * D ∧ p ∣ N + 2 * D) := by
    rintro ⟨ha, hb⟩; have := hs (by omega) (by omega) ha hb; omega
  have s12 : ¬ (p ∣ N + 1 * D ∧ p ∣ N + 2 * D) := by
    rintro ⟨ha, hb⟩; have := hs (by omega) (by omega) ha hb; omega
  tauto

/-- Primitivity excludes simultaneous evenness. -/
theorem primitive_parity {n d : ℕ} (h : n.gcd d = 1) :
    n % 2 = 1 ∨ d % 2 = 1 := by
  have hh : ¬ (2 ∣ n ∧ 2 ∣ d) := by
    rintro ⟨hn, hd⟩
    have := Nat.dvd_gcd hn hd
    rw [h] at this
    norm_num at this
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero] at hh
  omega

/-- With no common odd position, primitive progressions have odd differences
and opposite starting parity. Only the first two positions are needed. -/
theorem opposite_parity {n d N D : ℕ}
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1)
    (h : ∀ i < 2, ¬ ((n + i * d) % 2 = 1 ∧ (N + i * D) % 2 = 1)) :
    d % 2 = 1 ∧ D % 2 = 1 ∧ n % 2 + N % 2 = 1 := by
  have := primitive_parity hnd
  have := primitive_parity hND
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
  omega

/-- An odd-step progression hits `2 mod 4` in its first four positions. -/
theorem exists_two_mod_four {n d : ℕ} (hd : d % 2 = 1) :
    ∃ i < 4, (n + i * d) % 4 = 2 := by
  by_contra h
  push Not at h
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
  omega

/-- The exact valuation of a positive number congruent to two modulo four. -/
theorem factorization_two_of_mod_four {m : ℕ} (hm : 0 < m) (h : m % 4 = 2) :
    m.factorization 2 = 1 := by
  have h2 : 2 ∣ m := by omega
  have h4 : ¬ 2 ^ 2 ∣ m := by norm_num; omega
  have hlow := Nat.prime_two.factorization_pos_of_dvd (ne_of_gt hm) h2
  have hhigh := (Nat.prime_two.pow_dvd_iff_le_factorization (ne_of_gt hm)).not.mp h4
  omega

/-- Four-term local projective separation. A common valuation shift is zero
modulo `l`, except possibly the odd dyadic shift for `l = 2`. -/
theorem four_term_shift {n d N D l e p : ℕ}
    (hn : 0 < n) (hN : 0 < N) (hnd : n.gcd d = 1) (hND : N.gcd D = 1)
    (hl : 2 ≤ l) (hp : p.Prime)
    (hshift : ∀ i < 4, (n + i * d).factorization p % l =
      (e + (N + i * D).factorization p) % l) :
    e % l = 0 ∨ (p = 2 ∧ l = 2 ∧ e % l = 1) := by
  by_cases hp2 : p = 2
  · subst p
    by_cases hc : ∃ i < 4, ¬ 2 ∣ n + i * d ∧ ¬ 2 ∣ N + i * D
    · obtain ⟨i, hi, ht, hs⟩ := hc
      have hh := hshift i hi
      rw [Nat.factorization_eq_zero_of_not_dvd ht,
        Nat.factorization_eq_zero_of_not_dvd hs] at hh
      exact Or.inl (by simpa using hh.symm)
    · have hpar : ∀ i < 2,
          ¬ ((n + i * d) % 2 = 1 ∧ (N + i * D) % 2 = 1) := by
        intro i hi ⟨ht, hs⟩
        apply hc
        exact ⟨i, by omega, by omega, by omega⟩
      obtain ⟨hd, hD, hstarts⟩ := opposite_parity hnd hND hpar
      have comp (i : ℕ) : (n + i * d) % 2 + (N + i * D) % 2 = 1 := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, hd, hD, Nat.mul_one]
        omega
      obtain ⟨i, hi, hti⟩ := exists_two_mod_four (n := n) hd
      obtain ⟨j, hj, hsj⟩ := exists_two_mod_four (n := N) hD
      have hsi : ¬ 2 ∣ N + i * D := by have := comp i; omega
      have htj : ¬ 2 ∣ n + j * d := by have := comp j; omega
      have hvi := factorization_two_of_mod_four (term_pos hn i) hti
      have hvj := factorization_two_of_mod_four (term_pos hN j) hsj
      have he1 := hshift i hi
      have he2 := hshift j hj
      rw [hvi, Nat.factorization_eq_zero_of_not_dvd hsi, Nat.add_zero] at he1
      rw [Nat.factorization_eq_zero_of_not_dvd htj, hvj] at he2
      have hel : 1 % l = 1 := Nat.mod_eq_of_lt (by omega)
      rw [hel] at he1
      rw [Nat.add_mod, ← he1, hel] at he2
      norm_num only [Nat.zero_mod, Nat.reduceAdd] at he2
      have hle := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_of_mod_eq_zero he2.symm)
      right
      exact ⟨rfl, by omega, by omega⟩
  · obtain ⟨i, hi, ht, hs⟩ := odd_prime_common_unit hnd hND hp hp2
    have hh := hshift i (by omega)
    rw [Nat.factorization_eq_zero_of_not_dvd ht,
      Nat.factorization_eq_zero_of_not_dvd hs] at hh
    exact Or.inl (by simpa using hh.symm)

/-- The three square residues modulo eight, for arbitrary natural numbers. -/
theorem square_mod_eight (a : ℕ) :
    a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have table : ∀ r : Fin 8,
      r.val ^ 2 % 8 = 0 ∨ r.val ^ 2 % 8 = 1 ∨ r.val ^ 2 % 8 = 4 := by decide
  have h := table ⟨a % 8, Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.pow_mod, Nat.mod_mod] using h

/-- Odd squares are one modulo eight. -/
theorem odd_square_mod_eight {a : ℕ} (ha : a % 2 = 1) : a ^ 2 % 8 = 1 := by
  have table : ∀ r : Fin 8, r.val % 2 = 1 → r.val ^ 2 % 8 = 1 := by decide
  have h := table ⟨a % 8, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  simpa only [Nat.pow_mod, Nat.mod_mod] using h

/-- An odd multiple of a number `4 mod 8` is not twice a square. -/
theorem not_four_mod_eight {a b z : ℕ} (hb : b % 2 = 1)
    (h : a * b = 2 * z ^ 2) : a % 8 ≠ 4 := by
  intro ha
  have hs := square_mod_eight z
  have hm := congrArg (fun x => x % 8) h
  rw [Nat.mul_mod, ha, Nat.mul_mod (2 : ℕ)] at hm
  have hb8 : b % 8 % 2 = 1 := by omega
  rcases hs with hs | hs | hs <;> rw [hs] at hm <;> omega

/-- The five-term dyadic obstruction, with the even-starting progression
named first. The endpoint units are `7` and `5` modulo eight. -/
theorem even_odd_five_obstruction {e f o g : ℕ}
    (he : e % 2 = 0) (hf : f % 2 = 1) (ho : o % 2 = 1) (hg : g % 2 = 1)
    (h : ∀ i < 5, ∃ z : ℕ, (e + i * f) * (o + i * g) = 2 * z ^ 2) : False := by
  have hno (i : ℕ) (hi : i < 5) (hie : i % 2 = 0) : (e + i * f) % 8 ≠ 4 := by
    obtain ⟨z, hz⟩ := h i hi
    apply not_four_mod_eight (z := z) (b := o + i * g) _ hz
    simp [Nat.add_mod, Nat.mul_mod, ho, hg, hie]
  have h0 := hno 0 (by omega) (by decide)
  have h2 := hno 2 (by omega) (by decide)
  have h4 := hno 4 (by omega) (by decide)
  simp only [Nat.zero_mul, Nat.add_zero] at h0
  have hmid : (e + 2 * f) % 8 = 0 := by omega
  have hmid_sq : (e + 2 * f) ^ 2 % 32 = 0 := by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hmid
    rw [ht, mul_pow]
    omega
  have hf_sq := odd_square_mod_eight hf
  have h4f : (4 * f ^ 2) % 32 = 4 := by omega
  have hid : (e + 2 * f) ^ 2 = e * (e + 4 * f) + 4 * f ^ 2 := by ring
  rw [hid, Nat.add_mod, h4f] at hmid_sq
  have hend : (e * (e + 4 * f)) % 32 = 28 := by omega
  have ho_sq := odd_square_mod_eight ho
  have hog : (o * g) % 2 = 1 := by rw [Nat.mul_mod, ho, hg]
  have h4og : (4 * (o * g)) % 8 = 4 := by omega
  have hodd : (o * (o + 4 * g)) % 8 = 5 := by
    rw [show o * (o + 4 * g) = o ^ 2 + 4 * (o * g) by ring,
      Nat.add_mod, ho_sq, h4og]
  obtain ⟨z0, hz0⟩ := h 0 (by omega)
  obtain ⟨z4, hz4⟩ := h 4 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hz0
  have hmul : (e * (e + 4 * f)) * (o * (o + 4 * g)) = 4 * (z0 * z4) ^ 2 := by
    calc
      _ = (e * o) * ((e + 4 * f) * (o + 4 * g)) := by ring
      _ = _ := by rw [hz0, hz4]; ring
  obtain ⟨a, ha⟩ : 4 ∣ e * (e + 4 * f) := by omega
  rw [ha] at hend hmul
  have ha8 : a % 8 = 7 := by omega
  have heq : a * (o * (o + 4 * g)) = (z0 * z4) ^ 2 := by nlinarith [hmul]
  have heq8 := congrArg (fun x => x % 8) heq
  rw [Nat.mul_mod, ha8, hodd] at heq8
  have := square_mod_eight (z0 * z4)
  omega

/-- No two primitive five-term natural progressions have all termwise
products twice a square. This is an exact local theorem, not a bounded search. -/
theorem five_term_twice_square_obstruction {n d N D : ℕ}
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1)
    (h : ∀ i < 5, ∃ z : ℕ, (n + i * d) * (N + i * D) = 2 * z ^ 2) : False := by
  have hpar : ∀ i < 2,
      ¬ ((n + i * d) % 2 = 1 ∧ (N + i * D) % 2 = 1) := by
    intro i hi ⟨ht, hs⟩
    obtain ⟨z, hz⟩ := h i (by omega)
    have hm := congrArg (fun x => x % 2) hz
    simp [Nat.mul_mod, ht, hs] at hm
  obtain ⟨hd, hD, hstarts⟩ := opposite_parity hnd hND hpar
  by_cases hn : n % 2 = 0
  · exact even_odd_five_obstruction hn hd (by omega) hD h
  · apply even_odd_five_obstruction (e := N) (f := D) (o := n) (g := d)
      (by omega) hD (by omega) hd
    intro i hi
    obtain ⟨z, hz⟩ := h i hi
    exact ⟨z, by simpa only [Nat.mul_comm] using hz⟩

/-- A positive integral common power class whose prime exponents are less
than `l` is trivial, apart from the four-term dyadic square possibility. -/
theorem bounded_shift_eq_one_or_two {n d N D l c : ℕ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c)
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1) (hl : 2 ≤ l)
    (hbound : ∀ p, p.Prime → c.factorization p < l)
    (hshift : ∀ p, p.Prime → ∀ i < 4,
      (n + i * d).factorization p % l =
        (c.factorization p + (N + i * D).factorization p) % l) :
    c = 1 ∨ (l = 2 ∧ c = 2) := by
  have hclass (p : ℕ) (hp : p.Prime) :
      c.factorization p = 0 ∨ (p = 2 ∧ l = 2 ∧ c.factorization p = 1) := by
    have hh := four_term_shift hn hN hnd hND hl hp (hshift p hp)
    rwa [Nat.mod_eq_of_lt (hbound p hp)] at hh
  by_cases hc2 : c.factorization 2 = 0
  · left
    apply Nat.eq_of_factorization_eq (ne_of_gt hc) (by decide)
    intro p
    simp only [Nat.factorization_one, Finsupp.zero_apply]
    by_cases hp : p.Prime
    · rcases hclass p hp with hh | ⟨rfl, _, hh⟩
      · exact hh
      · omega
    · exact Nat.factorization_eq_zero_of_not_prime c hp
  · obtain ⟨_, hl2, hv2⟩ := (hclass 2 Nat.prime_two).resolve_left hc2
    refine Or.inr ⟨hl2, ?_⟩
    apply Nat.eq_of_factorization_eq (ne_of_gt hc) (by decide)
    intro p
    by_cases hp2 : p = 2
    · subst p
      simpa only [Nat.prime_two.factorization_self] using hv2
    · have hz : c.factorization p = 0 := by
        by_cases hp : p.Prime
        · rcases hclass p hp with hh | hh
          · exact hh
          · exact (hp2 hh.1).elim
        · exact Nat.factorization_eq_zero_of_not_prime c hp
      simpa [Nat.prime_two.factorization, hp2] using hz

/-- Exact normalization identity, valid even for zero difference. -/
theorem gcd_mul_normalized_term (u E i : ℕ) :
    u + i * E = u.gcd E * (u / u.gcd E + i * (E / u.gcd E)) := by
  rw [Nat.mul_add, Nat.mul_left_comm (u.gcd E) i,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left u E),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right u E)]

/-- Valuation of a positive coefficient times a positive power. -/
theorem factorization_mul_pow {a x : ℕ} (ha : 0 < a) (hx : 0 < x) (l p : ℕ) :
    (a * x ^ l).factorization p = a.factorization p + l * x.factorization p := by
  simp [Nat.factorization_mul (ne_of_gt ha) (pow_ne_zero _ (ne_of_gt hx))]

/-- Integral saturation up to the only possible four-term exception.
`A` need not be defined canonically: an anchored positive power-free
decomposition suffices. Root primitivity is stated prime by prime. -/
theorem anchored_twist_content {n d u E k l : ℕ} {A X Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hA : ∀ i < k, 0 < A i) (hX : ∀ i < k, 0 < X i) (hY : ∀ i < k, 0 < Y i)
    (hanchor : ∀ i < k, n + i * d = A i * X i ^ l)
    (hfree : ∀ i < k, ∀ p, p.Prime → (A i).factorization p < l)
    (hnew : ∀ i < k, u + i * E = A i * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i) :
    u.gcd E = 1 ∨ (l = 2 ∧ u.gcd E = 2) := by
  let c := u.gcd E
  let N := u / c
  let D := E / c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left E hu
  have hN : 0 < N := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u E)) hc
  have hND : N.gcd D = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hu
  have hnorm (i : ℕ) : u + i * E = c * (N + i * D) := gcd_mul_normalized_term u E i
  have hval (i : ℕ) (hi : i < k) (p : ℕ) :
      c.factorization p + (N + i * D).factorization p =
        (A i).factorization p + l * (Y i).factorization p := by
    have hh := congrArg (fun m : ℕ => m.factorization p) (hnew i hi)
    rw [hnorm, Nat.factorization_mul (ne_of_gt hc) (ne_of_gt (term_pos hN i)),
      Finsupp.add_apply, factorization_mul_pow (hA i hi) (hY i hi)] at hh
    exact hh
  apply bounded_shift_eq_one_or_two hn hN hc hnd hND hl
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := hprimitive p hp
    have hh := hval i hi p
    rw [Nat.factorization_eq_zero_of_not_dvd hpi, Nat.mul_zero, Nat.add_zero] at hh
    have := hfree i hi p hp
    omega
  · intro p _ i hi
    have hik : i < k := by omega
    rw [hanchor i hik, factorization_mul_pow (hA i hik) (hX i hik), hval i hik p]
    simp [Nat.add_mod]

/-- If a square is twice a natural number, that natural number is twice a
square. No rational-square integrality lemma is needed. -/
theorem twice_mul_eq_square {a w : ℕ} (h : 2 * a = w ^ 2) :
    ∃ z : ℕ, a = 2 * z ^ 2 := by
  have hw : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow (h ▸ dvd_mul_right 2 a)
  obtain ⟨z, rfl⟩ := hw
  exact ⟨z, by nlinarith [h]⟩

/-- Primitive root tuples on an anchored power-free twist give primitive
integral progressions for `k ≥ 5, l ≥ 2` or `k ≥ 4, l ≥ 3`.
The differences can even be zero; strict positive differences are included. -/
theorem anchored_twist_saturation {n d u E k l : ℕ} {A X Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrange : 5 ≤ k ∨ 3 ≤ l)
    (hA : ∀ i < k, 0 < A i) (hX : ∀ i < k, 0 < X i) (hY : ∀ i < k, 0 < Y i)
    (hanchor : ∀ i < k, n + i * d = A i * X i ^ l)
    (hfree : ∀ i < k, ∀ p, p.Prime → (A i).factorization p < l)
    (hnew : ∀ i < k, u + i * E = A i * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i) : u.gcd E = 1 := by
  rcases anchored_twist_content hn hu hnd hk hl hA hX hY hanchor hfree hnew hprimitive
    with hh | ⟨hl2, hc2⟩
  · exact hh
  · have hk5 : 5 ≤ k := by omega
    subst l
    exfalso
    have hprim : (u / 2).gcd (E / 2) = 1 := by
      simpa only [hc2] using (Nat.gcd_div_gcd_div_gcd_of_pos_left (m := E) hu)
    apply five_term_twice_square_obstruction hnd hprim
    intro i hi
    have hik : i < k := by omega
    have hnrm := gcd_mul_normalized_term u E i
    rw [hc2] at hnrm
    apply twice_mul_eq_square (w := A i * X i * Y i)
    calc
      2 * ((n + i * d) * (u / 2 + i * (E / 2))) =
          (n + i * d) * (u + i * E) := by rw [hnrm]; ring
      _ = (A i * X i * Y i) ^ 2 := by rw [hanchor i hik, hnew i hik]; ring

/-- Positivity of a powered term forces positivity of its natural root. -/
theorem root_pos {u E a y l i : ℕ} (hu : 0 < u) (hl : 0 < l)
    (h : u + i * E = a * y ^ l) : 0 < y := by
  by_contra hy
  have hy0 : y = 0 := by omega
  rw [hy0, zero_pow (ne_of_gt hl), Nat.mul_zero] at h
  omega

/-- Canonical four-term content classification. The root condition is exactly
that no prime divides every root; no finset gcd convention is required. -/
theorem canonical_twist_content {n d u E k l : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hnew : ∀ i < k, u + i * E = powerResidue l (n + i * d) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i) :
    u.gcd E = 1 ∨ (l = 2 ∧ u.gcd E = 2) := by
  exact anchored_twist_content hn hu hnd hk hl
    (fun _ _ => powerResidue_pos _ _) (fun _ _ => powerQuotient_pos _ _)
    (fun i hi => root_pos hu (by omega) (hnew i hi))
    (fun i _ => eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l)
    (fun i _ p _ => powerResidue_factorization_lt (by omega) (n + i * d) p)
    hnew hprimitive

/-- Canonical primitive-twist saturation in the full nonexceptional range.
Both APs have positive terms. Natural differences may be zero, so this also
covers the requested positive increasing APs. -/
theorem canonical_twist_saturation {n d u E k l : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrange : 5 ≤ k ∨ 3 ≤ l)
    (hnew : ∀ i < k, u + i * E = powerResidue l (n + i * d) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i) : u.gcd E = 1 := by
  exact anchored_twist_saturation hn hu hnd hk hl hrange
    (fun _ _ => powerResidue_pos _ _) (fun _ _ => powerQuotient_pos _ _)
    (fun i hi => root_pos hu (by omega) (hnew i hi))
    (fun i _ => eq_powerResidue_mul_powerQuotient_pow (term_pos hn i) l)
    (fun i _ p _ => powerResidue_factorization_lt (by omega) (n + i * d) p)
    hnew hprimitive

/-- The main five-or-more-term form. -/
theorem canonical_twist_saturation_five {n d u E k l : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 5 ≤ k) (hl : 2 ≤ l)
    (hnew : ∀ i < k, u + i * E = powerResidue l (n + i * d) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i) : u.gcd E = 1 :=
  canonical_twist_saturation hn hu hnd (by omega) hl (Or.inl hk) hnew hprimitive

/-- Four or more terms suffice for exponent at least three. -/
theorem canonical_twist_saturation_four {n d u E k l : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 3 ≤ l)
    (hnew : ∀ i < k, u + i * E = powerResidue l (n + i * d) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i) : u.gcd E = 1 :=
  canonical_twist_saturation hn hu hnd hk (by omega) (Or.inr hl) hnew hprimitive

/-- The exceptional range has content one or two, not arbitrary content. -/
theorem canonical_twist_content_four_square {n d u E : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1)
    (hnew : ∀ i < 4, u + i * E = powerResidue 2 (n + i * d) * Y i ^ 2)
    (hprimitive : ∀ p, p.Prime → ∃ i < 4, ¬ p ∣ Y i) :
    u.gcd E = 1 ∨ u.gcd E = 2 := by
  rcases canonical_twist_content hn hu hnd (by omega) (by omega) hnew hprimitive
    with h | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

/-- Taking absolute values transports signed integral roots to natural roots.
The powered terms, not the individual signed roots, are assumed positive. -/
theorem integer_root_terms {n d u E k l : ℕ} {Y : ℕ → ℤ}
    (hnew : ∀ i < k, ((u + i * E : ℕ) : ℤ) =
      (powerResidue l (n + i * d) : ℤ) * Y i ^ l) :
    ∀ i < k, u + i * E = powerResidue l (n + i * d) * (Y i).natAbs ^ l := by
  intro i hi
  have hh := congrArg Int.natAbs (hnew i hi)
  simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] using hh

/-- Signed-integer-root version of the canonical saturation theorem.
Primitivity means that the absolute root values have no common prime divisor. -/
theorem canonical_twist_saturation_int {n d u E k l : ℕ} {Y : ℕ → ℤ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrange : 5 ≤ k ∨ 3 ≤ l)
    (hnew : ∀ i < k, ((u + i * E : ℕ) : ℤ) =
      (powerResidue l (n + i * d) : ℤ) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ (Y i).natAbs) : u.gcd E = 1 :=
  canonical_twist_saturation hn hu hnd hk hl hrange (integer_root_terms hnew) hprimitive

/-- Signed-integer-root version, including the four-term square exception. -/
theorem canonical_twist_content_int {n d u E k l : ℕ} {Y : ℕ → ℤ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hnew : ∀ i < k, ((u + i * E : ℕ) : ℤ) =
      (powerResidue l (n + i * d) : ℤ) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ (Y i).natAbs) :
    u.gcd E = 1 ∨ (l = 2 ∧ u.gcd E = 2) :=
  canonical_twist_content hn hu hnd hk hl (integer_root_terms hnew) hprimitive

/-- Multiplication of the marked coefficient relation by the root powers. -/
theorem marked_twist_product {u E k l B : ℕ} {A Y : ℕ → ℕ}
    (hnew : ∀ i < k, u + i * E = A i * Y i ^ l)
    (hmarked : (∏ i ∈ Finset.range k, A i) = B ^ l) :
    (∏ i ∈ Finset.range k, (u + i * E)) = (B * ∏ i ∈ Finset.range k, Y i) ^ l := by
  calc
    _ = ∏ i ∈ Finset.range k, A i * Y i ^ l := by
      apply Finset.prod_congr rfl
      intro i hi
      exact hnew i (Finset.mem_range.mp hi)
    _ = (∏ i ∈ Finset.range k, A i) * (∏ i ∈ Finset.range k, Y i) ^ l := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
    _ = _ := by rw [hmarked, mul_pow]

/-- For four terms, primitive normalization preserves a square product,
regardless of the content. The resulting square root is explicitly integral. -/
theorem normalized_four_square_product {u E q : ℕ} (hu : 0 < u)
    (hprod : (∏ i ∈ Finset.range 4, (u + i * E)) = q ^ 2) :
    u.gcd E ^ 2 ∣ q ∧
      (∏ i ∈ Finset.range 4, (u / u.gcd E + i * (E / u.gcd E))) =
        (q / u.gcd E ^ 2) ^ 2 := by
  let c := u.gcd E
  let P := ∏ i ∈ Finset.range 4, (u / c + i * (E / c))
  have hc : 0 < c := Nat.gcd_pos_of_pos_left E hu
  have heq : q ^ 2 = (c ^ 2) ^ 2 * P := by
    rw [← hprod]
    calc
      _ = ∏ i ∈ Finset.range 4, c * (u / c + i * (E / c)) := by
        apply Finset.prod_congr rfl
        intro i _
        exact gcd_mul_normalized_term u E i
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        change c ^ 4 * P = (c ^ 2) ^ 2 * P
        ring
  have hdiv : c ^ 2 ∣ q := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp ⟨P, heq⟩
  refine ⟨hdiv, ?_⟩
  change P = (q / c ^ 2) ^ 2
  rw [Nat.div_pow hdiv, heq, Nat.mul_div_cancel_left P (pow_pos (pow_pos hc 2) 2)]

/-- Clearing the denominator of a rational root gives the exact natural
valuation congruence; the root may have either sign. -/
theorem rational_power_shift {t s c l : ℕ} {z : ℚ}
    (ht : 0 < t) (hs : 0 < s) (hc : 0 < c) (hz : z ≠ 0)
    (h : (t : ℚ) = (c : ℚ) * (s : ℚ) * z ^ l) (p : ℕ) :
    t.factorization p % l = (c.factorization p + s.factorization p) % l := by
  have hclear : (t : ℚ) * (z.den : ℚ) ^ l =
      (c : ℚ) * (s : ℚ) * (z.num : ℚ) ^ l := by
    rw [h, mul_assoc, ← mul_pow, Rat.mul_den_eq_num]
  have hint : (t : ℤ) * (z.den : ℤ) ^ l =
      (c : ℤ) * (s : ℤ) * z.num ^ l := by exact_mod_cast hclear
  have hnat := congrArg Int.natAbs hint
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hnat
  have hnum : 0 < z.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hz)
  have hv := congrArg (fun m : ℕ => m.factorization p) hnat
  rw [factorization_mul_pow ht z.den_pos,
    factorization_mul_pow (Nat.mul_pos hc hs) hnum,
    Nat.factorization_mul (ne_of_gt hc) (ne_of_gt hs), Finsupp.add_apply] at hv
  have hm := congrArg (fun m : ℕ => m % l) hv
  simpa [Nat.add_mod] using hm

/-- Integral representatives of common projective power classes are powers,
or twice squares in the exceptional four-term square case. -/
theorem integral_projective_classification {n d N D k l c : ℕ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c)
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrel : ∀ i < k, ∃ z : ℚ, z ≠ 0 ∧
      ((n + i * d : ℕ) : ℚ) = (c : ℚ) * ((N + i * D : ℕ) : ℚ) * z ^ l) :
    (∃ r : ℕ, c = r ^ l) ∨ (l = 2 ∧ ∃ r : ℕ, c = 2 * r ^ 2) := by
  have hclass := bounded_shift_eq_one_or_two hn hN (powerResidue_pos l c) hnd hND hl
    (fun p _ => powerResidue_factorization_lt (by omega) c p) (by
      intro p _ i hi
      obtain ⟨z, hz, hzi⟩ := hrel i (by omega)
      have hh := rational_power_shift (term_pos hn i) (term_pos hN i) hc hz hzi p
      simpa only [factorization_powerResidue, Nat.add_mod, Nat.mod_mod] using hh)
  have heq := eq_powerResidue_mul_powerQuotient_pow hc l
  rcases hclass with hclass | ⟨hl2, hclass⟩
  · exact Or.inl ⟨powerQuotient l c, by simpa only [hclass, one_mul] using heq⟩
  · rw [hclass] at heq
    exact Or.inr ⟨hl2, powerQuotient l c, by simpa only [hl2] using heq⟩

/-- Multiplication by the `l`th power of the denominator makes a positive
rational number a positive integer, whenever `l > 0`. -/
theorem clear_positive_rational_class {c : ℚ} {l : ℕ} (hc : 0 < c) (hl : 0 < l) :
    ∃ C : ℕ, 0 < C ∧ (C : ℚ) = c * (c.den : ℚ) ^ l := by
  refine ⟨c.num.natAbs * c.den ^ (l - 1),
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (ne_of_gt hc)))
      (pow_pos c.den_pos _), ?_⟩
  have hnum : (c.num.natAbs : ℚ) = (c.num : ℚ) := by
    have hi : (c.num.natAbs : ℤ) = c.num := by
      rw [Int.natCast_natAbs, abs_of_pos (Rat.num_pos.mpr hc)]
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℚ)) hi
  push_cast
  rw [hnum, ← Rat.mul_den_eq_num c, mul_assoc, ← pow_succ',
    Nat.sub_add_cancel (by omega : 1 ≤ l)]

/-- Exact rational classification for four or more terms: the common power
class is trivial, or it is the class of two with exponent two. -/
theorem projective_classification_four {n d N D k l : ℕ} {c : ℚ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c)
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrel : ∀ i < k, ∃ z : ℚ, z ≠ 0 ∧
      ((n + i * d : ℕ) : ℚ) = c * ((N + i * D : ℕ) : ℚ) * z ^ l) :
    (∃ r : ℚ, c = r ^ l) ∨ (l = 2 ∧ ∃ r : ℚ, c = 2 * r ^ 2) := by
  obtain ⟨C, hC, hCe⟩ := clear_positive_rational_class hc (by omega : 0 < l)
  have hb : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  have hcleared : ∀ i < k, ∃ z : ℚ, z ≠ 0 ∧
      ((n + i * d : ℕ) : ℚ) = (C : ℚ) * ((N + i * D : ℕ) : ℚ) * z ^ l := by
    intro i hi
    obtain ⟨z, hz, heq⟩ := hrel i hi
    refine ⟨z / c.den, div_ne_zero hz hb, ?_⟩
    rw [heq, hCe, div_pow]
    field_simp
  rcases integral_projective_classification hn hN hC hnd hND hk hl hcleared
    with ⟨r, hr⟩ | ⟨hl2, r, hr⟩
  · left
    refine ⟨(r : ℚ) / c.den, ?_⟩
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero l hb)).mpr
    rw [← hCe, hr, Nat.cast_pow]
  · right
    refine ⟨hl2, (r : ℚ) / c.den, ?_⟩
    rw [hl2] at hCe
    rw [div_pow, ← mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hb)).mpr
    rw [← hCe, hr]
    push_cast
    rfl

/-- A termwise rational twice-square class gives natural twice-square
products. Rational-square integrality is used only at this exact point. -/
theorem rational_twice_square_product {t s : ℕ} {r z : ℚ}
    (h : (t : ℚ) = 2 * r ^ 2 * (s : ℚ) * z ^ 2) :
    ∃ w : ℕ, t * s = 2 * w ^ 2 := by
  have hsquare : IsSquare ((2 * (t * s) : ℕ) : ℚ) := by
    refine ⟨2 * r * (s : ℚ) * z, ?_⟩
    push_cast
    rw [h]
    ring
  obtain ⟨w, hw⟩ := Rat.isSquare_natCast_iff.mp hsquare
  apply twice_mul_eq_square (w := w)
  simpa only [pow_two] using hw

/-- Projective power-class separation for positive primitive APs.
A common rational `l`th-power class is trivial for five terms, or already
for four terms when `l ≥ 3`. No bound on any progression value is imposed. -/
theorem projective_power_class_separation {n d N D k l : ℕ} {c : ℚ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c)
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrange : 5 ≤ k ∨ 3 ≤ l)
    (hrel : ∀ i < k, ∃ z : ℚ, z ≠ 0 ∧
      ((n + i * d : ℕ) : ℚ) = c * ((N + i * D : ℕ) : ℚ) * z ^ l) :
    ∃ r : ℚ, c = r ^ l := by
  rcases projective_classification_four hn hN hc hnd hND hk hl hrel
    with hh | ⟨hl2, r, hr⟩
  · exact hh
  · have hk5 : 5 ≤ k := by omega
    subst l
    exfalso
    apply five_term_twice_square_obstruction hnd hND
    intro i hi
    obtain ⟨z, _, hz⟩ := hrel i (by omega)
    rw [hr] at hz
    exact rational_twice_square_product hz

/-- Ratio-form interface to projective separation, matching the usual
statement `Tᵢ / Sᵢ = c zᵢ^l`. -/
theorem projective_power_class_separation_ratio {n d N D k l : ℕ}
    {c : ℚ} {z : ℕ → ℚ}
    (hn : 0 < n) (hN : 0 < N) (hc : 0 < c)
    (hnd : n.gcd d = 1) (hND : N.gcd D = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrange : 5 ≤ k ∨ 3 ≤ l) (hz : ∀ i < k, z i ≠ 0)
    (hrel : ∀ i < k, ((n + i * d : ℕ) : ℚ) / ((N + i * D : ℕ) : ℚ) = c * z i ^ l) :
    ∃ r : ℚ, c = r ^ l := by
  apply projective_power_class_separation hn hN hc hnd hND hk hl hrange
  intro i hi
  refine ⟨z i, hz i hi, ?_⟩
  have hS : ((N + i * D : ℕ) : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (term_pos hN i)
  have hh := (div_eq_iff hS).mp (hrel i hi)
  rw [hh]
  ring

/-- The same canonical theorem with primewise coprimality as the root
primitivity interface. -/
theorem canonical_twist_saturation_coprime {n d u E k l : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hrange : 5 ≤ k ∨ 3 ≤ l)
    (hnew : ∀ i < k, u + i * E = powerResidue l (n + i * d) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, (Y i).Coprime p) : u.gcd E = 1 := by
  apply canonical_twist_saturation hn hu hnd hk hl hrange hnew
  intro p hp
  obtain ⟨i, hi, hcop⟩ := hprimitive p hp
  exact ⟨i, hi, hp.coprime_iff_not_dvd.mp hcop.symm⟩

/-- The marked relation survives primitive normalization throughout the
entire range `k ≥ 4, l ≥ 2`, including the four-term square exception.
The normalized product has an explicit integral root. -/
theorem canonical_marked_normalization {n d u E k l B : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hnd : n.gcd d = 1) (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hnew : ∀ i < k, u + i * E = powerResidue l (n + i * d) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i)
    (hmarked : (∏ i ∈ Finset.range k, powerResidue l (n + i * d)) = B ^ l) :
    (∏ i ∈ Finset.range k, (u / u.gcd E + i * (E / u.gcd E))) =
      ((B * ∏ i ∈ Finset.range k, Y i) / u.gcd E ^ (k / l)) ^ l := by
  have hraw := marked_twist_product hnew hmarked
  by_cases hrange : 5 ≤ k ∨ 3 ≤ l
  · have hc := canonical_twist_saturation hn hu hnd hk hl hrange hnew hprimitive
    simpa only [hc, one_pow, Nat.div_one] using hraw
  · have hk4 : k = 4 := by omega
    have hl2 : l = 2 := by omega
    subst k l
    exact (normalized_four_square_product hu hraw).2

/-- A positive increasing marked anchored twist yields an actual positive
primitive AP with a perfect-power product after division by its content.
This is a normalization theorem, not an existence theorem for new roots. -/
theorem canonical_marked_primitive_AP {n d u E k l B : ℕ} {Y : ℕ → ℕ}
    (hn : 0 < n) (hu : 0 < u) (hE : 0 < E) (hnd : n.gcd d = 1)
    (hk : 4 ≤ k) (hl : 2 ≤ l)
    (hnew : ∀ i < k, u + i * E = powerResidue l (n + i * d) * Y i ^ l)
    (hprimitive : ∀ p, p.Prime → ∃ i < k, ¬ p ∣ Y i)
    (hmarked : (∏ i ∈ Finset.range k, powerResidue l (n + i * d)) = B ^ l) :
    ∃ N D Q : ℕ, 0 < N ∧ 0 < D ∧ 0 < Q ∧ N.gcd D = 1 ∧
      (∀ i < k, u + i * E = u.gcd E * (N + i * D)) ∧
      (∏ i ∈ Finset.range k, (N + i * D)) = Q ^ l := by
  let c := u.gcd E
  let N := u / c
  let D := E / c
  let Q := (B * ∏ i ∈ Finset.range k, Y i) / c ^ (k / l)
  have hc : 0 < c := Nat.gcd_pos_of_pos_left E hu
  have hN : 0 < N := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u E)) hc
  have hD : 0 < D := Nat.div_pos (Nat.le_of_dvd hE (Nat.gcd_dvd_right u E)) hc
  have hprod : (∏ i ∈ Finset.range k, (N + i * D)) = Q ^ l :=
    canonical_marked_normalization hn hu hnd hk hl hnew hprimitive hmarked
  have hQ : 0 < Q := by
    have hpos : 0 < Q ^ l := by
      rw [← hprod]
      exact Finset.prod_pos (fun i _ => term_pos hN i)
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_pow (by omega : l ≠ 0)] at hpos
    omega
  exact ⟨N, D, Q, hN, hD, hQ, Nat.gcd_div_gcd_div_gcd_of_pos_left hu,
    fun i _ => gcd_mul_normalized_term u E i, hprod⟩

end Erdos672Saturation
