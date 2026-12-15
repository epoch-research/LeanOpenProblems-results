import FormalConjecturesUtil

/-!
Partial results on Erdős problem 406.  This file does not assume either the
finiteness theorem or its disproof.
-/

set_option maxRecDepth 8192

namespace Erdos406Partial

open scoped BigOperators

lemma three_pow_mod_eight (d : ℕ) : 3 ^ d % 8 = 1 ∨ 3 ^ d % 8 = 3 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

/-- Every 3^d + 1 with d ≥ 2 has an odd factor and cannot divide a power of four. -/
theorem three_pow_add_one_not_dvd_four_pow (d m : ℕ) (hd : 2 ≤ d) :
    ¬ (3 ^ d + 1 ∣ 4 ^ m) := by
  intro h
  have heq : 4 ^ m = 2 ^ (2 * m) := by
    rw [pow_mul]
    norm_num
  rw [heq] at h
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hpow : 9 ≤ 3 ^ d := by
    simpa using (Nat.pow_le_pow_right (n := 3) (by decide) hd)
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hklt : k < 3 := by omega
    interval_cases k <;> norm_num at hk <;> omega
  have h8 : 8 ∣ 2 ^ k := by
    simpa using (Nat.pow_dvd_pow 2 hk3 : 2 ^ 3 ∣ 2 ^ k)
  have h8' : 8 ∣ 3 ^ d + 1 := by rw [hk]; exact h8
  have hmod : (3 ^ d + 1) % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp h8'
  rcases three_pow_mod_eight d with ht | ht <;> omega


def digitCount (s : Finset ℕ) (d r : ℕ) : ℕ :=
  (s.filter fun i => i % (2 * d) = r).card

/-- If all opposed residue counts balance, the sum is divisible by 3^d + 1. -/
theorem balanced_support_divisible (s : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (hbal : ∀ r < d, digitCount s d r = digitCount s d (r + d)) :
    3 ^ d + 1 ∣ ∑ i ∈ s, 3 ^ i := by
  let N := 3 ^ d + 1
  let R := ZMod N
  have hneg : (3 : R) ^ d = -1 := by
    have hzero' : (3 : R) ^ d + 1 = 0 := by
      calc
        (3 : R) ^ d + 1 = ((3 ^ d + 1 : ℕ) : R) := by norm_cast
        _ = 0 := ZMod.natCast_self _
    exact eq_neg_of_add_eq_zero_left hzero'
  have hperiod : (3 : R) ^ (2 * d) = 1 := by
    rw [show 2 * d = d + d by omega, pow_add, hneg]
    ring
  have hpow (i : ℕ) : (3 : R) ^ i = (3 : R) ^ (i % (2 * d)) := by
    have hi : i = i % (2 * d) + (2 * d) * (i / (2 * d)) := (Nat.mod_add_div i (2*d)).symm
    conv_lhs => rw [hi]
    rw [pow_add, pow_mul, hperiod, one_pow, mul_one]
  let f : ℕ → R := fun r => (digitCount s d r : R) * (3 : R) ^ r
  have hgroup : (∑ i ∈ s, (3 : R) ^ i) = ∑ r ∈ Finset.range (2 * d), f r := by
    calc
      (∑ i ∈ s, (3 : R) ^ i) =
          ∑ r ∈ Finset.range (2 * d), ∑ i ∈ s with i % (2 * d) = r, (3 : R) ^ i := by
        symm
        apply Finset.sum_fiberwise_of_maps_to
        intro i hi
        exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      _ = ∑ r ∈ Finset.range (2 * d), f r := by
        apply Finset.sum_congr rfl
        intro r hr
        calc
          (∑ i ∈ s with i % (2 * d) = r, (3 : R) ^ i) =
              ∑ _i ∈ s with _i % (2 * d) = r, (3 : R) ^ r := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            rw [hpow, hi']
          _ = f r := by simp [f, digitCount, nsmul_eq_mul]
  have hzero : (∑ r ∈ Finset.range (2 * d), f r) = 0 := by
    rw [show 2 * d = d + d by omega, Finset.sum_range_add]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro r hr
    have hcount := hbal r (Finset.mem_range.mp hr)
    dsimp only [f]
    rw [show d + r = r + d by omega, ← hcount, pow_add, hneg]
    ring
  apply (ZMod.natCast_eq_zero_iff (∑ i ∈ s, 3 ^ i) N).mp
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  exact hgroup.trans hzero

/-- The full ternary support of a power of four cannot be balanced in every
    pair of residue classes separated by d, for any d ≥ 2. -/
theorem power_four_support_unbalanced (s : Finset ℕ) (d m : ℕ) (hd : 2 ≤ d)
    (hs : (∑ i ∈ s, 3 ^ i) = 4 ^ m) :
    ∃ r < d, digitCount s d r ≠ digitCount s d (r + d) := by
  classical
  by_contra h
  have hbal : ∀ r < d, digitCount s d r = digitCount s d (r + d) := by
    intro r hr
    by_contra hne
    exact h ⟨r, hr, hne⟩
  have hdiv := balanced_support_divisible s d (by omega) hbal
  rw [hs] at hdiv
  exact three_pow_add_one_not_dvd_four_pow d m hd hdiv



lemma geom_split (h u : ℕ) :
    (∑ j ∈ Finset.range (2 * u), 3 ^ (h * j)) =
      (1 + 3 ^ (h * u)) * ∑ j ∈ Finset.range u, 3 ^ (h * j) := by
  rw [show 2 * u = u + u by omega, Finset.sum_range_add]
  calc
    (∑ j ∈ Finset.range u, 3 ^ (h * j)) +
        (∑ j ∈ Finset.range u, 3 ^ (h * (u + j))) =
        (∑ j ∈ Finset.range u, 3 ^ (h * j)) +
          3 ^ (h * u) * (∑ j ∈ Finset.range u, 3 ^ (h * j)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.mul_add, pow_add]
    _ = _ := by ring

lemma geom_parity (h t : ℕ) :
    (∑ j ∈ Finset.range t, 3 ^ (h * j)) % 2 = t % 2 := by
  have hb : (3 : ℕ) ≡ 1 [MOD 2] := by decide
  have hmod : (∑ j ∈ Finset.range t, 3 ^ (h * j)) ≡
      (∑ _j ∈ Finset.range t, (1 : ℕ)) [MOD 2] := by
    apply Nat.ModEq.sum
    intro j hj
    simpa using hb.pow (h * j)
  simpa [Nat.ModEq] using hmod

/-- A single arithmetic progression of ternary 1-digits gives only 1 or 4. -/
theorem geom_support_class (h t m : ℕ) (hh : 0 < h)
    (hs : (∑ j ∈ Finset.range t, 3 ^ (h * j)) = 4 ^ m) :
    (t = 1 ∧ m = 0) ∨ (h = 1 ∧ t = 2 ∧ m = 1) := by
  by_cases hm : m = 0
  · subst m
    have htpos : 0 < t := by
      by_contra hn
      have : t = 0 := by omega
      subst t
      norm_num at hs
    have htlt : t < 2 := by
      by_contra hn
      have hsub : Finset.range 2 ⊆ Finset.range t := Finset.range_mono (by omega)
      have hle : (∑ j ∈ Finset.range 2, 3 ^ (h * j)) ≤
          ∑ j ∈ Finset.range t, 3 ^ (h * j) := Finset.sum_le_sum_of_subset hsub
      have hp : 3 ≤ 3 ^ h := by
        simpa using (Nat.pow_le_pow_right (n := 3) (by decide) hh)
      norm_num [Finset.sum_range_succ] at hle hs
      omega
    left
    omega
  · have htpos : 0 < t := by
      by_contra hn
      have : t = 0 := by omega
      subst t
      simp only [Finset.sum_range_zero] at hs
      have hp : 0 < 4 ^ m := pow_pos (by decide) _
      omega
    have h4mod : 4 ^ m % 2 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod]
      simp
    have hpar := geom_parity h t
    rw [hs, h4mod] at hpar
    have ht : t % 2 = 0 := by omega
    have htsplit : t = 2 * (t / 2) := by omega
    have hu : 0 < t / 2 := by omega
    have hfact := geom_split h (t / 2)
    rw [← htsplit] at hfact
    have hdiv : 3 ^ (h * (t / 2)) + 1 ∣ 4 ^ m := by
      rw [← hs, hfact]
      refine ⟨∑ j ∈ Finset.range (t / 2), 3 ^ (h * j), ?_⟩
      ring
    have hdlt : h * (t / 2) < 2 := by
      by_contra hn
      exact three_pow_add_one_not_dvd_four_pow _ m (by omega) hdiv
    have hp : h * (t / 2) = 1 := by
      have hpos : 0 < h * (t / 2) := Nat.mul_pos hh hu
      omega
    have hh1 : h = 1 := Nat.eq_one_of_mul_eq_one_right hp
    have hu1 : t / 2 = 1 := Nat.eq_one_of_mul_eq_one_left hp
    have ht1 : t = 2 := by omega
    subst h
    subst t
    right
    refine ⟨rfl, rfl, ?_⟩
    apply Nat.pow_right_injective (a := 4) (by decide)
    norm_num [Finset.sum_range_succ] at hs ⊢
    omega


def Cantor (n : ℕ) : Prop := Nat.digits 3 n ⊆ [0, 1]

lemma cantor_mod (n : ℕ) (h : Cantor n) : n % 3 ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hd : n % 3 ∈ Nat.digits 3 n := by
      rw [Nat.digits_eq_cons_digits_div (by decide) hn]
      simp
    have hh := h hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
    omega

lemma cantor_power_two_is_power_four (n : ℕ) (hp : n.isPowerOfTwo) (hc : Cantor n) :
    ∃ m, n = 4 ^ m := by
  obtain ⟨k, rfl⟩ := hp
  have hmod := cantor_mod _ hc
  have hpow : 4 ^ (k / 2) % 3 = 1 := by
    have hbase : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hp := hbase.pow (k / 2)
    simpa [Nat.ModEq] using hp
  have hsplit : k = k % 2 + 2 * (k / 2) := (Nat.mod_add_div k 2).symm
  have heq : 2 ^ k = 2 ^ (k % 2) * 4 ^ (k / 2) := by
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_mul]
    norm_num
  have hk : k % 2 = 0 := by
    by_contra hn
    have hr : k % 2 = 1 := by omega
    rw [heq, Nat.mul_mod, hpow] at hmod
    norm_num [hr] at hmod
  refine ⟨k / 2, ?_⟩
  rw [heq, hk]
  norm_num

theorem erdos_406_finite_iff_exponents_finite :
    {n : ℕ | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1]}.Finite ↔
      {m : ℕ | Cantor (4 ^ m)}.Finite := by
  let S : Set ℕ := {n | n.isPowerOfTwo ∧ Cantor n}
  let T : Set ℕ := {m | Cantor (4 ^ m)}
  have himage : (fun m : ℕ => 4 ^ m) '' T = S := by
    ext n
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨⟨2 * m, ?_⟩, hm⟩
      rw [pow_mul]
      norm_num
    · rintro ⟨hp, hc⟩
      obtain ⟨m, rfl⟩ := cantor_power_two_is_power_four n hp hc
      exact ⟨m, hc, rfl⟩
  change S.Finite ↔ T.Finite
  constructor
  · intro hS
    apply Set.Finite.of_finite_image ?_ (Nat.pow_right_injective (a := 4) (by decide)).injOn
    rw [himage]
    exact hS
  · intro hT
    rw [← himage]
    exact hT.image _


lemma cantor_div (n : ℕ) (h : Cantor n) : Cantor (n / 3) := by
  by_cases hn : n = 0
  · simp [Cantor, hn]
  · intro d hd
    apply h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    simp [hd]

lemma cantor_div_pow (n k : ℕ) (h : Cantor n) : Cantor (n / 3 ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hh := cantor_div (n / 3 ^ k) ih
    simpa only [pow_succ, Nat.div_div_eq_div_mul] using hh

/-- For v ≥ 1, the normalized 3-adic unit of 4^(3^v) is 7 modulo 9. -/
lemma power_three_form (w : ℕ) :
    ∃ t : ℕ, 4 ^ (3 ^ (w + 1)) = 1 + 3 ^ (w + 2) * (7 + 9 * t) := by
  induction w with
  | zero =>
    refine ⟨0, ?_⟩
    norm_num
  | succ w ih =>
    obtain ⟨t, ht⟩ := ih
    let q := 7 + 9 * t
    refine ⟨t + 3 ^ w * q ^ 2 + 3 * (3 ^ w) ^ 2 * q ^ 3, ?_⟩
    have hp : 4 ^ (3 ^ (w + 2)) = (4 ^ (3 ^ (w + 1))) ^ 3 := by
      rw [← pow_mul]
      congr 1
    have hA : 3 ^ (w + 2) = 9 * 3 ^ w := by
      rw [pow_add]
      norm_num
      ring
    have hB : 3 ^ (w + 3) = 27 * 3 ^ w := by
      rw [pow_add]
      norm_num
      ring
    rw [show w.succ + 1 = w + 2 by omega,
      show w.succ + 2 = w + 3 by omega, hp, ht, hA, hB]
    dsimp only [q]
    ring

lemma unit_power_form (B s u : ℕ) :
    ∃ r : ℕ, (1 + 9 * B * (7 + 9 * s)) ^ u =
      1 + 9 * B * (7 * u + 9 * r) := by
  induction u with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ u ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + s + B * (7 * u + 9 * r) * (7 + 9 * s), ?_⟩
    rw [pow_succ, hr]
    ring

lemma power_three_unit_form (w u : ℕ) :
    ∃ r : ℕ, 4 ^ (3 ^ (w + 1) * u) =
      1 + 3 ^ (w + 2) * (7 * u + 9 * r) := by
  obtain ⟨s, hs⟩ := power_three_form w
  have hA : 3 ^ (w + 2) = 9 * 3 ^ w := by
    rw [pow_add]
    norm_num
    ring
  rw [pow_mul, hs, hA]
  exact unit_power_form (3 ^ w) s u

/-- For a 3-adically primitive unit u, both first significant digits force u mod 9. -/
theorem exponent_three_unit_mod_nine (w u : ℕ) (hu : u % 3 ≠ 0)
    (h : Cantor (4 ^ (3 ^ (w + 1) * u))) : u % 9 = 4 ∨ u % 9 = 7 := by
  obtain ⟨r, hr⟩ := power_three_unit_form w u
  have hpos : 0 < 3 ^ (w + 2) := pow_pos (by decide) _
  have hA : 3 ^ (w + 2) = 9 * 3 ^ w := by
    rw [pow_add]
    norm_num
    ring
  have hlarge : 1 < 3 ^ (w + 2) := by
    have hp : 0 < 3 ^ w := pow_pos (by decide) _
    omega
  have hdiv : 4 ^ (3 ^ (w + 1) * u) / 3 ^ (w + 2) = 7 * u + 9 * r := by
    rw [hr, Nat.add_comm 1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlarge]
    omega
  have hdiv' : 4 ^ (3 ^ (w + 1) * u) / 3 ^ (w + 3) = (7 * u + 9 * r) / 3 := by
    rw [show 3 ^ (w + 3) = 3 ^ (w + 2) * 3 by
      rw [show w + 3 = (w + 2) + 1 by omega, pow_succ]]
    rw [← Nat.div_div_eq_div_mul, hdiv]
  have h0 := cantor_mod _ (cantor_div_pow _ (w + 2) h)
  have h1 := cantor_mod _ (cantor_div_pow _ (w + 3) h)
  rw [hdiv] at h0
  rw [hdiv'] at h1
  have hu9 : u % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases hU : u % 9 <;> omega



/-- The normalized 3-adic unit stabilizes to 16 modulo 81 for v ≥ 3. -/
lemma power_three_form_eighty_one (w : ℕ) :
    ∃ t : ℕ, 4 ^ (3 ^ (w + 3)) = 1 + 3 ^ (w + 4) * (16 + 81 * t) := by
  induction w with
  | zero =>
    refine ⟨2745678785167, ?_⟩
    norm_num
  | succ w ih =>
    obtain ⟨t, ht⟩ := ih
    let q := 16 + 81 * t
    refine ⟨t + 3 ^ w * q ^ 2 + 27 * (3 ^ w) ^ 2 * q ^ 3, ?_⟩
    have hp : 4 ^ (3 ^ (w + 4)) = (4 ^ (3 ^ (w + 3))) ^ 3 := by
      rw [← pow_mul]
      congr 1
    have hA : 3 ^ (w + 4) = 81 * 3 ^ w := by
      rw [pow_add]
      norm_num
      ring
    have hB : 3 ^ (w + 5) = 243 * 3 ^ w := by
      rw [pow_add]
      norm_num
      ring
    rw [show w.succ + 3 = w + 4 by omega,
      show w.succ + 4 = w + 5 by omega, hp, ht, hA, hB]
    dsimp only [q]
    ring

lemma unit_power_form_eighty_one (B s u : ℕ) :
    ∃ r : ℕ, (1 + 81 * B * (16 + 81 * s)) ^ u =
      1 + 81 * B * (16 * u + 81 * r) := by
  induction u with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ u ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + s + B * (16 * u + 81 * r) * (16 + 81 * s), ?_⟩
    rw [pow_succ, hr]
    ring

lemma power_three_unit_form_eighty_one (w u : ℕ) :
    ∃ r : ℕ, 4 ^ (3 ^ (w + 3) * u) =
      1 + 3 ^ (w + 4) * (16 * u + 81 * r) := by
  obtain ⟨s, hs⟩ := power_three_form_eighty_one w
  have hA : 3 ^ (w + 4) = 81 * 3 ^ w := by
    rw [pow_add]
    norm_num
    ring
  rw [pow_mul, hs, hA]
  exact unit_power_form_eighty_one (3 ^ w) s u

/-- A nonoverlapping low block followed by a ternary 2 rules out Cantor membership. -/
lemma digit_two_block (n a j r low t : ℕ) (ha : a < 3 ^ j) (hlo : low < 3 ^ r)
    (hn : n = a + 3 ^ j * (low + 2 * 3 ^ r + 3 ^ (r + 1) * t)) : ¬ Cantor n := by
  intro h
  have hsmall : a + 3 ^ j * low < 3 ^ (j + r) := by
    rw [pow_add]
    calc
      a + 3 ^ j * low < 3 ^ j + 3 ^ j * low := Nat.add_lt_add_right ha _
      _ = 3 ^ j * (low + 1) := by ring
      _ ≤ 3 ^ j * 3 ^ r := Nat.mul_le_mul_left _ (by omega)
  have hrepr : n = 3 ^ (j + r) * (2 + 3 * t) + (a + 3 ^ j * low) := by
    rw [hn, pow_add, pow_succ]
    ring
  have hbad : n / 3 ^ (j + r) % 3 = 2 := by
    rw [hrepr, Nat.mul_add_div (pow_pos (by decide) _), Nat.div_eq_of_lt hsmall]
    omega
  have hm := cantor_mod _ (cantor_div_pow _ (j + r) h)
  omega

/-- A second infinite family of exponents, now forced by the fourth tail digit. -/
theorem no_power_three_four_mod_eighty_one (w k : ℕ) :
    ¬ Cantor (4 ^ (3 ^ (w + 3) * (4 + 81 * k))) := by
  obtain ⟨r, hr⟩ := power_three_unit_form_eighty_one w (4 + 81 * k)
  have ha : 1 < 3 ^ (w + 4) := by
    have hp : 0 < 3 ^ w := pow_pos (by decide) _
    have hA : 3 ^ (w + 4) = 81 * 3 ^ w := by rw [pow_add]; norm_num; ring
    omega
  apply digit_two_block _ 1 (w + 4) 3 10 (16 * k + r) ha (by norm_num)
  rw [hr]
  norm_num
  ring

/-- A 3-adic ray leaving the known solution exponent 1 is excluded. -/
theorem no_one_plus_large_power_three (w : ℕ) :
    ¬ Cantor (4 ^ (1 + 3 ^ (w + 3))) := by
  obtain ⟨t, ht⟩ := power_three_form_eighty_one w
  have ha : 4 < 3 ^ (w + 4) := by
    have hp : 0 < 3 ^ w := pow_pos (by decide) _
    have hA : 3 ^ (w + 4) = 81 * 3 ^ w := by rw [pow_add]; norm_num; ring
    omega
  apply digit_two_block _ 4 (w + 4) 3 10 (4 * t) ha (by norm_num)
  rw [pow_add, ht]
  norm_num
  ring

/-- A 3-adic ray leaving the known solution exponent 4 is excluded. -/
theorem no_four_plus_large_power_three (w : ℕ) :
    ¬ Cantor (4 ^ (4 + 3 ^ (w + 5))) := by
  obtain ⟨t, ht⟩ := power_three_form_eighty_one (w + 2)
  have ht' : 4 ^ (3 ^ (w + 5)) = 1 + 3 ^ (w + 6) * (16 + 81 * t) := by
    simpa only [show w + 2 + 3 = w + 5 by omega,
      show w + 2 + 4 = w + 6 by omega] using ht
  have ha : 256 < 3 ^ (w + 6) := by
    have hp : 0 < 3 ^ w := pow_pos (by decide) _
    have hA : 3 ^ (w + 6) = 729 * 3 ^ w := by rw [pow_add]; norm_num; ring
    omega
  apply digit_two_block _ 256 (w + 6) 2 1 (151 + 768 * t) ha (by norm_num)
  rw [pow_add, ht']
  norm_num
  ring


/-- The digit at position j + 1 is 2 whenever this equality holds. -/
lemma seven_form_not_cantor (n j t : ℕ) (hn : n = 1 + 3 ^ j * (7 + 9 * t)) :
    ¬ Cantor n := by
  intro h
  have hpos : 0 < 3 ^ j := pow_pos (by decide) _
  have hpow : 3 ^ (j + 1) = 3 ^ j * 3 := by rw [pow_succ]
  have hsmall : 1 + 3 ^ j < 3 ^ (j + 1) := by omega
  have hrepr : n = 3 ^ (j + 1) * (2 + 3 * t) + (1 + 3 ^ j) := by
    rw [hn, hpow]
    ring
  have hbad : n / 3 ^ (j + 1) % 3 = 2 := by
    rw [hrepr, Nat.mul_add_div (pow_pos (by decide) _), Nat.div_eq_of_lt hsmall]
    omega
  have hm := cantor_mod _ (cantor_div_pow _ (j + 1) h)
  omega

/-- An infinite family of exponents excluded by a forced ternary digit 2. -/
theorem no_power_three_one_mod_nine (w k : ℕ) :
    ¬ Cantor (4 ^ (3 ^ (w + 1) * (1 + 9 * k))) := by
  obtain ⟨r, hr⟩ := power_three_unit_form w (1 + 9 * k)
  apply seven_form_not_cantor _ (w + 2) (7 * k + r)
  rw [hr]
  ring

/-- Every 4^(3^v), v ≥ 1, has a ternary digit 2 at position v + 2. -/
theorem no_power_three_exponent (w : ℕ) : ¬ Cantor (4 ^ (3 ^ (w + 1))) := by
  simpa using no_power_three_one_mod_nine w 0


lemma cantor_all (n : ℕ) (h : Cantor n) :
    (Nat.digits 3 n).all (fun d => d ≤ 1) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro d hd
  have hh := h hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  omega

lemma cantor_of_all (n : ℕ) (h : (Nat.digits 3 n).all (fun d => d ≤ 1) = true) : Cantor n := by
  intro d hd
  have hh := (List.all_eq_true.mp h) d hd
  simp only [decide_eq_true_eq] at hh
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

lemma not_cantor_of_all_false (n : ℕ)
    (h : (Nat.digits 3 n).all (fun d => d ≤ 1) = false) : ¬ Cantor n := by
  intro hn
  have ht := cantor_all n hn
  rw [h] at ht
  contradiction

/-- Along the ray 3^v, only v = 0 produces a solution. -/
theorem three_power_class (v : ℕ) : Cantor (4 ^ (3 ^ v)) ↔ v = 0 := by
  cases v with
  | zero =>
    constructor
    · intro _
      rfl
    · intro _
      apply cantor_of_all
      decide
  | succ w =>
    have h := no_power_three_exponent w
    simpa only [Nat.succ_eq_add_one, Nat.succ_ne_zero, iff_false] using h


/-- Along the ray 1 + 3^v, only v = 1 produces a solution. -/
theorem one_plus_three_power_class (v : ℕ) :
    Cantor (4 ^ (1 + 3 ^ v)) ↔ v = 1 := by
  constructor
  · intro h
    by_contra hv
    by_cases hsmall : v < 3
    · interval_cases v <;> first
      | exact not_cantor_of_all_false _ (by decide) h
      | exact hv rfl
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 3 := ⟨v - 3, by omega⟩
      exact no_one_plus_large_power_three w h
  · rintro rfl
    apply cantor_of_all
    decide

/-- No exponent on the ray 4 + 3^v produces a solution. -/
theorem no_four_plus_three_power (v : ℕ) : ¬ Cantor (4 ^ (4 + 3 ^ v)) := by
  intro h
  by_cases hsmall : v < 5
  · interval_cases v <;> exact not_cantor_of_all_false _ (by decide) h
  · obtain ⟨w, rfl⟩ : ∃ w, v = w + 5 := ⟨v - 5, by omega⟩
    exact no_four_plus_large_power_three w h

/-- Along the ray 4 * 3^v, only v = 0 produces a solution. -/
theorem four_times_three_power_class (v : ℕ) :
    Cantor (4 ^ (4 * 3 ^ v)) ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    by_cases hsmall : v < 3
    · interval_cases v <;> first
      | exact not_cantor_of_all_false _ (by decide) h
      | exact hv rfl
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 3 := ⟨v - 3, by omega⟩
      have hbad := no_power_three_four_mod_eighty_one w 0
      simp only [mul_zero, add_zero] at hbad
      rw [Nat.mul_comm 4 (3 ^ (w + 3))] at h
      exact hbad h
  · rintro rfl
    apply cantor_of_all
    decide


/-- A finite, closed set of non-Cantor carries for a ternary multiplication. -/
def CarryTrap (M : ℕ) (S : Finset ℕ) : Prop :=
  ∀ c ∈ S, ((Nat.digits 3 c).all (fun d => d ≤ 1) = false) ∧
    (c % 3 ≤ 1 → c / 3 ∈ S) ∧
    ((M + c) % 3 ≤ 1 → (M + c) / 3 ∈ S)

lemma no_trap_carry (M : ℕ) (S : Finset ℕ) (hS : CarryTrap M S)
    (x c : ℕ) (hc : c ∈ S) (hx : Cantor x) (hy : Cantor (M * x + c)) : False := by
  induction x using Nat.strong_induction_on generalizing c with
  | h x ih =>
    obtain ⟨hbad, hzero, hone⟩ := hS c hc
    by_cases hx0 : x = 0
    · have hall := cantor_all c (by simpa [hx0] using hy)
      rw [hbad] at hall
      contradiction
    · have hxm := cantor_mod x hx
      have hym := cantor_mod (M * x + c) hy
      have hxd := cantor_div x hx
      have hyd := cantor_div (M * x + c) hy
      have hlt : x / 3 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)
      have hxsplit : x = x % 3 + 3 * (x / 3) := by omega
      have hexp : M * x + c = (M * (x / 3)) * 3 + (M * (x % 3) + c) := by
        conv_lhs => rw [hxsplit]
        ring
      have hmod : (M * x + c) % 3 = (M * (x % 3) + c) % 3 := by
        rw [hexp]
        omega
      have hdiv : (M * x + c) / 3 = M * (x / 3) + (M * (x % 3) + c) / 3 := by
        rw [hexp]
        omega
      have hvalid : (M * (x % 3) + c) % 3 ≤ 1 := by
        rw [← hmod]
        exact hym
      have hnext : (M * (x % 3) + c) / 3 ∈ S := by
        have hr : x % 3 = 0 ∨ x % 3 = 1 := by omega
        rcases hr with hr | hr
        · simp only [hr, mul_zero, zero_add]
          apply hzero
          simpa only [hr, mul_zero, zero_add] using hvalid
        · simp only [hr, mul_one]
          apply hone
          simpa only [hr, mul_one] using hvalid
      apply ih (x / 3) hlt ((M * (x % 3) + c) / 3) hnext hxd
      simpa only [hdiv] using hyd

/-- Any closed, nonaccepting carry trap certifies a globally forbidden ratio. -/
theorem cantor_mul_of_trap (M : ℕ) (S : Finset ℕ) (hS : CarryTrap M S)
    (hstart : M / 3 ∈ S) (n : ℕ) (hn : Cantor n) (hmul : Cantor (M * n)) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn0
    have hnm := cantor_mod n hn
    have hnd := cantor_div n hn
    have hmd := cantor_div (M * n) hmul
    have hlt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
    have hsplit : n = n % 3 + 3 * (n / 3) := by omega
    have hexp : M * n = (M * (n / 3)) * 3 + M * (n % 3) := by
      conv_lhs => rw [hsplit]
      ring
    have hdiv : (M * n) / 3 = M * (n / 3) + (M * (n % 3)) / 3 := by
      rw [hexp]
      omega
    have hr : n % 3 = 0 ∨ n % 3 = 1 := by omega
    rcases hr with hr | hr
    · have heq : (M * n) / 3 = M * (n / 3) := by
        simpa only [hr, mul_zero, Nat.zero_div, add_zero] using hdiv
      have he := ih (n / 3) hlt hnd (by simpa [heq] using hmd)
      omega
    · have heq : (M * n) / 3 = M * (n / 3) + M / 3 := by
        simpa only [hr, mul_one] using hdiv
      exact no_trap_carry M S hS (n / 3) (M / 3) hstart hnd (by simpa [heq] using hmd)

def trap16 : Finset ℕ := {2, 5, 6, 7}

lemma trap16_closed : CarryTrap 16 trap16 := by
  unfold CarryTrap
  decide

lemma trap16_start : 16 / 3 ∈ trap16 := by decide

/- The 180 reachable carries for multiplication by 4096, after its first 1. -/
set_option maxRecDepth 8192 in
def trap4096 : Finset ℕ := {
  2, 6, 7, 8, 17, 19, 22, 23, 24, 25, 51, 52,
  53, 56, 57, 58, 67, 68, 69, 70, 73, 75, 152, 154,
  157, 158, 159, 160, 169, 170, 171, 174, 175, 176, 202, 203,
  204, 205, 208, 210, 219, 220, 221, 225, 227, 455, 456, 457,
  461, 463, 472, 474, 478, 479, 480, 506, 508, 511, 512, 513,
  514, 523, 524, 525, 528, 529, 530, 607, 609, 612, 613, 614,
  615, 624, 626, 629, 630, 631, 632, 657, 658, 659, 660, 663,
  665, 674, 675, 676, 677, 680, 682, 1365, 1366, 1367, 1368, 1371,
  1373, 1382, 1383, 1384, 1388, 1390, 1416, 1418, 1422, 1423, 1424, 1433,
  1435, 1438, 1439, 1440, 1441, 1517, 1519, 1523, 1525, 1534, 1536, 1540,
  1541, 1542, 1568, 1569, 1570, 1573, 1574, 1575, 1576, 1584, 1585, 1586,
  1587, 1590, 1591, 1592, 1820, 1821, 1822, 1823, 1826, 1828, 1837, 1838,
  1839, 1840, 1843, 1845, 1871, 1873, 1877, 1879, 1888, 1890, 1893, 1894,
  1895, 1896, 1972, 1973, 1974, 1978, 1980, 1989, 1991, 1995, 1996, 1997,
  2023, 2025, 2028, 2029, 2030, 2031, 2040, 2041, 2042, 2045, 2046, 2047
}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma trap4096_closed : CarryTrap 4096 trap4096 := by
  unfold CarryTrap
  decide

set_option maxRecDepth 8192 in
lemma trap4096_start : 4096 / 3 ∈ trap4096 := by decide

/-- No positive Cantor integer remains Cantor after multiplication by 4096. -/
theorem cantor_mul_4096 (n : ℕ) (hn : Cantor n) (hmul : Cantor (4096 * n)) : n = 0 := by
  exact cantor_mul_of_trap 4096 trap4096 trap4096_closed trap4096_start n hn hmul



lemma bad_carries_not_cantor (c : ℕ)
    (hc : c = 2 ∨ c = 5 ∨ c = 6 ∨ c = 7) : ¬ Cantor c := by
  intro h
  rcases hc with rfl | rfl | rfl | rfl <;>
    have h₁ := cantor_mod _ h <;>
    have h₂ := cantor_mod _ (cantor_div _ h) <;>
    norm_num at *

lemma no_16_carry (x : ℕ) (c : ℕ)
    (hc : c = 2 ∨ c = 5 ∨ c = 6 ∨ c = 7)
    (hx : Cantor x) (hy : Cantor (16 * x + c)) : False := by
  induction x using Nat.strong_induction_on generalizing c with
  | h x ih =>
    by_cases hx0 : x = 0
    · have hbad := bad_carries_not_cantor c hc
      apply hbad
      simpa [hx0] using hy
    · have hxm := cantor_mod x hx
      have hym := cantor_mod (16 * x + c) hy
      have hxd := cantor_div x hx
      have hyd := cantor_div (16 * x + c) hy
      have hlt : x / 3 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)
      have hxrem : x % 3 = 0 ∨ x % 3 = 1 := by omega
      have hstep : (16 * x + c) / 3 = 16 * (x / 3) + 2 ∨
          (16 * x + c) / 3 = 16 * (x / 3) + 5 ∨
          (16 * x + c) / 3 = 16 * (x / 3) + 6 ∨
          (16 * x + c) / 3 = 16 * (x / 3) + 7 := by
        rcases hc with rfl | rfl | rfl | rfl <;>
          rcases hxrem with hr | hr <;> omega
      rcases hstep with h | h | h | h
      · exact ih (x / 3) hlt 2 (by omega) hxd (by simpa [h] using hyd)
      · exact ih (x / 3) hlt 5 (by omega) hxd (by simpa [h] using hyd)
      · exact ih (x / 3) hlt 6 (by omega) hxd (by simpa [h] using hyd)
      · exact ih (x / 3) hlt 7 (by omega) hxd (by simpa [h] using hyd)

/-- A positive integer and 16 times it cannot both use only 0 and 1 in base 3. -/
theorem cantor_mul_sixteen (n : ℕ) (hn : Cantor n) (hmul : Cantor (16 * n)) : n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra hn0
    have hnm := cantor_mod n hn
    have hnd := cantor_div n hn
    have hmd := cantor_div (16 * n) hmul
    have hlt : n / 3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
    have hr : n % 3 = 0 ∨ n % 3 = 1 := by omega
    rcases hr with hr | hr
    · have heq : (16 * n) / 3 = 16 * (n / 3) := by omega
      have he := ih (n / 3) hlt hnd (by simpa [heq] using hmd)
      omega
    · have heq : (16 * n) / 3 = 16 * (n / 3) + 5 := by omega
      exact no_16_carry (n / 3) 5 (by omega) hnd (by simpa [heq] using hmd)

/-- Two powers of four whose exponents differ by 2 cannot both be solutions. -/
theorem no_exponent_gap_two (m : ℕ) (h : Cantor (4 ^ m)) : ¬ Cantor (4 ^ (m + 2)) := by
  intro h'
  have heq : 4 ^ (m + 2) = 16 * 4 ^ m := by
    rw [pow_add]
    norm_num
    omega
  have hz := cantor_mul_sixteen (4 ^ m) h (by simpa [heq] using h')
  have hp : 0 < 4 ^ m := pow_pos (by decide) m
  omega

/-- Two powers of four whose exponents differ by 6 cannot both be solutions. -/
theorem no_exponent_gap_six (m : ℕ) (h : Cantor (4 ^ m)) : ¬ Cantor (4 ^ (m + 6)) := by
  intro h'
  have heq : 4 ^ (m + 6) = 4096 * 4 ^ m := by
    rw [pow_add]
    norm_num
    omega
  have hz := cantor_mul_4096 (4 ^ m) h (by simpa [heq] using h')
  have hp : 0 < 4 ^ m := pow_pos (by decide) m
  omega


end Erdos406Partial
