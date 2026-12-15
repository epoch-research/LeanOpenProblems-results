import FormalConjecturesUtil

/-!
# Elementary Reductions and Algebraic Criteria for Erdős Problem 242

This file establishes the reduction of the Erdős–Straus conjecture (`Erdos242.erdos_242`)
from general `n > 2` with strictly increasing denominators `1 ≤ x < y < z` to primes
`p ≡ 1 (mod 24)` without distinctness, as well as the core algebraic solution criteria.
-/

namespace Erdos242

/-- Predicate for `n` having a solution to the Erdős–Straus equation with strictly
increasing positive denominators `1 ≤ x < y < z`. -/
def HasStrictSol (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- Predicate for `n` having a solution to the Erdős–Straus equation with positive
denominators `1 ≤ x, y, z` (not necessarily distinct). -/
def HasPosSol (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z

/-- Clear-denominators characterization of `HasPosSol`. -/
lemma hasPosSol_iff_poly (n : ℕ) (hn : 1 ≤ n) :
    HasPosSol n ↔ ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      4 * x * y * z = n * (x * y + x * z + y * z) := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq : (4 : ℚ) * x * y * z = n * (x * y + x * z + y * z) := by
      calc
        (4 : ℚ) * x * y * z = (4 / n) * (n * x * y * z) := by field_simp
        _ = (1 / x + 1 / y + 1 / z) * (n * x * y * z) := by rw [heq]
        _ = n * (x * y + x * z + y * z) := by field_simp; ring
    exact_mod_cast hq
  · rintro ⟨x, y, z, hx, hy, hz, hpoly⟩
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hx0 : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hy0 : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz0 : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq : (4 : ℚ) * x * y * z = n * (x * y + x * z + y * z) := by exact_mod_cast hpoly
    rw [div_eq_iff hn0]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hx0 hy0) hz0)
    calc
      4 * ((x : ℚ) * y * z) = n * (x * y + x * z + y * z) := by linarith [hq]
      _ = (1 / (x : ℚ) + 1 / y + 1 / z) * n * (x * y * z) := by field_simp; ring

/-- Scaling lemma: if `m` has a strict solution and `k ≥ 1`, then `k * m` has a strict solution. -/
lemma hasStrictSol_mul_left {m : ℕ} (hm : HasStrictSol m) {k : ℕ} (hk : 1 ≤ k) :
    HasStrictSol (k * m) := by
  rcases hm with ⟨x, y, z, hx, hxy, hyz, heq⟩
  refine ⟨k * x, k * y, k * z, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos hk hx
  · exact Nat.mul_lt_mul_of_pos_left hxy hk
  · exact Nat.mul_lt_mul_of_pos_left hyz hk
  · have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    calc
      (4 : ℚ) / (k * m) = (1 / k) * (4 / m) := by ring
      _ = (1 / k) * (1 / x + 1 / y + 1 / z) := by rw [heq]
      _ = 1 / (k * x) + 1 / (k * y) + 1 / (k * z) := by ring

lemma hasStrictSol_three : HasStrictSol 3 := by
  refine ⟨1, 4, 12, by decide, by decide, by decide, ?_⟩
  norm_num

lemma hasStrictSol_four : HasStrictSol 4 := by
  refine ⟨2, 3, 6, by decide, by decide, by decide, ?_⟩
  norm_num

/-- Solution for `n = 2 * k` when `k ≥ 2` (covers all even `n > 2`). -/
lemma hasStrictSol_even (k : ℕ) (hk : 2 ≤ k) :
    HasStrictSol (2 * k) := by
  refine ⟨k, k + 1, k * (k + 1), by omega, by omega, by nlinarith, ?_⟩
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Solution for `n = 3 * t + 2` when `t ≥ 1` (covers all `n ≡ 2 (mod 3)` with `n > 2`). -/
lemma hasStrictSol_mod_three_eq_two (t : ℕ) (ht : 1 ≤ t) :
    HasStrictSol (3 * t + 2) := by
  refine ⟨t + 1, 3 * t + 2, (t + 1) * (3 * t + 2), by omega, by omega, by nlinarith, ?_⟩
  have ht1 : (t : ℚ) + 1 ≠ 0 := by positivity
  have ht2 : (3 : ℚ) * t + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Solution for `n = 4 * t + 3` when `t ≥ 0` (covers all `n ≡ 3 (mod 4)`). -/
lemma hasStrictSol_mod_four_eq_three (t : ℕ) :
    HasStrictSol (4 * t + 3) := by
  set m := (t + 1) * (4 * t + 3)
  refine ⟨t + 1, m + 1, m * (m + 1), by omega, ?_, ?_, ?_⟩
  · dsimp [m]; nlinarith
  · have hm : 2 ≤ m := by dsimp [m]; nlinarith
    nlinarith
  · have ht1 : (t : ℚ) + 1 ≠ 0 := by positivity
    have ht3 : (4 : ℚ) * t + 3 ≠ 0 := by positivity
    have hm0 : (m : ℚ) ≠ 0 := by
      have : 1 ≤ m := by dsimp [m]; nlinarith
      exact Nat.cast_ne_zero.mpr (by omega)
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hsplit : (1 : ℚ) / m = 1 / (m + 1) + 1 / (m * (m + 1)) := by
      field_simp
    have hmain : (4 : ℚ) / (4 * t + 3) = 1 / (t + 1) + 1 / m := by
      dsimp [m]
      push_cast
      field_simp
      ring
    push_cast
    linarith [hmain, hsplit]

/-- Solution for `n = 8 * t + 5` when `t ≥ 0` (covers all `n ≡ 5 (mod 8)`). -/
lemma hasStrictSol_mod_eight_eq_five (t : ℕ) :
    HasStrictSol (8 * t + 5) := by
  refine ⟨2 * (t + 1), (t + 1) * (8 * t + 5), 2 * (t + 1) * (8 * t + 5),
    by omega, by nlinarith, by nlinarith, ?_⟩
  have ht1 : (t : ℚ) + 1 ≠ 0 := by positivity
  have ht5 : (8 : ℚ) * t + 5 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Any representation `4 / n = 1 / a + 1 / b` with `1 ≤ a, b` and `n > 2` yields a strict
3-term solution by splitting the smaller unit fraction (larger denominator). -/
lemma hasStrictSol_of_two_unit_fractions {n a b : ℕ} (hn : 2 < n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≤ b) (heq : (4 / n : ℚ) = 1 / a + 1 / b) :
    HasStrictSol n := by
  have hb2 : 2 ≤ b := by
    by_contra! hlt
    have hb1 : b = 1 := by omega
    have ha1 : a = 1 := by omega
    subst hb1 ha1
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq : (4 : ℚ) = 2 * n := by
      calc
        (4 : ℚ) = (4 / n) * n := by field_simp
        _ = (1 / (1 : ℕ) + 1 / (1 : ℕ)) * n := by rw [heq]
        _ = 2 * n := by norm_num
    have : 4 = 2 * n := by exact_mod_cast hq
    omega
  refine ⟨a, b + 1, b * (b + 1), ha, by omega, by nlinarith, ?_⟩
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
  have hsplit : (1 : ℚ) / b = 1 / (b + 1) + 1 / (b * (b + 1)) := by field_simp
  push_cast
  linarith [heq, hsplit]

/-- For odd `n > 2`, any solution with `1 ≤ a ≤ b ≤ c` yields a strict solution `1 ≤ x < y < z`. -/
lemma hasStrictSol_of_ordered_odd {n a b c : ℕ} (hn : 2 < n) (hodd : n % 2 = 1)
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (heq : (4 / n : ℚ) = 1 / a + 1 / b + 1 / c) :
    HasStrictSol n := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpoly : 4 * a * b * c = n * (a * b + a * c + b * c) := by
    have hq : (4 : ℚ) * a * b * c = n * (a * b + a * c + b * c) := by
      calc
        (4 : ℚ) * a * b * c = (4 / n) * (n * a * b * c) := by field_simp
        _ = (1 / a + 1 / b + 1 / c) * (n * a * b * c) := by rw [heq]
        _ = n * (a * b + a * c + b * c) := by field_simp; ring
    exact_mod_cast hq
  by_cases h1 : a = b
  · subst h1
    by_cases h2 : a = c
    · subst h2
      have h43 : 4 * a = 3 * n := by nlinarith [hpoly]
      omega
    · have ha_even : a % 2 = 0 := by
        have hn2 : n = 2 * (n / 2) + 1 := by omega
        have hdiv : 4 * (a * c) = 2 * (n / 2 * a + n * c) + a := by nlinarith [hpoly, hn2]
        omega
      obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
      have hk : 1 ≤ k := by omega
      have htwo : (4 / n : ℚ) = 1 / k + 1 / c := by
        push_cast at heq ⊢
        calc
          (4 / n : ℚ) = 1 / (2 * k) + 1 / (2 * k) + 1 / c := heq
          _ = 1 / k + 1 / c := by ring
      rcases le_total k c with hkc | hck
      · exact hasStrictSol_of_two_unit_fractions hn hk (by omega) hkc htwo
      · refine hasStrictSol_of_two_unit_fractions hn (by omega) hk hck ?_
        linarith [htwo]
  · by_cases h2 : b = c
    · subst h2
      have hb_even : b % 2 = 0 := by
        have hn2 : n = 2 * (n / 2) + 1 := by omega
        have hdiv : 4 * (a * b) = 2 * (n * a + n / 2 * b) + b := by nlinarith [hpoly, hn2]
        omega
      obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
      have hk : 1 ≤ k := by omega
      have htwo : (4 / n : ℚ) = 1 / a + 1 / k := by
        push_cast at heq ⊢
        calc
          (4 / n : ℚ) = 1 / a + 1 / (2 * k) + 1 / (2 * k) := heq
          _ = 1 / a + 1 / k := by ring
      rcases le_total a k with hak | hka
      · exact hasStrictSol_of_two_unit_fractions hn ha hk hak htwo
      · refine hasStrictSol_of_two_unit_fractions hn hk ha hka ?_
        linarith [htwo]
    · exact ⟨a, b, c, ha, by omega, by omega, heq⟩

/-- For odd `n > 2`, `HasPosSol n` implies `HasStrictSol n`. -/
lemma hasStrictSol_of_hasPosSol_odd {n : ℕ} (hn : 2 < n) (hodd : n % 2 = 1)
    (hpos : HasPosSol n) : HasStrictSol n := by
  rcases hpos with ⟨x, y, z, hx, hy, hz, heq⟩
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact hasStrictSol_of_ordered_odd hn hodd hx hxy hyz heq
    · rcases le_total x z with hxz | hzx
      · refine hasStrictSol_of_ordered_odd hn hodd hx hxz hzy ?_
        linarith [heq]
      · refine hasStrictSol_of_ordered_odd hn hodd hz hzx hxy ?_
        linarith [heq]
  · rcases le_total x z with hxz | hzx
    · refine hasStrictSol_of_ordered_odd hn hodd hy hyx hxz ?_
      linarith [heq]
    · rcases le_total y z with hyz | hzy
      · refine hasStrictSol_of_ordered_odd hn hodd hy hyz hzx ?_
        linarith [heq]
      · refine hasStrictSol_of_ordered_odd hn hodd hz hzy hyx ?_
        linarith [heq]

/-- Every odd prime `p` with `p % 24 ≠ 1` has a strict Erdős–Straus solution. -/
lemma hasStrictSol_of_prime_mod_24_ne_one {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hmod : p % 24 ≠ 1) : HasStrictSol p := by
  rcases eq_or_lt_of_le (by omega : 3 ≤ p) with rfl | hp4
  · exact hasStrictSol_three
  · have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hp3_ne : p % 3 ≠ 0 := by
      intro h3
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases (Nat.dvd_prime hp).mp this with h | h <;> omega
    by_cases h32 : p % 3 = 2
    · have hp_eq : p = 3 * (p / 3) + 2 := by omega
      rw [hp_eq]
      exact hasStrictSol_mod_three_eq_two (p / 3) (by omega)
    · by_cases h43 : p % 4 = 3
      · have hp_eq : p = 4 * (p / 4) + 3 := by omega
        rw [hp_eq]
        exact hasStrictSol_mod_four_eq_three (p / 4)
      · by_cases h85 : p % 8 = 5
        · have hp_eq : p = 8 * (p / 8) + 5 := by omega
          rw [hp_eq]
          exact hasStrictSol_mod_eight_eq_five (p / 8)
        · exfalso
          omega

/-- Master reduction: if every prime `p ≡ 1 (mod 24)` has a positive solution (not necessarily
distinct), then every `n > 2` has a strictly increasing positive solution `1 ≤ x < y < z`. -/
theorem hasStrictSol_of_primes_mod_24
    (hprimes : ∀ p : ℕ, Nat.Prime p → p % 24 = 1 → HasPosSol p) :
    ∀ n : ℕ, 2 < n → HasStrictSol n := by
  intro n hn
  by_cases heven : n % 2 = 0
  · have hn_eq : n = 2 * (n / 2) := by omega
    rw [hn_eq]
    exact hasStrictSol_even (n / 2) (by omega)
  · have hodd : n % 2 = 1 := by omega
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp2 : 2 ≤ p := hp.two_le
    have hdvd : p ∣ n := Nat.minFac_dvd n
    obtain ⟨k, hk_eq⟩ := hdvd
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp at hk_eq; omega
      · exact hkpos
    have hp_ne_two : p ≠ 2 := by
      intro hp_eq
      rw [hp_eq] at hk_eq
      omega
    have hp_gt2 : 2 < p := by omega
    rw [hk_eq, mul_comm p k]
    apply hasStrictSol_mul_left _ hk1
    by_cases hmod : p % 24 = 1
    · have hp_odd : p % 2 = 1 := by omega
      exact hasStrictSol_of_hasPosSol_odd hp_gt2 hp_odd (hprimes p hp hmod)
    · exact hasStrictSol_of_prime_mod_24_ne_one hp hp_gt2 hmod

/-- Elsholtz–Tao Type I criterion: `4 * a * b * c * d = n * (a + b) + c`. -/
lemma hasPosSol_of_type1 {n a b c d : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (h : 4 * a * b * c * d = n * (a + b) + c) :
    HasPosSol n := by
  rw [hasPosSol_iff_poly n hn]
  refine ⟨n * a * b * d, a * c * d, b * c * d,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  linear_combination (n * a * b * c * d * d) * h

/-- Elsholtz–Tao Type II criterion: `4 * a * b * c * d = a + b + n * c`. -/
lemma hasPosSol_of_type2 {n a b c d : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (h : 4 * a * b * c * d = a + b + n * c) :
    HasPosSol n := by
  rw [hasPosSol_iff_poly n hn]
  refine ⟨a * b * d, n * a * c * d, n * b * c * d,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  linear_combination (n * n * a * b * c * d * d) * h

/-- Formulation 7 Type I (Divisor-Pair Type I):
If `4 * x = n + s`, `a * a' = x`, `b * b' = x`, and `s * q = a * n + b`, then `HasPosSol n`. -/
lemma hasPosSol_of_form7_type1 {n s x a a' b b' q : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (ha' : 1 ≤ a') (hb' : 1 ≤ b') (hq : 1 ≤ q)
    (hx_eq : 4 * x = n + s) (ha : a * a' = x) (hb : b * b' = x) (hs : s * q = a * n + b) :
    HasPosSol n := by
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, a' * q, n * b' * q, hx,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * (a' * q) * (n * b' * q)
      = (4 * x) * (n * a' * b' * q * q) := by ring
    _ = (n + s) * (n * a' * b' * q * q) := by rw [hx_eq]
    _ = n * (n * a' * b' * q * q + (s * q) * (a' * b' * q)) := by ring
    _ = n * (n * a' * b' * q * q + (a * n + b) * (a' * b' * q)) := by rw [hs]
    _ = n * ((b * b') * (a' * q) + (a * a') * (n * b' * q) + (a' * q) * (n * b' * q)) := by ring
    _ = n * (x * (a' * q) + x * (n * b' * q) + (a' * q) * (n * b' * q)) := by rw [ha, hb]

/-- Formulation 7 Type II (Divisor-Pair Type II):
If `4 * x = n + s`, `a * a' = x`, `b * b' = x`, and `s * q = a + b`, then `HasPosSol n`. -/
lemma hasPosSol_of_form7_type2 {n s x a a' b b' q : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (ha' : 1 ≤ a') (hb' : 1 ≤ b') (hq : 1 ≤ q)
    (hx_eq : 4 * x = n + s) (ha : a * a' = x) (hb : b * b' = x) (hs : s * q = a + b) :
    HasPosSol n := by
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, n * a' * q, n * b' * q, hx,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * (n * a' * q) * (n * b' * q)
      = (4 * x) * (n * n * a' * b' * q * q) := by ring
    _ = (n + s) * (n * n * a' * b' * q * q) := by rw [hx_eq]
    _ = n * (n * n * a' * b' * q * q + (s * q) * (n * a' * b' * q)) := by ring
    _ = n * (n * n * a' * b' * q * q + (a + b) * (n * a' * b' * q)) := by rw [hs]
    _ = n * ((b * b') * (n * a' * q) + (a * a') * (n * b' * q) + (n * a' * q) * (n * b' * q)) := by ring
    _ = n * (x * (n * a' * q) + x * (n * b' * q) + (n * a' * q) * (n * b' * q)) := by rw [ha, hb]

/-- Unconditional solution for `n ≡ 1 (mod 4)` with `n ≡ 2 (mod 5)` (via `s = 3`, `5 ∣ x_3`). -/
lemma hasPosSol_of_mod_four_eq_one_mod_five_eq_two {n : ℕ} (hn : 1 ≤ n)
    (h4 : n % 4 = 1) (h5 : n % 5 = 2) : HasPosSol n := by
  have hx : 5 ∣ (n + 3) / 4 := by omega
  obtain ⟨m, hm⟩ := hx
  have hm1 : 1 ≤ m := by omega
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 1) (a' := 5 * m) (b := 5) (b' := m) (q := 2)
    (s := 3) (x := 5 * m) (by omega) hm1 (by decide) (by omega) (by ring) (by ring) (by ring)

/-- Unconditional solution for `n ≡ 1 (mod 4)` with `n ≡ 3 (mod 5)` (via `N_3 = (3n+1)/4`, `5 ∣ N_3`). -/
lemma hasPosSol_of_mod_four_eq_one_mod_five_eq_three {n : ℕ} (hn : 1 ≤ n)
    (h4 : n % 4 = 1) (h5 : n % 5 = 3) : HasPosSol n := by
  have hk : 5 ∣ (3 * n + 1) / 4 := by omega
  obtain ⟨m, hm⟩ := hk
  have hm1 : 1 ≤ m := by omega
  exact hasPosSol_of_type1 hn (a := 1) (b := 5) (c := 2) (d := m)
    (by decide) (by decide) (by decide) hm1 (by omega)

/-- Unconditional solution for `n ≡ 1 (mod 8)` with `n ≡ 3 (mod 7)` (via `s = 7`, `a = 2, b = 1`). -/
lemma hasPosSol_of_mod_eight_eq_one_mod_seven_eq_three {n : ℕ} (hn : 1 ≤ n)
    (h8 : n % 8 = 1) (h7 : n % 7 = 3) : HasPosSol n := by
  have hm : 8 ∣ (n + 7) := by omega
  obtain ⟨m, hm_eq⟩ := hm
  have hq : 7 ∣ (2 * n + 1) := by omega
  obtain ⟨q, hq_eq⟩ := hq
  exact hasPosSol_of_form7_type1 hn (x := 2 * m) (s := 7)
    (a := 2) (a' := m) (b := 1) (b' := 2 * m)
    (q := q) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by ring) (by ring) (by omega)

/-- Unconditional solution for `n ≡ 1 (mod 8)` with `n ≡ 5 (mod 7)` (via `s = 7`, `a = 1, b = 2`). -/
lemma hasPosSol_of_mod_eight_eq_one_mod_seven_eq_five {n : ℕ} (hn : 1 ≤ n)
    (h8 : n % 8 = 1) (h7 : n % 7 = 5) : HasPosSol n := by
  have hm : 8 ∣ (n + 7) := by omega
  obtain ⟨m, hm_eq⟩ := hm
  have hq : 7 ∣ (n + 2) := by omega
  obtain ⟨q, hq_eq⟩ := hq
  exact hasPosSol_of_form7_type1 hn (x := 2 * m) (s := 7)
    (a := 1) (a' := 2 * m) (b := 2) (b' := m)
    (q := q) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by ring) (by ring) (by omega)

/-- Unconditional solution for `n ≡ 1 (mod 8)` with `n ≡ 6 (mod 7)` (via `s = 7`, `a = 1, b = 1`). -/
lemma hasPosSol_of_mod_eight_eq_one_mod_seven_eq_six {n : ℕ} (hn : 1 ≤ n)
    (h8 : n % 8 = 1) (h7 : n % 7 = 6) : HasPosSol n := by
  have hx : 4 ∣ (n + 7) := by omega
  obtain ⟨x, hx_eq⟩ := hx
  have hq : 7 ∣ (n + 1) := by omega
  obtain ⟨q, hq_eq⟩ := hq
  exact hasPosSol_of_form7_type1 hn (x := x) (s := 7)
    (a := 1) (a' := x) (b := 1) (b' := x)
    (q := q) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by ring) (by ring) (by omega)

/-- Formulation 8 Core Identity:
If `4 * k * x = x + n * k + u` and `u * y₀ = x * k`, then `x`, `n * y₀`, `n * k` solve Erdős–Straus. -/
lemma hasPosSol_of_form8_core {n k u x y₀ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hx : 1 ≤ x)
    (hy₀ : 1 ≤ y₀) (h1 : 4 * k * x = x + n * k + u) (h2 : u * y₀ = x * k) :
    HasPosSol n := by
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, n * y₀, n * k, hx,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * (n * y₀) * (n * k)
      = (4 * k * x) * (n * n * y₀) := by ring
    _ = (x + n * k + u) * (n * n * y₀) := by rw [h1]
    _ = n * (x * (n * y₀) + (u * y₀) * n + (n * y₀) * (n * k)) := by ring
    _ = n * (x * (n * y₀) + (x * k) * n + (n * y₀) * (n * k)) := by rw [h2]
    _ = n * (x * (n * y₀) + x * (n * k) + (n * y₀) * (n * k)) := by ring

/-- Formulation 8 Type II (`(4k - 1) ∣ (n + 4u)` with `u * v = k^2`):
If `u * v = k * k`, `4 * k * q = n + 4 * u + q`, `x + u = q * k`, and `y₀ + k = q * v`,
then `HasPosSol n`. -/
lemma hasPosSol_of_form8_type2 {n k u v q x y₀ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hx : 1 ≤ x) (hy₀ : 1 ≤ y₀) (huv : u * v = k * k)
    (hq : 4 * k * q = n + 4 * u + q) (hx_eq : x + u = q * k) (hy_eq : y₀ + k = q * v) :
    HasPosSol n := by
  exact hasPosSol_of_form8_core (u := u) hn hk hx hy₀ (by nlinarith) (by nlinarith)

/-- Divisibility form of Formulation 8 Type II:
For any `n, k ≥ 1` and `u * v = k * k`, if `(4 * k - 1) ∣ (n + 4 * u)`, then `HasPosSol n`. -/
lemma hasPosSol_of_form8_dvd {n k u v : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (huv : u * v = k * k) (hdvd : (4 * k - 1) ∣ (n + 4 * u)) :
    HasPosSol n := by
  obtain ⟨q, hq_eq⟩ := hdvd
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have hq : 4 * k * q = n + 4 * u + q := by nlinarith
  have hqk : u + 1 ≤ q * k := by nlinarith
  have hqv : k + 1 ≤ q * v := by nlinarith
  exact hasPosSol_of_form8_type2 hn hk (x := q * k - u) (y₀ := q * v - k)
    (by omega) (by omega) huv hq (by omega) (by omega)

/-- Formulation 1 Type I (`s ∣ (4u + 1)` where `s = 4x - n` and `u * v = x^2`):
For any `n, s, x ≥ 1` with `4 * x = n + s` and `u * v = x * x`, if `s ∣ (4 * u + 1)`,
then `HasPosSol n`. -/
lemma hasPosSol_of_form1_type1_dvd {n s x u v : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hx_eq : 4 * x = n + s) (huv : u * v = x * x) (hdvd : s ∣ (4 * u + 1)) :
    HasPosSol n := by
  obtain ⟨k, hk_eq⟩ := hdvd
  have hsy : s * (k * v) = s * x + n * x + v := by nlinarith
  have hsz : s * (k * x) = s * u + x + n * u := by nlinarith
  have hy_le : x + 1 ≤ k * v := by nlinarith
  have hz_le : u + 1 ≤ k * x := by nlinarith
  set y := k * v - x
  set z₀ := k * x - u
  have hy_def : y + x = k * v := by omega
  have hz_def : z₀ + u = k * x := by omega
  have hz₀ : 1 ≤ z₀ := by omega
  have h1 : 4 * x * y = n * y + n * x + v := by nlinarith
  have h2 : v * z₀ = x * y := by nlinarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, y, n * z₀, hx, by omega, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * y * (n * z₀)
      = (4 * x * y) * (n * z₀) := by ring
    _ = (n * y + n * x + v) * (n * z₀) := by rw [h1]
    _ = n * ((v * z₀) + x * (n * z₀) + y * (n * z₀)) := by ring
    _ = n * (x * y + x * (n * z₀) + y * (n * z₀)) := by rw [h2]

/-- Formulation 1 Type II (`s ∣ (x + u)` and `s ∣ (x + v)` where `s = 4x - n` and `u * v = x^2`):
For any `n, s, x ≥ 1` with `4 * x = n + s` and `u * v = x * x`, if `s ∣ (x + u)` and `s ∣ (x + v)`,
then `HasPosSol n`. -/
lemma hasPosSol_of_form1_type2_dvd {n s x u v : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hx : 1 ≤ x)
    (hx_eq : 4 * x = n + s) (huv : u * v = x * x) (hdvd1 : s ∣ (x + u)) (hdvd2 : s ∣ (x + v)) :
    HasPosSol n := by
  obtain ⟨k₁, hk₁⟩ := hdvd1
  obtain ⟨k₂, hk₂⟩ := hdvd2
  have hk₁_pos : 1 ≤ k₁ := by nlinarith
  have hk₂_pos : 1 ≤ k₂ := by nlinarith
  have hsk : s * (s * k₁ * k₂) = s * (x * (k₁ + k₂)) := by
    calc
      s * (s * k₁ * k₂) = (s * k₁) * (s * k₂) := by ring
      _ = (x + u) * (x + v) := by rw [← hk₁, ← hk₂]
      _ = x * x + u * v + x * (u + v) := by ring
      _ = x * ((x + u) + (x + v)) := by rw [huv]; ring
      _ = x * (s * k₁ + s * k₂) := by rw [hk₁, hk₂]
      _ = s * (x * (k₁ + k₂)) := by ring
  have hk_rel : s * k₁ * k₂ = x * (k₁ + k₂) := by nlinarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, n * k₁, n * k₂, hx,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * (n * k₁) * (n * k₂)
      = (4 * x) * k₁ * k₂ * (n * n) := by ring
    _ = (n + s) * k₁ * k₂ * (n * n) := by rw [hx_eq]
    _ = (n * k₁ * k₂ + s * k₁ * k₂) * (n * n) := by ring
    _ = (n * k₁ * k₂ + x * (k₁ + k₂)) * (n * n) := by rw [hk_rel]
    _ = n * (x * (n * k₁) + x * (n * k₂) + (n * k₁) * (n * k₂)) := by ring

/-- If `u * v = m * m`, `Nat.Coprime s m`, and `s ∣ (m + u)`, then `s ∣ (m + v)`. -/
lemma dvd_add_of_mul_eq_sq {s m u v : ℕ} (hcop : Nat.Coprime s m) (huv : u * v = m * m)
    (hdvd : s ∣ (m + u)) : s ∣ (m + v) := by
  apply hcop.dvd_of_dvd_mul_left
  have hmul : m * (m + v) = v * (m + u) := by linear_combination -huv
  rw [hmul]
  exact dvd_mul_of_dvd_right hdvd v

/-- Formulation 8 Type I (`s ∣ (N + u)` where `4 * N = n * s + 1` and `u * v = N^2`):
For any `n, s, N ≥ 1` with `4 * N = n * s + 1` and `u * v = N * N`, if `s ∣ (N + u)`,
then `HasPosSol n`. (Note `Nat.Coprime s N` is automatic from `4 * N = n * s + 1`!) -/
lemma hasPosSol_of_Ns_dvd {n s N u v : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hN : 1 ≤ N)
    (hN_eq : 4 * N = n * s + 1) (huv : u * v = N * N) (hdvd1 : s ∣ (N + u)) :
    HasPosSol n := by
  have hcop : Nat.Coprime s N := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd s N ∣ s := Nat.gcd_dvd_left s N
    have hd2 : Nat.gcd s N ∣ N := Nat.gcd_dvd_right s N
    obtain ⟨a, ha⟩ := hd1
    obtain ⟨b, hb⟩ := hd2
    have hle : n * a ≤ 4 * b := by nlinarith
    have hsub : 4 * b - n * a + n * a = 4 * b := Nat.sub_add_cancel hle
    refine ⟨4 * b - n * a, ?_⟩
    nlinarith
  have hdvd2 : s ∣ (N + v) := dvd_add_of_mul_eq_sq hcop huv hdvd1
  obtain ⟨q₁, hq₁⟩ := hdvd1
  obtain ⟨q₂, hq₂⟩ := hdvd2
  have hq₁_pos : 1 ≤ q₁ := by nlinarith
  have hq₂_pos : 1 ≤ q₂ := by nlinarith
  have hsq : s * (s * q₁ * q₂) = s * (N * (q₁ + q₂)) := by
    calc
      s * (s * q₁ * q₂) = (s * q₁) * (s * q₂) := by ring
      _ = (N + u) * (N + v) := by rw [← hq₁, ← hq₂]
      _ = N * N + u * v + N * (u + v) := by ring
      _ = N * ((N + u) + (N + v)) := by rw [huv]; ring
      _ = N * (s * q₁ + s * q₂) := by rw [hq₁, hq₂]
      _ = s * (N * (q₁ + q₂)) := by ring
  have hq_rel : s * q₁ * q₂ = N * (q₁ + q₂) := by nlinarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨q₁, q₂, n * N, hq₁_pos, hq₂_pos, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * q₁ * q₂ * (n * N)
      = (4 * N) * q₁ * q₂ * n := by ring
    _ = (n * s + 1) * q₁ * q₂ * n := by rw [hN_eq]
    _ = n * (q₁ * q₂ + n * (s * q₁ * q₂)) := by ring
    _ = n * (q₁ * q₂ + n * (N * (q₁ + q₂))) := by rw [hq_rel]
    _ = n * (q₁ * q₂ + q₁ * (n * N) + q₂ * (n * N)) := by ring

/-- Complete single-equation characterization of Erdős–Straus solutions:
If `4 * k * x = x + n * k + u` and `u * y = n * x * k` with `1 ≤ n, x, k, y`, then `HasPosSol n`
via denominators `x`, `y`, `n * k`. -/
lemma hasPosSol_of_div_pxk {n x k y u : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hk : 1 ≤ k) (hy : 1 ≤ y)
    (hu : 4 * k * x = x + n * k + u) (hy_eq : u * y = n * x * k) :
    HasPosSol n := by
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, y, n * k, hx, hy, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * y * (n * k)
      = (4 * k * x) * (n * y) := by ring
    _ = (x + n * k + u) * (n * y) := by rw [hu]
    _ = n * (x * y + (u * y) + y * (n * k)) := by ring
    _ = n * (x * y + x * (n * k) + y * (n * k)) := by rw [hy_eq]; ring

/-- Divisibility version of `hasPosSol_of_div_pxk`:
If `4 * k * x = x + n * k + u` with `1 ≤ n, x, k, u` and `u ∣ n * x * k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_nxk {n x k u : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hu : 4 * k * x = x + n * k + u) (hdvd : u ∣ n * x * k) :
    HasPosSol n := by
  obtain ⟨y, hy_eq⟩ := hdvd
  have hy : 1 ≤ y := by
    rcases Nat.eq_zero_or_pos y with rfl | hpos
    · simp at hy_eq
      rcases hy_eq with (rfl | rfl) | rfl <;> omega
    · exact hpos
  exact hasPosSol_of_div_pxk hn hx hk hy hu hy_eq.symm

/-- Symmetric `(k, m)` criterion for `n = 4 * P + 1`:
If `4 * k * m = P + k + m + u` with `1 ≤ k, m` and `u ∣ n * (P + m) * k`, then `HasPosSol n`. -/
lemma hasPosSol_of_P_km_dvd {n P k m u : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn_eq : n = 4 * P + 1) (hkm : 4 * k * m = P + k + m + u)
    (hdvd : u ∣ n * (P + m) * k) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hx : 1 ≤ P + m := by omega
  have hu : 4 * k * (P + m) = (P + m) + n * k + u := by nlinarith
  exact hasPosSol_of_dvd_nxk hn hx hk hu hdvd

/-- Corollary of `hasPosSol_of_P_km_dvd`: if `n = 4 * P + 1`, `4 * k * m = P + k + m + u`,
and `u ∣ (4 * m - 1) * k * k`, then `HasPosSol n`. -/
lemma hasPosSol_of_P_km_dvd_sq {n P k m u : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn_eq : n = 4 * P + 1) (hkm : 4 * k * m = P + k + m + u)
    (hdvd : u ∣ (4 * m - 1) * (k * k)) :
    HasPosSol n := by
  apply hasPosSol_of_P_km_dvd hk hm hn_eq hkm
  obtain ⟨q, hq⟩ := hdvd
  have h4m : 4 * m - 1 + 1 = 4 * m := by omega
  have hid : (P + m) * k + u * k = (4 * m - 1) * (k * k) := by nlinarith
  have hle : k ≤ q := by nlinarith
  have hsub : q - k + k = q := Nat.sub_add_cancel hle
  have hqk : u * (q - k) = (P + m) * k := by nlinarith
  refine ⟨n * (q - k), ?_⟩
  nlinarith

/-- Bilinear Factorization 1 for Type II:
If `(4 * c * d * a - 1) * (4 * c * d * b - 1) = 4 * c * c * d * n + 1` with `1 ≤ n, a, b, c, d`,
then `HasPosSol n`. -/
lemma hasPosSol_of_bilinear_type2_one {n a b c d : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hbil : (4 * c * d * a - 1) * (4 * c * d * b - 1) = 4 * c * c * d * n + 1) :
    HasPosSol n := by
  have ha0 : 1 ≤ 4 * c * d * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have ha1 : 4 * c * d * a - 1 + 1 = 4 * c * d * a := Nat.sub_add_cancel ha0
  have hb0 : 1 ≤ 4 * c * d * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hb1 : 4 * c * d * b - 1 + 1 = 4 * c * d * b := Nat.sub_add_cancel hb0
  have hcd : 1 ≤ c * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h : 4 * a * b * c * d = a + b + n * c := by nlinarith
  exact hasPosSol_of_type2 hn ha hb hc hd h

/-- Bilinear Factorization 2 for Type II:
If `(4 * c * d * a - 1) ∣ (n + 4 * c * c * d)` with `1 ≤ n, a, c, d`, then `HasPosSol n`. -/
lemma hasPosSol_of_bilinear_type2_two {n a c d : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hdvd : (4 * c * d * a - 1) ∣ (n + 4 * c * c * d)) :
    HasPosSol n := by
  have hk : 1 ≤ c * d * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have huv : (c * c * d) * (d * a * a) = (c * d * a) * (c * d * a) := by ring
  have h4 : 4 * (c * d * a) - 1 = 4 * c * d * a - 1 := by ring_nf
  have h4u : n + 4 * (c * c * d) = n + 4 * c * c * d := by ring
  rw [← h4, ← h4u] at hdvd
  exact hasPosSol_of_form8_dvd hn hk huv hdvd

/-- Formulation 2 Type II (`(4 * a * b * d - 1) ∣ (b * n + a)`):
If `(4 * a * b * d - 1) * q = b * n + a` with `1 ≤ n, a, b, d, q`, then `HasPosSol n`. -/
lemma hasPosSol_of_form2_type2 {n a b d q : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (hq : 1 ≤ q)
    (heq : (4 * a * b * d - 1) * q = b * n + a) :
    HasPosSol n := by
  have habd : 1 ≤ 4 * a * b * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hsub : 4 * a * b * d - 1 + 1 = 4 * a * b * d := Nat.sub_add_cancel habd
  have h : 4 * a * q * b * d = a + q + n * b := by nlinarith
  exact hasPosSol_of_type2 hn ha hq hb hd h

/-- Formulation 2 Type I (`(4 * a * b * d - n) * q = a * n + b`):
If `n + s = 4 * a * b * d` and `s * q = a * n + b` with `1 ≤ n, a, b, d, s, q`, then `HasPosSol n`. -/
lemma hasPosSol_of_form2_type1 {n a b d s q : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hs : n + s = 4 * a * b * d) (heq : s * q = a * n + b) :
    HasPosSol n := by
  have h : 4 * a * q * b * d = n * (a + q) + b := by nlinarith
  exact hasPosSol_of_type1 hn ha hq hb hd h

/-- Difference-of-Squares Criterion (Formulation 5 Type II):
If `n + d * Δ * Δ + e = d * c * c * e * e` with `c * e = a + b` and `Δ + 2 * a = c * e`
for `1 ≤ n, a, b, c, d, e`, then `HasPosSol n`. -/
lemma hasPosSol_of_diff_sq_type2 {n a b c d e Δ : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hab : a + b = c * e) (hΔ : Δ + 2 * a = c * e)
    (heq : n + d * Δ * Δ + e = d * c * c * e * e) :
    HasPosSol n := by
  have h4ab : 4 * a * b + Δ * Δ = c * c * e * e := by nlinarith
  have h4abd : 4 * a * b * d + d * Δ * Δ = d * c * c * e * e := by
    calc 4 * a * b * d + d * Δ * Δ = d * (4 * a * b + Δ * Δ) := by ring
      _ = d * (c * c * e * e) := by rw [h4ab]
      _ = d * c * c * e * e := by ring
  have hne : 4 * a * b * d = n + e := by omega
  have h : 4 * a * b * c * d = a + b + n * c := by nlinarith
  exact hasPosSol_of_type2 hn ha hb hc hd h

/-- Grand Unified Master Theorem for Erdős–Straus:
For any `n, k ≥ 1`, if `(4 * k - 1) * x = n * k + u` and `(4 * k - 1) * y = n * k + v`
with `u * v = (n * k) * (n * k)` and `1 ≤ x, y`, then `HasPosSol n` via denominators `x, y, n * k`.
This single identity unifies Type I (`hasPosSol_of_Ns_dvd`), Type II (`hasPosSol_of_form8_core`),
and non-coprime composite/square solutions. -/
lemma hasPosSol_of_master_uv {n k x y u v : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hx_eq : (4 * k - 1) * x = n * k + u)
    (hy_eq : (4 * k - 1) * y = n * k + v)
    (huv : u * v = (n * k) * (n * k)) :
    HasPosSol n := by
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have hu : 4 * k * x = x + n * k + u := by nlinarith
  have hmul : (4 * k - 1) * (u * y) = (4 * k - 1) * (n * x * k) := by
    calc
      (4 * k - 1) * (u * y) = u * ((4 * k - 1) * y) := by ring
      _ = u * (n * k + v) := by rw [hy_eq]
      _ = u * (n * k) + u * v := by ring
      _ = u * (n * k) + (n * k) * (n * k) := by rw [huv]
      _ = (n * k) * (n * k + u) := by ring
      _ = (n * k) * ((4 * k - 1) * x) := by rw [← hx_eq]
      _ = (4 * k - 1) * (n * x * k) := by ring
  have hy_eq2 : u * y = n * x * k := by nlinarith
  exact hasPosSol_of_div_pxk hn hx hk hy hu hy_eq2

/-- Divisibility version of the Grand Unified Master Theorem:
If `u * v = (n * k) * (n * k)`, `(4 * k - 1) ∣ (n * k + u)`, and `(4 * k - 1) ∣ (n * k + v)`,
then `HasPosSol n`. -/
lemma hasPosSol_of_master_dvd {n k u v : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (huv : u * v = (n * k) * (n * k))
    (hdvd1 : (4 * k - 1) ∣ (n * k + u))
    (hdvd2 : (4 * k - 1) ∣ (n * k + v)) :
    HasPosSol n := by
  obtain ⟨x, hx_eq⟩ := hdvd1
  obtain ⟨y, hy_eq⟩ := hdvd2
  have hnk : 1 ≤ n * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx : 1 ≤ x := by nlinarith
  have hy : 1 ≤ y := by nlinarith
  exact hasPosSol_of_master_uv hn hk hx hy hx_eq.symm hy_eq.symm huv

/-- Single-divisibility version of the Grand Unified Master Theorem when `Nat.Coprime (4 * k - 1) (n * k)`:
If `u * v = (n * k) * (n * k)`, `Nat.Coprime (4 * k - 1) (n * k)`, and `(4 * k - 1) ∣ (n * k + u)`,
then `HasPosSol n`. -/
lemma hasPosSol_of_master_coprime {n k u v : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hcop : Nat.Coprime (4 * k - 1) (n * k))
    (huv : u * v = (n * k) * (n * k))
    (hdvd : (4 * k - 1) ∣ (n * k + u)) :
    HasPosSol n := by
  have hdvd2 : (4 * k - 1) ∣ (n * k + v) := dvd_add_of_mul_eq_sq hcop huv hdvd
  exact hasPosSol_of_master_dvd hn hk huv hdvd hdvd2

/-- If `(4 * k - 1) ∣ (n + 1)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (4 * k - 1) ∣ (n + 1)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have h1 : 4 * 1 * 1 * k = 4 * k := by ring
  rw [← h1] at hq
  exact hasPosSol_of_form2_type2 hn le_rfl le_rfl hk hq_pos (by linarith)

/-- If `(4 * k - 1) ∣ (n + 4)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_four {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (4 * k - 1) ∣ (n + 4)) :
    HasPosSol n := by
  have h1 : 4 * 1 * 1 * k = 4 * k := by ring
  have h2 : n + 4 * 1 * 1 * 1 = n + 4 := by ring
  rw [← h1, ← h2] at hdvd
  exact hasPosSol_of_bilinear_type2_two hn hk le_rfl le_rfl hdvd

/-- If `(4 * k - 1) ∣ (4 * n + 1)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_four_mul_add_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (4 * k - 1) ∣ (4 * n + 1)) :
    HasPosSol n := by
  obtain ⟨s, hs⟩ := hdvd
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have hks : 4 * (k * s) = 4 * n + 1 + s := by nlinarith
  have hs_mod : (s + 1) % 4 = 0 := by omega
  set b := (s + 1) / 4
  have hb_eq : 4 * b - 1 = s := by omega
  have hb : 1 ≤ b := by omega
  have hbil : (4 * 1 * 1 * k - 1) * (4 * 1 * 1 * b - 1) = 4 * 1 * 1 * 1 * n + 1 := by
    calc (4 * 1 * 1 * k - 1) * (4 * 1 * 1 * b - 1)
        = (4 * k - 1) * (4 * b - 1) := by ring_nf
      _ = (4 * k - 1) * s := by rw [hb_eq]
      _ = 4 * 1 * 1 * 1 * n + 1 := by linarith
  exact hasPosSol_of_bilinear_type2_one hn hk hb le_rfl le_rfl hbil

/-- If `(8 * k - 1) ∣ (n + 2)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (8 * k - 1) ∣ (n + 2)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have h8k : 4 * 2 * 1 * k - 1 = 8 * k - 1 := by omega
  have heq : (4 * 2 * 1 * k - 1) * q = 1 * n + 2 := by
    rw [h8k]; linarith
  exact hasPosSol_of_form2_type2 hn (by decide) le_rfl hk hq_pos heq

/-- If `(8 * k - 1) ∣ (2 * n + 1)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_two_mul_add_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (8 * k - 1) ∣ (2 * n + 1)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have h8k : 4 * 1 * 2 * k - 1 = 8 * k - 1 := by omega
  have heq : (4 * 1 * 2 * k - 1) * q = 2 * n + 1 := by
    rw [h8k]; linarith
  exact hasPosSol_of_form2_type2 hn le_rfl (by decide) hk hq_pos heq

/-- If `(8 * k - 1) ∣ (n + 8)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_eight {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (8 * k - 1) ∣ (n + 8)) :
    HasPosSol n := by
  have h1 : 4 * 1 * 2 * k - 1 = 8 * k - 1 := by omega
  have h2 : n + 4 * 1 * 1 * 2 = n + 8 := by ring
  rw [← h1, ← h2] at hdvd
  exact hasPosSol_of_bilinear_type2_two hn hk le_rfl (by decide) hdvd

/-- If `(8 * k - 1) ∣ (8 * n + 1)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_eight_mul_add_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (8 * k - 1) ∣ (8 * n + 1)) :
    HasPosSol n := by
  obtain ⟨s, hs⟩ := hdvd
  have h8k : 8 * k - 1 + 1 = 8 * k := by omega
  have hks : 8 * (k * s) = 8 * n + 1 + s := by nlinarith
  have hs_mod : (s + 1) % 8 = 0 := by omega
  set b := (s + 1) / 8
  have hb_eq : 8 * b - 1 = s := by omega
  have hb : 1 ≤ b := by omega
  have hbil : (4 * 1 * 2 * k - 1) * (4 * 1 * 2 * b - 1) = 4 * 1 * 1 * 2 * n + 1 := by
    have hk8 : 4 * 1 * 2 * k - 1 = 8 * k - 1 := by omega
    have hb8 : 4 * 1 * 2 * b - 1 = s := by omega
    rw [hk8, hb8]
    linarith
  exact hasPosSol_of_bilinear_type2_one hn hk hb le_rfl (by decide) hbil

/-- Master Discriminant Equation (`4 * k * n + d * δ^2 = c^2 * d * (4 * k - 1)^2`):
For any `1 ≤ n, k, c, d`, if `4 * k * n + d * δ * δ = c * c * d * (4 * k - 1) * (4 * k - 1)`,
then `HasPosSol n`. -/
lemma hasPosSol_of_master_disc {n k c d δ : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (heq : 4 * k * n + d * δ * δ = c * c * d * (4 * k - 1) * (4 * k - 1)) :
    HasPosSol n := by
  set S := c * c * d * (4 * k - 1)
  set Δ := c * d * δ
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have hsq : Δ * Δ + 4 * (c * c * d * k * n) = S * S := by
    dsimp [S, Δ]
    calc (c * d * δ) * (c * d * δ) + 4 * (c * c * d * k * n)
        = c * c * d * (4 * k * n + d * δ * δ) := by ring
      _ = c * c * d * (c * c * d * (4 * k - 1) * (4 * k - 1)) := by rw [heq]
      _ = (c * c * d * (4 * k - 1)) * (c * c * d * (4 * k - 1)) := by ring
  have hcd_pos : 1 ≤ c * c * d * k * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : Δ < S := by nlinarith
  have hS2 : (S * S) % 2 = S % 2 := by
    rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [Nat.mul_mod, h]
  have hΔ2 : (Δ * Δ) % 2 = Δ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one Δ with h | h <;> simp [Nat.mul_mod, h]
  have hpar : (S - Δ) % 2 = 0 := by omega
  set x := (S - Δ) / 2
  set y := (S + Δ) / 2
  have hx : 1 ≤ x := by omega
  have hy : 1 ≤ y := by omega
  have hxy_sum : x + y = S := by omega
  have hx2 : 2 * x + Δ = S := by omega
  have hy2 : 2 * y = S + Δ := by omega
  have h4xy : 4 * (x * y) + Δ * Δ = S * S := by nlinarith
  have hxy_prod : x * y = c * c * d * k * n := by omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, y, n * k, hx, hy, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc 4 * x * y * (n * k)
      = 4 * k * (x * y) * n := by ring
    _ = (4 * k - 1 + 1) * (c * c * d * k * n) * n := by rw [h4k, hxy_prod]
    _ = n * ((c * c * d * k * n) + S * (n * k)) := by dsimp [S]; ring
    _ = n * (x * y + S * (n * k)) := by rw [← hxy_prod]
    _ = n * (x * y + (x + y) * (n * k)) := by rw [← hxy_sum]
    _ = n * (x * y + x * (n * k) + y * (n * k)) := by ring

/-- If `n % 4 = 1` and `(3 * k - 1) ∣ (n + 3) / 4` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_three {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn4 : n % 4 = 1)
    (hdvd : (3 * k - 1) ∣ (n + 3) / 4) :
    HasPosSol n := by
  have hn3 : 4 * ((n + 3) / 4) = n + 3 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at hn3
  have hm1 : 1 ≤ m := by nlinarith
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 1) (a' := (3 * k - 1) * m)
    (b := 3 * k - 1) (b' := m) (q := k) (s := 3) (x := (3 * k - 1) * m)
    (by omega) hm1 hk (by omega) (by ring) (by ring) (by omega)

/-- If `n % 4 = 1` and `(3 * k - 1) ∣ (3 * n + 1) / 4` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_three_mul_add_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn4 : n % 4 = 1)
    (hdvd : (3 * k - 1) ∣ (3 * n + 1) / 4) :
    HasPosSol n := by
  have h3n : 4 * ((3 * n + 1) / 4) = 3 * n + 1 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h3n
  have hm1 : 1 ≤ m := by nlinarith
  have h3k : 3 * k - 1 + 1 = 3 * k := by omega
  exact hasPosSol_of_type1 hn (a := 1) (b := 3 * k - 1) (c := k) (d := m)
    le_rfl (by omega) hk hm1 (by nlinarith)

/-- If `(24 * k - 1) ∣ (n + 6)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_six {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (24 * k - 1) ∣ (n + 6)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have h24k : 4 * 6 * 1 * k - 1 = 24 * k - 1 := by omega
  have heq : (4 * 6 * 1 * k - 1) * q = 1 * n + 6 := by rw [h24k]; linarith
  exact hasPosSol_of_form2_type2 hn (by decide) le_rfl hk hq_pos heq

/-- If `(24 * k - 1) ∣ (6 * n + 1)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_six_mul_add_one {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (24 * k - 1) ∣ (6 * n + 1)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have h24k : 4 * 1 * 6 * k - 1 = 24 * k - 1 := by omega
  have heq : (4 * 1 * 6 * k - 1) * q = 6 * n + 1 := by rw [h24k]; linarith
  exact hasPosSol_of_form2_type2 hn le_rfl (by decide) hk hq_pos heq

/-- If `(24 * k - 1) ∣ (2 * n + 3)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_two_mul_add_three {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (24 * k - 1) ∣ (2 * n + 3)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have h24k : 4 * 3 * 2 * k - 1 = 24 * k - 1 := by omega
  have heq : (4 * 3 * 2 * k - 1) * q = 2 * n + 3 := by rw [h24k]; linarith
  exact hasPosSol_of_form2_type2 hn (by decide) (by decide) hk hq_pos heq

/-- If `(24 * k - 1) ∣ (3 * n + 2)` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_three_mul_add_two {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hdvd : (24 * k - 1) ∣ (3 * n + 2)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have h24k : 4 * 2 * 3 * k - 1 = 24 * k - 1 := by omega
  have heq : (4 * 2 * 3 * k - 1) * q = 3 * n + 2 := by rw [h24k]; linarith
  exact hasPosSol_of_form2_type2 hn (by decide) (by decide) hk hq_pos heq

/-- Cofactor duality for `n + 2`: if `n % 8 = 1` and `(8 * k - 3) ∣ (n + 2)` for `1 ≤ n, k`,
then the cofactor is `≡ 7 (mod 8)`, so `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_two_mod_five {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (8 * k - 3) ∣ (n + 2)) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hdvd
  have h8k : 8 * k - 3 + 3 = 8 * k := by omega
  have hkr : 8 * (k * r) = n + 2 + 3 * r := by nlinarith
  have hr_mod : (r + 1) % 8 = 0 := by omega
  set m := (r + 1) / 8
  have hm : 1 ≤ m := by omega
  have hm_eq : 8 * m - 1 = r := by omega
  apply hasPosSol_of_dvd_add_two hn hm
  rw [hm_eq]
  exact ⟨8 * k - 3, by linarith⟩

/-- Cofactor duality for `2 * n + 1`: if `n % 8 = 1` and `(8 * k - 3) ∣ (2 * n + 1)` for `1 ≤ n, k`,
then the cofactor is `≡ 7 (mod 8)`, so `HasPosSol n`. -/
lemma hasPosSol_of_dvd_two_mul_add_one_mod_five {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (8 * k - 3) ∣ (2 * n + 1)) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hdvd
  have h8k : 8 * k - 3 + 3 = 8 * k := by omega
  have hkr : 8 * (k * r) = 2 * n + 1 + 3 * r := by nlinarith
  have hr_mod : (r + 1) % 8 = 0 := by omega
  set m := (r + 1) / 8
  have hm : 1 ≤ m := by omega
  have hm_eq : 8 * m - 1 = r := by omega
  apply hasPosSol_of_dvd_two_mul_add_one hn hm
  rw [hm_eq]
  exact ⟨8 * k - 3, by linarith⟩

/-- Cofactor duality for `n + 6`: if `n % 24 = 1` and `(24 * k - 7) ∣ (n + 6)` for `1 ≤ n, k`,
then the cofactor is `≡ 23 (mod 24)`, so `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_six_mod_seventeen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn24 : n % 24 = 1)
    (hdvd : (24 * k - 7) ∣ (n + 6)) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hdvd
  have h24k : 24 * k - 7 + 7 = 24 * k := by omega
  have hkr : 24 * (k * r) = n + 6 + 7 * r := by nlinarith
  have hr_mod : (r + 1) % 24 = 0 := by omega
  set m := (r + 1) / 24
  have hm : 1 ≤ m := by omega
  have hm_eq : 24 * m - 1 = r := by omega
  apply hasPosSol_of_dvd_add_six hn hm
  rw [hm_eq]
  exact ⟨24 * k - 7, by linarith⟩

/-- Cofactor duality for `6 * n + 1`: if `n % 24 = 1` and `(24 * k - 7) ∣ (6 * n + 1)` for `1 ≤ n, k`,
then the cofactor is `≡ 23 (mod 24)`, so `HasPosSol n`. -/
lemma hasPosSol_of_dvd_six_mul_add_one_mod_seventeen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn24 : n % 24 = 1)
    (hdvd : (24 * k - 7) ∣ (6 * n + 1)) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hdvd
  have h24k : 24 * k - 7 + 7 = 24 * k := by omega
  have hkr : 24 * (k * r) = 6 * n + 1 + 7 * r := by nlinarith
  have hr_mod : (r + 1) % 24 = 0 := by omega
  set m := (r + 1) / 24
  have hm : 1 ≤ m := by omega
  have hm_eq : 24 * m - 1 = r := by omega
  apply hasPosSol_of_dvd_six_mul_add_one hn hm
  rw [hm_eq]
  exact ⟨24 * k - 7, by linarith⟩

/-- Cofactor duality for `2 * n + 3`: if `n % 24 = 1` and `(24 * k - 5) ∣ (2 * n + 3)` for `1 ≤ n, k`,
then the cofactor is `≡ 23 (mod 24)`, so `HasPosSol n`. -/
lemma hasPosSol_of_dvd_two_mul_add_three_mod_nineteen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn24 : n % 24 = 1)
    (hdvd : (24 * k - 5) ∣ (2 * n + 3)) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hdvd
  have h24k : 24 * k - 5 + 5 = 24 * k := by omega
  have hkr : 24 * (k * r) = 2 * n + 3 + 5 * r := by nlinarith
  have hr_mod : (r + 1) % 24 = 0 := by omega
  set m := (r + 1) / 24
  have hm : 1 ≤ m := by omega
  have hm_eq : 24 * m - 1 = r := by omega
  apply hasPosSol_of_dvd_two_mul_add_three hn hm
  rw [hm_eq]
  exact ⟨24 * k - 5, by linarith⟩

/-- Cofactor duality for `3 * n + 2`: if `n % 24 = 1` and `(24 * k - 5) ∣ (3 * n + 2)` for `1 ≤ n, k`,
then the cofactor is `≡ 23 (mod 24)`, so `HasPosSol n`. -/
lemma hasPosSol_of_dvd_three_mul_add_two_mod_nineteen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn24 : n % 24 = 1)
    (hdvd : (24 * k - 5) ∣ (3 * n + 2)) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hdvd
  have h24k : 24 * k - 5 + 5 = 24 * k := by omega
  have hkr : 24 * (k * r) = 3 * n + 2 + 5 * r := by nlinarith
  have hr_mod : (r + 1) % 24 = 0 := by omega
  set m := (r + 1) / 24
  have hm : 1 ≤ m := by omega
  have hm_eq : 24 * m - 1 = r := by omega
  apply hasPosSol_of_dvd_three_mul_add_two hn hm
  rw [hm_eq]
  exact ⟨24 * k - 5, by linarith⟩

/-- If `n % 4 = 1` and `(7 * k - 1) ∣ (n + 7) / 4` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_seven_mod_six {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn4 : n % 4 = 1)
    (hdvd : (7 * k - 1) ∣ (n + 7) / 4) :
    HasPosSol n := by
  have hn7 : 4 * ((n + 7) / 4) = n + 7 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at hn7
  have hm1 : 1 ≤ m := by nlinarith
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 1) (a' := (7 * k - 1) * m)
    (b := 7 * k - 1) (b' := m) (q := k) (s := 7) (x := (7 * k - 1) * m)
    (by omega) hm1 hk (by omega) (by ring) (by ring) (by omega)

/-- If `n % 8 = 1` and `(7 * k - 2) ∣ (n + 7) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_seven_mod_five {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (7 * k - 2) ∣ (n + 7) / 8) :
    HasPosSol n := by
  have hn7 : 8 * ((n + 7) / 8) = n + 7 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at hn7
  have hm1 : 1 ≤ m := by nlinarith
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 2) (a' := (7 * k - 2) * m)
    (b := 7 * k - 2) (b' := 2 * m) (q := k) (s := 7) (x := 2 * ((7 * k - 2) * m))
    (by omega) (by omega) hk (by omega) (by ring) (by ring) (by omega)

/-- If `n % 8 = 1` and `(7 * k - 4) ∣ (n + 7) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_seven_mod_three {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (7 * k - 4) ∣ (n + 7) / 8) :
    HasPosSol n := by
  have hn7 : 8 * ((n + 7) / 8) = n + 7 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at hn7
  have hm1 : 1 ≤ m := by nlinarith
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 1) (a' := 2 * ((7 * k - 4) * m))
    (b := 2 * (7 * k - 4)) (b' := m) (q := 2 * k - 1) (s := 7) (x := 2 * ((7 * k - 4) * m))
    (by omega) hm1 (by omega) (by omega) (by ring) (by ring) (by omega)

/-- If `n % 4 = 1` and `(7 * k - 1) ∣ (7 * n + 1) / 4` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_seven_mul_add_one_mod_six {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn4 : n % 4 = 1)
    (hdvd : (7 * k - 1) ∣ (7 * n + 1) / 4) :
    HasPosSol n := by
  have h7n : 4 * ((7 * n + 1) / 4) = 7 * n + 1 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h7n
  have hm1 : 1 ≤ m := by nlinarith
  have h7k : 7 * k - 1 + 1 = 7 * k := by omega
  exact hasPosSol_of_type1 hn (a := 1) (b := 7 * k - 1) (c := k) (d := m)
    le_rfl (by omega) hk hm1 (by nlinarith)

/-- If `n % 8 = 1` and `(7 * k - 2) ∣ (7 * n + 1) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_seven_mul_add_one_mod_five {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (7 * k - 2) ∣ (7 * n + 1) / 8) :
    HasPosSol n := by
  have h7n : 8 * ((7 * n + 1) / 8) = 7 * n + 1 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h7n
  have hm1 : 1 ≤ m := by nlinarith
  have h7k : 7 * k - 2 + 2 = 7 * k := by omega
  exact hasPosSol_of_type1 hn (a := 2) (b := 7 * k - 2) (c := k) (d := m)
    (by decide) (by omega) hk hm1 (by nlinarith)

/-- If `n % 8 = 1` and `(7 * k - 4) ∣ (7 * n + 1) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_seven_mul_add_one_mod_three {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (7 * k - 4) ∣ (7 * n + 1) / 8) :
    HasPosSol n := by
  have h7n : 8 * ((7 * n + 1) / 8) = 7 * n + 1 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h7n
  have hm1 : 1 ≤ m := by nlinarith
  have h7k : 7 * k - 4 + 4 = 7 * k := by omega
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  exact hasPosSol_of_type1 hn (a := 1) (b := 2 * (7 * k - 4)) (c := 2 * k - 1) (d := m)
    le_rfl (by omega) (by omega) hm1 (by nlinarith)

/-- If `n % 4 = 1` and `(15 * k - 1) ∣ (n + 15) / 4` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_fifteen_mod_fourteen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn4 : n % 4 = 1)
    (hdvd : (15 * k - 1) ∣ (n + 15) / 4) :
    HasPosSol n := by
  have hn15 : 4 * ((n + 15) / 4) = n + 15 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at hn15
  have hm1 : 1 ≤ m := by nlinarith
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 1) (a' := (15 * k - 1) * m)
    (b := 15 * k - 1) (b' := m) (q := k) (s := 15) (x := (15 * k - 1) * m)
    (by omega) hm1 hk (by omega) (by ring) (by ring) (by omega)

/-- If `n % 8 = 1` and `(15 * k - 2) ∣ (n + 15) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_fifteen_mod_thirteen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (15 * k - 2) ∣ (n + 15) / 8) :
    HasPosSol n := by
  have hn15 : 8 * ((n + 15) / 8) = n + 15 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at hn15
  have hm1 : 1 ≤ m := by nlinarith
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 2) (a' := (15 * k - 2) * m)
    (b := 15 * k - 2) (b' := 2 * m) (q := k) (s := 15) (x := 2 * ((15 * k - 2) * m))
    (by omega) (by omega) hk (by omega) (by ring) (by ring) (by omega)

/-- If `n % 8 = 1` and `(15 * k - 8) ∣ (n + 15) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_fifteen_mod_seven {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (15 * k - 8) ∣ (n + 15) / 8) :
    HasPosSol n := by
  have hn15 : 8 * ((n + 15) / 8) = n + 15 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at hn15
  have hm1 : 1 ≤ m := by nlinarith
  exact hasPosSol_of_form7_type2 hn (by omega) (a := 1) (a' := 2 * ((15 * k - 8) * m))
    (b := 2 * (15 * k - 8)) (b' := m) (q := 2 * k - 1) (s := 15) (x := 2 * ((15 * k - 8) * m))
    (by omega) hm1 (by omega) (by omega) (by ring) (by ring) (by omega)

/-- If `n % 4 = 1` and `(15 * k - 4) ∣ (n + 15) / 4` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_fifteen_mod_eleven {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn4 : n % 4 = 1)
    (hdvd : (15 * k - 4) ∣ (n + 15) / 4) :
    HasPosSol n := by
  have hn15 : 4 * ((n + 15) / 4) = n + 15 := by omega
  obtain ⟨m, hm⟩ := hdvd
  have hx : 1 ≤ (n + 15) / 4 := by omega
  have huv : (15 * k - 4) * ((15 * k - 4) * m * m) = ((n + 15) / 4) * ((n + 15) / 4) := by
    rw [hm]; ring
  have hdvd15 : 15 ∣ (4 * (15 * k - 4) + 1) := ⟨4 * k - 1, by omega⟩
  exact hasPosSol_of_form1_type1_dvd hn hx hn15 huv hdvd15

/-- If `n % 4 = 1` and `(15 * k - 1) ∣ (15 * n + 1) / 4` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_fifteen_mul_add_one_mod_fourteen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn4 : n % 4 = 1)
    (hdvd : (15 * k - 1) ∣ (15 * n + 1) / 4) :
    HasPosSol n := by
  have h15n : 4 * ((15 * n + 1) / 4) = 15 * n + 1 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h15n
  have hm1 : 1 ≤ m := by nlinarith
  have h15k : 15 * k - 1 + 1 = 15 * k := by omega
  exact hasPosSol_of_type1 hn (a := 1) (b := 15 * k - 1) (c := k) (d := m)
    le_rfl (by omega) hk hm1 (by nlinarith)

/-- If `n % 8 = 1` and `(15 * k - 2) ∣ (15 * n + 1) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_fifteen_mul_add_one_mod_thirteen {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (15 * k - 2) ∣ (15 * n + 1) / 8) :
    HasPosSol n := by
  have h15n : 8 * ((15 * n + 1) / 8) = 15 * n + 1 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h15n
  have hm1 : 1 ≤ m := by nlinarith
  have h15k : 15 * k - 2 + 2 = 15 * k := by omega
  exact hasPosSol_of_type1 hn (a := 2) (b := 15 * k - 2) (c := k) (d := m)
    (by decide) (by omega) hk hm1 (by nlinarith)

/-- If `n % 8 = 1` and `(15 * k - 8) ∣ (15 * n + 1) / 8` for `1 ≤ n, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_fifteen_mul_add_one_mod_seven {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hn8 : n % 8 = 1)
    (hdvd : (15 * k - 8) ∣ (15 * n + 1) / 8) :
    HasPosSol n := by
  have h15n : 8 * ((15 * n + 1) / 8) = 15 * n + 1 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [hm] at h15n
  have hm1 : 1 ≤ m := by nlinarith
  have h15k : 15 * k - 8 + 8 = 15 * k := by omega
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  exact hasPosSol_of_type1 hn (a := 1) (b := 2 * (15 * k - 8)) (c := 2 * k - 1) (d := m)
    le_rfl (by omega) (by omega) hm1 (by nlinarith)

/-- Coprimality-free `s * k = x + u` criterion:
If `4 * x = n + s`, `s * k = x + u`, and `u ∣ n * x * k` for `1 ≤ n, x, k`, then `HasPosSol n`. -/
lemma hasPosSol_of_s_dvd_x_add_u {n s x k u : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hk : 1 ≤ k)
    (hx_eq : 4 * x = n + s) (hk_eq : s * k = x + u) (hdvd : u ∣ n * x * k) :
    HasPosSol n := by
  have hu : 4 * k * x = x + n * k + u := by nlinarith
  exact hasPosSol_of_dvd_nxk hn hx hk hu hdvd

/-- Unified `(4 * k - 1) * a * b * w = (a + b) * n * k` criterion:
For any `1 ≤ n, k, a, b, w`, if `(4 * k - 1) * a * b * w = (a + b) * n * k`, then `HasPosSol n`
via denominators `x = b * w, y = a * w, z = n * k`. -/
lemma hasPosSol_of_abd_eq {n k a b w : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hw : 1 ≤ w)
    (heq : (4 * k - 1) * a * b * w = (a + b) * n * k) :
    HasPosSol n := by
  rw [hasPosSol_iff_poly n hn]
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  refine ⟨b * w, a * w, n * k,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * (b * w) * (a * w) * (n * k)
      = ((4 * k - 1 + 1) * a * b * w) * (n * w) := by rw [h4k]; ring
    _ = ((4 * k - 1) * a * b * w + a * b * w) * (n * w) := by ring
    _ = ((a + b) * n * k + a * b * w) * (n * w) := by rw [heq]
    _ = n * ((b * w) * (a * w) + (b * w) * (n * k) + (a * w) * (n * k)) := by ring

/-- Divisibility version of `hasPosSol_of_abd_eq`:
If `(4 * k - 1) * a * b ∣ (a + b) * n * k` for `1 ≤ n, k, a, b`, then `HasPosSol n`. -/
lemma hasPosSol_of_abd_dvd {n k a b : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hdvd : ((4 * k - 1) * a * b) ∣ ((a + b) * n * k)) :
    HasPosSol n := by
  obtain ⟨w, hw_eq⟩ := hdvd
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp at hw_eq
      rcases hw_eq with (⟨rfl, rfl⟩ | rfl) | rfl <;> omega
    · exact hpos
  exact hasPosSol_of_abd_eq hn hk ha hb hw hw_eq.symm

/-- General `n + 4 * c^2 * d` divisor criterion:
For any `1 ≤ n, c, d, k`, if `(4 * c * d * k - 1) ∣ (n + 4 * c * c * d)`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_four_sq_mul {n c d k : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hdvd : (4 * c * d * k - 1) ∣ (n + 4 * c * c * d)) :
    HasPosSol n := by
  have hr : 1 ≤ c * d * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have huv : (c * c * d) * (d * k * k) = (c * d * k) * (c * d * k) := by ring
  have hdvd' : (4 * (c * d * k) - 1) ∣ (n + 4 * (c * c * d)) := by
    convert hdvd using 2 <;> ring
  exact hasPosSol_of_form8_dvd hn hr huv hdvd'

/-- Closed-form solutions modulo 11:
If `n % 11 ∈ {7, 8, 10}`, then `HasPosSol n`. -/
lemma hasPosSol_of_mod_eleven {n : ℕ} (hn : 1 ≤ n)
    (h11 : n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 10) :
    HasPosSol n := by
  rcases h11 with h7 | h8 | h10
  · refine hasPosSol_of_form8_dvd hn (k := 3) (u := 1) (v := 9) (by decide) (by ring) ?_
    exact ⟨(n + 4) / 11, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 3) (u := 9) (v := 1) (by decide) (by ring) ?_
    exact ⟨(n + 36) / 11, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 3) (u := 3) (v := 3) (by decide) (by ring) ?_
    exact ⟨(n + 12) / 11, by omega⟩

/-- Closed-form solutions for `n % 11 ∈ {2, 6}` when `n % 36 = 25`:
Then `9 ∣ (n + 11) / 4`, unlocking `u = 27` and `u = 81` at `s = 11`. -/
lemma hasPosSol_of_mod_eleven_of_mod_36 {n : ℕ} (hn : 1 ≤ n) (hn36 : n % 36 = 25)
    (h11 : n % 11 = 2 ∨ n % 11 = 6) :
    HasPosSol n := by
  set x := (n + 11) / 4
  have hx_eq : 4 * x = n + 11 := by omega
  have hx : 1 ≤ x := by omega
  rcases h11 with h2 | h6
  · set k := (x + 27) / 11
    have hk_eq : 11 * k = x + 27 := by omega
    have hk : 1 ≤ k := by omega
    have hdvd : 27 ∣ n * x * k := by
      refine ⟨n * (x / 9) * (k / 3), ?_⟩
      have hx9 : 9 * (x / 9) = x := by omega
      have hk3 : 3 * (k / 3) = k := by omega
      calc
        n * x * k = n * (9 * (x / 9)) * (3 * (k / 3)) := by rw [hx9, hk3]
        _ = 27 * (n * (x / 9) * (k / 3)) := by ring
    exact hasPosSol_of_s_dvd_x_add_u hn hx hk hx_eq hk_eq hdvd
  · set k := (x + 81) / 11
    have hk_eq : 11 * k = x + 81 := by omega
    have hk : 1 ≤ k := by omega
    have hdvd : 81 ∣ n * x * k := by
      refine ⟨n * (x / 9) * (k / 9), ?_⟩
      have hx9 : 9 * (x / 9) = x := by omega
      have hk9 : 9 * (k / 9) = k := by omega
      calc
        n * x * k = n * (9 * (x / 9)) * (9 * (k / 9)) := by rw [hx9, hk9]
        _ = 81 * (n * (x / 9) * (k / 9)) := by ring
    exact hasPosSol_of_s_dvd_x_add_u hn hx hk hx_eq hk_eq hdvd

/-- Closed-form solutions modulo 23:
If `n % 23 ∈ {7, 10, 11, 15, 17, 19, 20, 21, 22}`, then `HasPosSol n`. -/
lemma hasPosSol_of_mod_twenty_three {n : ℕ} (hn : 1 ≤ n)
    (h23 : n % 23 = 7 ∨ n % 23 = 10 ∨ n % 23 = 11 ∨ n % 23 = 15 ∨ n % 23 = 17 ∨
           n % 23 = 19 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22) :
    HasPosSol n := by
  rcases h23 with h7 | h10 | h11 | h15 | h17 | h19 | h20 | h21 | h22
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 4) (v := 9) (by decide) (by ring) ?_
    exact ⟨(n + 16) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 9) (v := 4) (by decide) (by ring) ?_
    exact ⟨(n + 36) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 3) (v := 12) (by decide) (by ring) ?_
    exact ⟨(n + 12) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 2) (v := 18) (by decide) (by ring) ?_
    exact ⟨(n + 8) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 36) (v := 1) (by decide) (by ring) ?_
    exact ⟨(n + 144) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 1) (v := 36) (by decide) (by ring) ?_
    exact ⟨(n + 4) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 18) (v := 2) (by decide) (by ring) ?_
    exact ⟨(n + 72) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 12) (v := 3) (by decide) (by ring) ?_
    exact ⟨(n + 48) / 23, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 6) (u := 6) (v := 6) (by decide) (by ring) ?_
    exact ⟨(n + 24) / 23, by omega⟩

/-- Closed-form solutions for `n % 23 ∈ {5, 14}` when `n % 16 = 9`:
Then `4 ∣ (n + 23) / 4`, unlocking `u = 16` and `u = 8` at `s = 23`. -/
lemma hasPosSol_of_mod_twenty_three_of_mod_16 {n : ℕ} (hn : 1 ≤ n) (hn16 : n % 16 = 9)
    (h23 : n % 23 = 5 ∨ n % 23 = 14) :
    HasPosSol n := by
  set x := (n + 23) / 4
  have hx_eq : 4 * x = n + 23 := by omega
  have hx : 1 ≤ x := by omega
  rcases h23 with h5 | h14
  · set k := (x + 16) / 23
    have hk_eq : 23 * k = x + 16 := by omega
    have hk : 1 ≤ k := by omega
    have hdvd : 16 ∣ n * x * k := by
      refine ⟨n * (x / 4) * (k / 4), ?_⟩
      have hx4 : 4 * (x / 4) = x := by omega
      have hk4 : 4 * (k / 4) = k := by omega
      calc
        n * x * k = n * (4 * (x / 4)) * (4 * (k / 4)) := by rw [hx4, hk4]
        _ = 16 * (n * (x / 4) * (k / 4)) := by ring
    exact hasPosSol_of_s_dvd_x_add_u hn hx hk hx_eq hk_eq hdvd
  · set k := (x + 8) / 23
    have hk_eq : 23 * k = x + 8 := by omega
    have hk : 1 ≤ k := by omega
    have hdvd : 8 ∣ n * x * k := by
      refine ⟨n * (x / 4) * (k / 2), ?_⟩
      have hx4 : 4 * (x / 4) = x := by omega
      have hk2 : 2 * (k / 2) = k := by omega
      calc
        n * x * k = n * (4 * (x / 4)) * (2 * (k / 2)) := by rw [hx4, hk2]
        _ = 8 * (n * (x / 4) * (k / 2)) := by ring
    exact hasPosSol_of_s_dvd_x_add_u hn hx hk hx_eq hk_eq hdvd

/-- An odd integer `4 * P + 1` is a square if and only if `P = K * (K - 1)` is a pronic number. -/
theorem isSquare_four_mul_add_one_iff (P : ℕ) :
    IsSquare (4 * P + 1) ↔ ∃ K : ℕ, 1 ≤ K ∧ P = K * (K - 1) := by
  constructor
  · rintro ⟨r, hr⟩
    rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
    · obtain ⟨k, rfl⟩ : 2 ∣ r := Nat.dvd_of_mod_eq_zero h0
      have : 4 * P + 1 = 4 * (k * k) := by linarith [hr]
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 * k + 1 := ⟨r / 2, by omega⟩
      refine ⟨k + 1, by omega, ?_⟩
      simp only [add_tsub_cancel_right]
      nlinarith
  · rintro ⟨K, hK, rfl⟩
    refine ⟨2 * K - 1, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp only [add_tsub_cancel_right]
    have h2k : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h2k]
    ring

/-- No prime number is a square. -/
lemma not_isSquare_of_prime {p : ℕ} (hp : Nat.Prime p) : ¬ IsSquare p := by
  rintro ⟨r, rfl⟩
  rcases Nat.prime_mul_iff.mp hp with ⟨hp1, rfl⟩ | ⟨hp1, rfl⟩ <;> exact hp1.ne_one rfl

/-- Reduction of the Erdős–Straus Conjecture to non-squares `n ≡ 1 (mod 24)`:
If every non-square `n ≡ 1 (mod 24)` satisfies `HasPosSol n`, then every `n > 2` satisfies `HasStrictSol n`. -/
theorem hasStrictSol_of_nonSquares_mod_24
    (h_nonSq : ∀ n : ℕ, ¬ IsSquare n → n % 24 = 1 → HasPosSol n) :
    ∀ n : ℕ, 2 < n → HasStrictSol n := by
  apply hasStrictSol_of_primes_mod_24
  intro p hp hp24
  exact h_nonSq p (not_isSquare_of_prime hp) hp24

/-- Symmetric `(k, m)` criterion in either divisibility direction (`u ∣ n * (P + m) * k` or `u ∣ n * (P + k) * m`). -/
lemma hasPosSol_of_P_km_dvd_symm {n P k m u : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn_eq : n = 4 * P + 1) (hkm : 4 * k * m = P + k + m + u)
    (hdvd : u ∣ n * (P + m) * k ∨ u ∣ n * (P + k) * m) :
    HasPosSol n := by
  rcases hdvd with h1 | h2
  · exact hasPosSol_of_P_km_dvd hk hm hn_eq hkm h1
  · exact hasPosSol_of_P_km_dvd hm hk hn_eq (by linarith) h2

/-- Pronic-number parameterization of the Erdős–Straus equation:
For `1 ≤ k ≤ m`, `(k + m) * (k + m - 1) = 4 * k * m - k - m + (m - k)^2`.
Thus if `(k + m) * (k + m - 1) = P + u + (m - k) * (m - k)` and `u ∣ n * (P + m) * k` (or `u ∣ n * (P + k) * m`),
then `HasPosSol n`. -/
lemma hasPosSol_of_pronic_eq {n P k m u : ℕ} (hk : 1 ≤ k) (hkm_le : k ≤ m)
    (hn_eq : n = 4 * P + 1)
    (hpronic : (k + m) * (k + m - 1) = P + u + (m - k) * (m - k))
    (hdvd : u ∣ n * (P + m) * k ∨ u ∣ n * (P + k) * m) :
    HasPosSol n := by
  have hm : 1 ≤ m := le_trans hk hkm_le
  have hsub1 : k + m - 1 + 1 = k + m := by omega
  have hsub2 : m - k + k = m := Nat.sub_add_cancel hkm_le
  have hkm : 4 * k * m = P + k + m + u := by nlinarith
  exact hasPosSol_of_P_km_dvd_symm hk hm hn_eq hkm hdvd

/-- Universal Divisor-Pair Theorem for Erdős–Straus:
For any `n, x, s ≥ 1` with `4 * x = n + s`, if `d₁ ∣ n * x`, `d₂ ∣ n * x`, and `s ∣ (d₁ + d₂)`
with `1 ≤ d₁, d₂`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_nx_add {n x s d₁ d₂ : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hd₁_pos : 1 ≤ d₁) (hd₂_pos : 1 ≤ d₂)
    (hx_eq : 4 * x = n + s) (hd₁ : d₁ ∣ n * x) (hd₂ : d₂ ∣ n * x) (hs : s ∣ (d₁ + d₂)) :
    HasPosSol n := by
  obtain ⟨w₁, hw₁⟩ := hd₁
  obtain ⟨w₂, hw₂⟩ := hd₂
  obtain ⟨k, hk⟩ := hs
  have hnx : 1 ≤ n * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hw₁_pos : 1 ≤ w₁ := by nlinarith
  have hw₂_pos : 1 ≤ w₂ := by nlinarith
  have hk_pos : 1 ≤ k := by nlinarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, w₁ * k, w₂ * k, hx,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * (w₁ * k) * (w₂ * k)
      = (4 * x) * w₁ * w₂ * k * k := by ring
    _ = (n + s) * w₁ * w₂ * k * k := by rw [hx_eq]
    _ = n * (w₁ * w₂ * k * k) + (s * k) * w₁ * w₂ * k := by ring
    _ = n * (w₁ * w₂ * k * k) + (d₁ + d₂) * w₁ * w₂ * k := by rw [← hk]
    _ = n * (w₁ * w₂ * k * k) + (d₁ * w₁) * w₂ * k + (d₂ * w₂) * w₁ * k := by ring
    _ = n * (w₁ * w₂ * k * k) + (n * x) * w₂ * k + (n * x) * w₁ * k := by rw [← hw₁, ← hw₂]
    _ = n * (x * (w₁ * k) + x * (w₂ * k) + (w₁ * k) * (w₂ * k)) := by ring

/-- Cofactor-dual `(s, d₁, d₂)` Type II criterion:
For any `1 ≤ n, s, d₁, d₂`, if `(4 * d₁) ∣ (n + s)` and `(4 * s * d₂) ∣ (n + s + 4 * d₁ * d₂)`,
then `HasPosSol n`. -/
lemma hasPosSol_of_d1_d2_s {n s d₁ d₂ : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (h1 : (4 * d₁) ∣ (n + s)) (h2 : (4 * s * d₂) ∣ (n + s + 4 * d₁ * d₂)) :
    HasPosSol n := by
  obtain ⟨w₁, hw₁⟩ := h1
  obtain ⟨w₂, hw₂⟩ := h2
  have hw₁_pos : 1 ≤ w₁ := by
    rcases Nat.eq_zero_or_pos w₁ with rfl | hpos
    · omega
    · exact hpos
  have hw₂_pos : 1 ≤ w₂ := by
    rcases Nat.eq_zero_or_pos w₂ with rfl | hpos
    · simp at hw₂; omega
    · exact hpos
  have hx : 1 ≤ d₁ * w₁ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk : 1 ≤ d₂ * w₂ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (d₁ * w₁) = n + s := by linarith
  have hk_eq : s * (d₂ * w₂) = d₁ * w₁ + d₁ * d₂ := by nlinarith
  have hdvd : (d₁ * d₂) ∣ n * (d₁ * w₁) * (d₂ * w₂) := ⟨n * w₁ * w₂, by ring⟩
  exact hasPosSol_of_s_dvd_x_add_u hn hx hk hx_eq hk_eq hdvd

/-- Cofactor-dual `(s, d₁, d₂)` Type I criterion:
For any `1 ≤ n, s, d₁, d₂`, if `(4 * d₁) ∣ (n + s)` and `(4 * s * d₂) ∣ (n + s + 4 * n * d₁ * d₂)`,
then `HasPosSol n`. -/
lemma hasPosSol_of_d1_d2_s_type1 {n s d₁ d₂ : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (h1 : (4 * d₁) ∣ (n + s)) (h2 : (4 * s * d₂) ∣ (n + s + 4 * n * d₁ * d₂)) :
    HasPosSol n := by
  obtain ⟨w₁, hw₁⟩ := h1
  obtain ⟨w₂, hw₂⟩ := h2
  have hw₁_pos : 1 ≤ w₁ := by
    rcases Nat.eq_zero_or_pos w₁ with rfl | hpos
    · omega
    · exact hpos
  have hw₂_pos : 1 ≤ w₂ := by
    rcases Nat.eq_zero_or_pos w₂ with rfl | hpos
    · simp at hw₂; omega
    · exact hpos
  have hx : 1 ≤ d₁ * w₁ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk : 1 ≤ d₂ * w₂ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (d₁ * w₁) = n + s := by linarith
  have hk_eq : s * (d₂ * w₂) = d₁ * w₁ + n * d₁ * d₂ := by nlinarith
  have hdvd : (n * d₁ * d₂) ∣ n * (d₁ * w₁) * (d₂ * w₂) := ⟨w₁ * w₂, by ring⟩
  exact hasPosSol_of_s_dvd_x_add_u hn hx hk hx_eq hk_eq hdvd

/-- Unified `n * B + C` divisor criterion (subsumes Formulation 2 Type I and Type II without coprimality):
For any `1 ≤ n, B, C` and any `s`, if `(4 * B * C) ∣ (n + s)` and `s ∣ (n * B + C)`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_nB_add_C {n B C s : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (h1 : (4 * B * C) ∣ (n + s)) (h2 : s ∣ (n * B + C)) :
    HasPosSol n := by
  obtain ⟨A, hA⟩ := h1
  have hA_pos : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hpos
    · simp at hA; omega
    · exact hpos
  have hx : 1 ≤ A * B * C := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd₁ : 1 ≤ n * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (A * B * C) = n + s := by linarith
  have hdvd₁ : (n * B) ∣ n * (A * B * C) := ⟨A * C, by ring⟩
  have hdvd₂ : C ∣ n * (A * B * C) := ⟨n * A * B, by ring⟩
  exact hasPosSol_of_dvd_nx_add hn hx hd₁ hC hx_eq hdvd₁ hdvd₂ h2

/-- Master `4 * M ∣ (n + s)` divisor-pair criterion:
For any `1 ≤ n, M, u₁, u₂` and `s`, if `(4 * M) ∣ (n + s)`, `u₁ ∣ n * M`, `u₂ ∣ n * M`,
and `(4 * M * s) ∣ ((n + s) * u₁ + 4 * M * u₂)`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_nM {n M s u₁ u₂ : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M) (hu₁ : 1 ≤ u₁) (hu₂ : 1 ≤ u₂)
    (h1 : (4 * M) ∣ (n + s)) (hd₁ : u₁ ∣ n * M) (hd₂ : u₂ ∣ n * M)
    (h2 : (4 * M * s) ∣ ((n + s) * u₁ + 4 * M * u₂)) :
    HasPosSol n := by
  obtain ⟨A, hA⟩ := h1
  obtain ⟨v₁, hv₁⟩ := hd₁
  obtain ⟨v₂, hv₂⟩ := hd₂
  obtain ⟨w, hw⟩ := h2
  have hA_pos : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hpos
    · simp at hA; omega
    · exact hpos
  have hx : 1 ≤ M * A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hd₁_pos : 1 ≤ A * u₁ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (M * A) = n + s := by linarith
  have hdvd₁ : (A * u₁) ∣ n * (M * A) := ⟨v₁, by linear_combination A * hv₁⟩
  have hdvd₂ : u₂ ∣ n * (M * A) := ⟨v₂ * A, by linear_combination A * hv₂⟩
  have hs : s ∣ (A * u₁ + u₂) := by
    refine ⟨w, ?_⟩
    have h4M : 0 < 4 * M := by positivity
    apply Nat.eq_of_mul_eq_mul_left h4M
    calc
      4 * M * (A * u₁ + u₂) = (4 * M * A) * u₁ + 4 * M * u₂ := by ring
      _ = (n + s) * u₁ + 4 * M * u₂ := by rw [← hA]
      _ = 4 * M * s * w := hw
      _ = 4 * M * (s * w) := by ring
  exact hasPosSol_of_dvd_nx_add hn hx hd₁_pos hu₂ hx_eq hdvd₁ hdvd₂ hs

/-- Complete `s = 7` divisor theorem for `n ≡ 1 (mod 8)`:
If `n % 8 = 1` and `(n + 7) / 8` has a divisor `q` with `q % 7 ∈ {3, 5, 6}`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_seven_all {n q : ℕ} (hn : n % 8 = 1)
    (hq : q ∣ (n + 7) / 8) (hmod : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 8 * ((n + 7) / 8) = n + 7 := by omega
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hx : 1 ≤ 2 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (2 * (q * r)) = n + 7 := by linarith
  rcases hmod with h3 | h5 | h6
  · have hn7 : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
    rcases hn7 with hn0 | hn1 | hn2 | hn3 | hn4 | hn5 | hn6
    · have h7 : 7 ∣ (q * r) := by
        have : 7 ∣ 8 * (q * r) := ⟨n / 7 + 1, by omega⟩
        exact (by decide : Nat.Coprime 7 8).dvd_of_dvd_mul_left this
      obtain ⟨w, hw⟩ := h7
      exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 7) (d₁ := n) (d₂ := 7)
        hn_pos hx hn_pos (by decide) hx_eq
        ⟨2 * (q * r), by ring⟩ ⟨n * 2 * w, by linear_combination 2 * n * hw⟩ ⟨n / 7 + 1, by omega⟩
    · have hqr : (q * r) % 7 = 1 := by omega
      have hmul_mod : (q * r) % 7 = ((q % 7) * (r % 7)) % 7 := Nat.mul_mod q r 7
      rw [h3] at hmul_mod
      have hr5 : r % 7 = 5 := by omega
      exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 7) (d₁ := r) (d₂ := 2)
        hn_pos hx hr_pos (by decide) hx_eq
        ⟨n * 2 * q, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(r + 2) / 7, by omega⟩
    · have hnq_mod : (n * q) % 7 = ((n % 7) * (q % 7)) % 7 := Nat.mul_mod n q 7
      rw [hn2, h3] at hnq_mod
      exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 7) (d₁ := n * q) (d₂ := 1)
        hn_pos hx (Nat.mul_pos hn_pos hq_pos) (by decide) hx_eq
        ⟨2 * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(n * q + 1) / 7, by omega⟩
    · exact hasPosSol_of_mod_eight_eq_one_mod_seven_eq_three hn_pos hn hn3
    · exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 7) (d₁ := q) (d₂ := n)
        hn_pos hx hq_pos hn_pos hx_eq
        ⟨n * 2 * r, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(q + n) / 7, by omega⟩
    · exact hasPosSol_of_mod_eight_eq_one_mod_seven_eq_five hn_pos hn hn5
    · exact hasPosSol_of_mod_eight_eq_one_mod_seven_eq_six hn_pos hn hn6
  · exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 7) (d₁ := q) (d₂ := 2)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(q + 2) / 7, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 7) (d₁ := q) (d₂ := 1)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(q + 1) / 7, by omega⟩

/-- Complete `s = 15` divisor theorem for `n ≡ 1 (mod 24)`:
If `n % 24 = 1` and `(n + 15) / 8` has a divisor `q` with `q % 15 ∈ {7, 11, 13, 14}`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_fifteen_all {n q : ℕ} (hn : n % 24 = 1)
    (hq : q ∣ (n + 15) / 8) (hmod : q % 15 = 7 ∨ q % 15 = 11 ∨ q % 15 = 13 ∨ q % 15 = 14) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hn4 : n % 4 = 1 := by omega
  have hY : 8 * ((n + 15) / 8) = n + 15 := by omega
  have hn15 : n % 15 = 1 ∨ n % 15 = 4 ∨ n % 15 = 7 ∨ n % 15 = 10 ∨ n % 15 = 13 := by omega
  clear hn
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr8 : 8 * (q * r) = n + 15 := by linarith
  clear hY hr
  have hx : 1 ≤ 2 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (2 * (q * r)) = n + 15 := by linarith
  rcases hmod with h7 | h11 | h13 | h14
  · exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 15) (d₁ := 2 * q) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(2 * q + 1) / 15, by omega⟩
  · rcases hn15 with hn1 | hn4' | hn7 | hn10 | hn13
    · have hqr : (q * r) % 15 = 2 := by omega
      have hmul_mod : (q * r) % 15 = ((q % 15) * (r % 15)) % 15 := Nat.mul_mod q r 15
      rw [h11] at hmul_mod
      have hr7 : r % 15 = 7 := by omega
      clear hqr8 hn1 hqr hmul_mod h11
      exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 15) (d₁ := 2 * r) (d₂ := 1)
        hn_pos hx (by omega) (by decide) hx_eq
        ⟨n * q, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(2 * r + 1) / 15, by omega⟩
    · clear hqr8
      exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 15) (d₁ := q) (d₂ := n)
        hn_pos hx hq_pos hn_pos hx_eq
        ⟨n * 2 * r, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(q + n) / 15, by omega⟩
    · exact hasPosSol_of_mod_four_eq_one_mod_five_eq_two hn_pos hn4 (by omega)
    · have h5 : 5 ∣ (q * r) := by
        have : 5 ∣ 8 * (q * r) := ⟨n / 5 + 3, by omega⟩
        exact (by decide : Nat.Coprime 5 8).dvd_of_dvd_mul_left this
      obtain ⟨w, hw⟩ := h5
      clear hqr8 h11
      exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 15) (d₁ := 5) (d₂ := n)
        hn_pos hx (by decide) hn_pos hx_eq
        ⟨n * 2 * w, by linear_combination 2 * n * hw⟩ ⟨2 * (q * r), by ring⟩ ⟨(5 + n) / 15, by omega⟩
    · exact hasPosSol_of_mod_four_eq_one_mod_five_eq_three hn_pos hn4 (by omega)
  · clear hqr8 hn15
    exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 15) (d₁ := q) (d₂ := 2)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(q + 2) / 15, by omega⟩
  · clear hqr8 hn15
    exact hasPosSol_of_dvd_nx_add (x := 2 * (q * r)) (s := 15) (d₁ := q) (d₂ := 1)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(q + 1) / 15, by omega⟩

/-- Complete `s = 11` quadratic-nonresidue divisor theorem for `n ≡ 1 (mod 12)`:
If `n % 12 = 1` and `(n + 11) / 12` has a divisor `q` with `q % 11 ∈ {7, 8, 10}`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_eleven_qnr {n q : ℕ} (hn : n % 12 = 1)
    (hq : q ∣ (n + 11) / 12) (hmod : q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 12 * ((n + 11) / 12) = n + 11 := by omega
  clear hn
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hx : 1 ≤ 3 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (3 * (q * r)) = n + 11 := by linarith
  rcases hmod with h7 | h8 | h10
  · exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * q) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(3 * q + 1) / 11, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := 3)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(q + 3) / 11, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := 1)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(q + 1) / 11, by omega⟩

/-- Complete `s = 11` quadratic-nonresidue divisor theorem for all quadratic residue classes of `n (mod 11)`:
If `n % 12 = 1`, `n % 11 ∈ {0, 3, 4, 5, 7, 8, 9, 10}`, and `(n + 11) / 12` has a divisor `q`
with `q % 11 ∈ {2, 6, 7, 8, 10}`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_eleven_all {n q : ℕ} (hn : n % 12 = 1)
    (hn11 : n % 11 = 0 ∨ n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨
            n % 11 = 7 ∨ n % 11 = 8 ∨ n % 11 = 9 ∨ n % 11 = 10)
    (hq : q ∣ (n + 11) / 12)
    (hmod : q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    HasPosSol n := by
  rcases hmod with h2 | h6 | h7 | h8 | h10
  · have hn_pos : 1 ≤ n := by omega
    have hY : 12 * ((n + 11) / 12) = n + 11 := by omega
    clear hn
    obtain ⟨r, hr⟩ := hq
    have hq_pos : 1 ≤ q := by omega
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · omega
      · exact hpos
    have hqr12 : 12 * (q * r) = n + 11 := by linarith
    clear hY hr
    have hx : 1 ≤ 3 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hx_eq : 4 * (3 * (q * r)) = n + 11 := by linarith
    rcases hn11 with hn0 | hn3 | hn4 | hn5 | hn7 | hn8 | hn9 | hn10
    · have h11 : 11 ∣ (q * r) := by
        have : 11 ∣ 12 * (q * r) := ⟨n / 11 + 1, by omega⟩
        exact (by decide : Nat.Coprime 11 12).dvd_of_dvd_mul_left this
      obtain ⟨w, hw⟩ := h11
      clear hqr12 h2
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 11) (d₂ := n)
        hn_pos hx (by decide) hn_pos hx_eq
        ⟨n * 3 * w, by linear_combination 3 * n * hw⟩ ⟨3 * (q * r), by ring⟩ ⟨(11 + n) / 11, by omega⟩
    · clear hqr12
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := 3 * n)
        hn_pos hx hq_pos (by omega) hx_eq
        ⟨n * 3 * r, by ring⟩ ⟨q * r, by ring⟩ ⟨(q + 3 * n) / 11, by omega⟩
    · clear hqr12
      have hnq : (n * q) % 11 = ((n % 11) * (q % 11)) % 11 := Nat.mul_mod n q 11
      rw [hn4, h2] at hnq
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := n * q) (d₂ := 3)
        hn_pos hx (Nat.mul_pos hn_pos hq_pos) (by decide) hx_eq
        ⟨3 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(n * q + 3) / 11, by omega⟩
    · clear hqr12
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * q) (d₂ := n)
        hn_pos hx (by omega) hn_pos hx_eq
        ⟨n * r, by ring⟩ ⟨3 * (q * r), by ring⟩ ⟨(3 * q + n) / 11, by omega⟩
    · exact hasPosSol_of_mod_eleven hn_pos (Or.inl hn7)
    · exact hasPosSol_of_mod_eleven hn_pos (Or.inr (Or.inl hn8))
    · clear hqr12
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := n)
        hn_pos hx hq_pos hn_pos hx_eq
        ⟨n * 3 * r, by ring⟩ ⟨3 * (q * r), by ring⟩ ⟨(q + n) / 11, by omega⟩
    · exact hasPosSol_of_mod_eleven hn_pos (Or.inr (Or.inr hn10))
  · have hn_pos : 1 ≤ n := by omega
    have hY : 12 * ((n + 11) / 12) = n + 11 := by omega
    clear hn
    obtain ⟨r, hr⟩ := hq
    have hq_pos : 1 ≤ q := by omega
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · omega
      · exact hpos
    have hqr12 : 12 * (q * r) = n + 11 := by linarith
    clear hY hr
    have hx : 1 ≤ 3 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hx_eq : 4 * (3 * (q * r)) = n + 11 := by linarith
    rcases hn11 with hn0 | hn3 | hn4 | hn5 | hn7 | hn8 | hn9 | hn10
    · have h11 : 11 ∣ (q * r) := by
        have : 11 ∣ 12 * (q * r) := ⟨n / 11 + 1, by omega⟩
        exact (by decide : Nat.Coprime 11 12).dvd_of_dvd_mul_left this
      obtain ⟨w, hw⟩ := h11
      clear hqr12 h6
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 11) (d₂ := n)
        hn_pos hx (by decide) hn_pos hx_eq
        ⟨n * 3 * w, by linear_combination 3 * n * hw⟩ ⟨3 * (q * r), by ring⟩ ⟨(11 + n) / 11, by omega⟩
    · clear hqr12
      have hnq : (n * q) % 11 = ((n % 11) * (q % 11)) % 11 := Nat.mul_mod n q 11
      rw [hn3, h6] at hnq
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * (n * q)) (d₂ := 1)
        hn_pos hx (by omega) (by decide) hx_eq
        ⟨r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(3 * (n * q) + 1) / 11, by omega⟩
    · clear hqr12
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * q) (d₂ := n)
        hn_pos hx (by omega) hn_pos hx_eq
        ⟨n * r, by ring⟩ ⟨3 * (q * r), by ring⟩ ⟨(3 * q + n) / 11, by omega⟩
    · clear hqr12
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := n)
        hn_pos hx hq_pos hn_pos hx_eq
        ⟨n * 3 * r, by ring⟩ ⟨3 * (q * r), by ring⟩ ⟨(q + n) / 11, by omega⟩
    · exact hasPosSol_of_mod_eleven hn_pos (Or.inl hn7)
    · exact hasPosSol_of_mod_eleven hn_pos (Or.inr (Or.inl hn8))
    · clear hqr12
      have hnq : (n * q) % 11 = ((n % 11) * (q % 11)) % 11 := Nat.mul_mod n q 11
      rw [hn9, h6] at hnq
      exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := n * q) (d₂ := 1)
        hn_pos hx (Nat.mul_pos hn_pos hq_pos) (by decide) hx_eq
        ⟨3 * r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(n * q + 1) / 11, by omega⟩
    · exact hasPosSol_of_mod_eleven hn_pos (Or.inr (Or.inr hn10))
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inl h7)
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inr (Or.inl h8))
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inr (Or.inr h10))

/-- Complete `s = 11` divisor theorem for `n ≡ 2 (mod 11)`:
If `n % 12 = 1`, `n % 11 = 2`, and `(n + 11) / 12` has any divisor `q` with `q % 11 ∉ {1, 2}`,
then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_eleven_mod_two {n q : ℕ} (hn : n % 12 = 1) (hn11 : n % 11 = 2)
    (hq : q ∣ (n + 11) / 12) (hq1 : q % 11 ≠ 1) (hq2 : q % 11 ≠ 2) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 12 * ((n + 11) / 12) = n + 11 := by omega
  have ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · omega
    · exact hpos
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr12 : 12 * (q * r) = n + 11 := by linarith
  clear hY hr
  have hx : 1 ≤ 3 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (3 * (q * r)) = n + 11 := by linarith
  have hqr_mod : (q * r) % 11 = 2 := by omega
  have hmul_qr : (q * r) % 11 = ((q % 11) * (r % 11)) % 11 := Nat.mul_mod q r 11
  have hq_cases : q % 11 = 0 ∨ q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨ q % 11 = 6 ∨
      q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 9 ∨ q % 11 = 10 := by omega
  rcases hq_cases with h0 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · rw [h0] at hmul_qr; omega
  · clear hn hqr12 hqr_mod hmul_qr
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * q) (d₂ := n)
      hn_pos hx (by omega) hn_pos hx_eq
      ⟨n * r, by ring⟩ ⟨3 * (q * r), by ring⟩ ⟨(3 * q + n) / 11, by omega⟩
  · clear hn hqr12 hqr_mod hmul_qr
    have hnq : (n * q) % 11 = ((n % 11) * (q % 11)) % 11 := Nat.mul_mod n q 11
    rw [hn11, h4] at hnq
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := n * q) (d₂ := 3)
      hn_pos hx (Nat.mul_pos hn_pos hq_pos) (by decide) hx_eq
      ⟨3 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(n * q + 3) / 11, by omega⟩
  · clear hn hqr12 hqr_mod hmul_qr
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := 3 * n)
      hn_pos hx hq_pos (by omega) hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨q * r, by ring⟩ ⟨(q + 3 * n) / 11, by omega⟩
  · rw [h6] at hmul_qr
    have hr4 : r % 11 = 4 := by omega
    clear hn hqr12 hqr_mod hmul_qr h6
    have hnr : (n * r) % 11 = ((n % 11) * (r % 11)) % 11 := Nat.mul_mod n r 11
    rw [hn11, hr4] at hnr
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := n * r) (d₂ := 3)
      hn_pos hx (Nat.mul_pos hn_pos hr_pos) (by decide) hx_eq
      ⟨3 * q, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(n * r + 3) / 11, by omega⟩
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inl h7)
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inr (Or.inl h8))
  · clear hn hqr12 hqr_mod hmul_qr
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := n)
      hn_pos hx hq_pos hn_pos hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨3 * (q * r), by ring⟩ ⟨(q + n) / 11, by omega⟩
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inr (Or.inr h10))

/-- Complete `s = 11` divisor theorem for `n ≡ 6 (mod 11)`:
If `n % 12 = 1`, `n % 11 = 6`, and `(n + 11) / 12` has any divisor `q` with `q % 11 ∉ {1, 6}`,
then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_eleven_mod_six {n q : ℕ} (hn : n % 12 = 1) (hn11 : n % 11 = 6)
    (hq : q ∣ (n + 11) / 12) (hq1 : q % 11 ≠ 1) (hq6 : q % 11 ≠ 6) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 12 * ((n + 11) / 12) = n + 11 := by omega
  have ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · omega
    · exact hpos
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr12 : 12 * (q * r) = n + 11 := by linarith
  clear hY hr
  have hx : 1 ≤ 3 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (3 * (q * r)) = n + 11 := by linarith
  have hqr_mod : (q * r) % 11 = 6 := by omega
  have hmul_qr : (q * r) % 11 = ((q % 11) * (r % 11)) % 11 := Nat.mul_mod q r 11
  have hq_cases : q % 11 = 0 ∨ q % 11 = 2 ∨ q % 11 = 3 ∨ q % 11 = 4 ∨ q % 11 = 5 ∨
      q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 9 ∨ q % 11 = 10 := by omega
  rcases hq_cases with h0 | h2 | h3 | h4 | h5 | h7 | h8 | h9 | h10
  · rw [h0] at hmul_qr; omega
  · rw [h2] at hmul_qr
    have hr3 : r % 11 = 3 := by omega
    clear hn hqr12 hqr_mod hmul_qr h2
    have hnr : (n * r) % 11 = ((n % 11) * (r % 11)) % 11 := Nat.mul_mod n r 11
    rw [hn11, hr3] at hnr
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * (n * r)) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨q, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(3 * (n * r) + 1) / 11, by omega⟩
  · clear hn hqr12 hqr_mod hmul_qr
    have hnq : (n * q) % 11 = ((n % 11) * (q % 11)) % 11 := Nat.mul_mod n q 11
    rw [hn11, h3] at hnq
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * (n * q)) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(3 * (n * q) + 1) / 11, by omega⟩
  · rw [h4] at hmul_qr
    have hr7 : r % 11 = 7 := by omega
    clear hn hqr12 hqr_mod hmul_qr h4
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := 3 * r) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * q, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(3 * r + 1) / 11, by omega⟩
  · clear hn hqr12 hqr_mod hmul_qr
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := q) (d₂ := n)
      hn_pos hx hq_pos hn_pos hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨3 * (q * r), by ring⟩ ⟨(q + n) / 11, by omega⟩
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inl h7)
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inr (Or.inl h8))
  · clear hn hqr12 hqr_mod hmul_qr
    have hnq : (n * q) % 11 = ((n % 11) * (q % 11)) % 11 := Nat.mul_mod n q 11
    rw [hn11, h9] at hnq
    exact hasPosSol_of_dvd_nx_add (x := 3 * (q * r)) (s := 11) (d₁ := n * q) (d₂ := 1)
      hn_pos hx (Nat.mul_pos hn_pos hq_pos) (by decide) hx_eq
      ⟨3 * r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(n * q + 1) / 11, by omega⟩
  · exact hasPosSol_of_dvd_add_eleven_qnr hn hq (Or.inr (Or.inr h10))

/-- Complete `s = 23` quadratic-nonresidue divisor theorem for `n ≡ 1 (mod 24)`:
If `n % 24 = 1` and `(n + 23) / 24` has a divisor `q` with
`q % 23 ∈ {7, 10, 11, 15, 17, 19, 20, 21, 22}`, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_twenty_three_qnr {n q : ℕ} (hn : n % 24 = 1)
    (hq : q ∣ (n + 23) / 24)
    (hmod : q % 23 = 7 ∨ q % 23 = 10 ∨ q % 23 = 11 ∨ q % 23 = 15 ∨ q % 23 = 17 ∨
            q % 23 = 19 ∨ q % 23 = 20 ∨ q % 23 = 21 ∨ q % 23 = 22) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 24 * ((n + 23) / 24) = n + 23 := by omega
  clear hn
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hx : 1 ≤ 6 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (6 * (q * r)) = n + 23 := by linarith
  clear hY hr
  rcases hmod with h7 | h10 | h11 | h15 | h17 | h19 | h20 | h21 | h22
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := 3 * q) (d₂ := 2)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(3 * q + 2) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := 2 * q) (d₂ := 3)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(2 * q + 3) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := 2 * q) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨n * 6 * (q * r), by ring⟩ ⟨(2 * q + 1) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := 3 * q) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 6 * (q * r), by ring⟩ ⟨(3 * q + 1) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := q) (d₂ := 6)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 6 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(q + 6) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := 6 * q) (d₂ := 1)
      hn_pos hx (by omega) (by decide) hx_eq
      ⟨n * r, by ring⟩ ⟨n * 6 * (q * r), by ring⟩ ⟨(6 * q + 1) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := q) (d₂ := 3)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 6 * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(q + 3) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := q) (d₂ := 2)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 6 * r, by ring⟩ ⟨n * 3 * (q * r), by ring⟩ ⟨(q + 2) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := q) (d₂ := 1)
      hn_pos hx hq_pos (by decide) hx_eq
      ⟨n * 6 * r, by ring⟩ ⟨n * 6 * (q * r), by ring⟩ ⟨(q + 1) / 23, by omega⟩

/-- Universal `B * C ∣ P` divisor theorem:
For any `n = 4 * P + 1` and `1 ≤ B, C` with `B * C ∣ P`, if `n * B + C` has a divisor `q`
such that `(4 * B * C) ∣ (q + 1)`, then `HasPosSol n`. -/
lemma hasPosSol_of_BC_dvd_P {n P B C q : ℕ} (hn_eq : n = 4 * P + 1) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hBC : (B * C) ∣ P) (hq : q ∣ (n * B + C)) (hmod : (4 * B * C) ∣ (q + 1)) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨Q, hQ⟩ := hBC
  obtain ⟨w, hw⟩ := hmod
  have h1 : (4 * B * C) ∣ (n + q) := ⟨Q + w, by linear_combination hn_eq + 4 * hQ + hw⟩
  exact hasPosSol_of_dvd_nB_add_C hn_pos hB hC h1 hq

/-- Universal `B * C ∣ P` cofactor-dual divisor theorem:
For any `n = 4 * P + 1` and `1 ≤ B, C` with `B * C ∣ P` and `Nat.Coprime (4 * B * C) (B + C)`,
if `n * B + C` has a divisor `q` such that `(4 * B * C) ∣ (q + B + C)`, then `HasPosSol n`. -/
lemma hasPosSol_of_BC_dvd_P_dual {n P B C q : ℕ} (hn_eq : n = 4 * P + 1) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hBC : (B * C) ∣ P) (hcop : Nat.Coprime (4 * B * C) (B + C))
    (hq : q ∣ (n * B + C)) (hmod : (4 * B * C) ∣ (q + B + C)) :
    HasPosSol n := by
  obtain ⟨Q, hQ⟩ := hBC
  obtain ⟨r, hr⟩ := hq
  obtain ⟨w, hw⟩ := hmod
  have hqr : q * (r + 1) = (4 * B * C) * (B * Q + w) := by
    linear_combination -hr + B * hn_eq + 4 * B * hQ + hw
  have hcop_q : Nat.Coprime (4 * B * C) q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd (4 * B * C) q ∣ 4 * B * C := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (4 * B * C) q ∣ q := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (4 * B * C) q ∣ (B + C) := by
      obtain ⟨a, ha⟩ := hd1
      obtain ⟨b, hb⟩ := hd2
      have hle : b ≤ a * w := by nlinarith
      refine ⟨a * w - b, ?_⟩
      have hsub : a * w - b + b = a * w := Nat.sub_add_cancel hle
      nlinarith
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hd1 hd3
  have hr_mod : (4 * B * C) ∣ (r + 1) := by
    apply hcop_q.dvd_of_dvd_mul_left
    exact ⟨B * Q + w, hqr⟩
  have hr_dvd : r ∣ (n * B + C) := ⟨q, by linear_combination hr⟩
  exact hasPosSol_of_BC_dvd_P hn_eq hB hC ⟨Q, hQ⟩ hr_dvd hr_mod

/-- Explicit cubic-Bezout cofactor-dual theorem for any even divisor `2 * B₀ ∣ P`:
For `n = 4 * P + 1` and `1 ≤ B₀` with `(2 * B₀) ∣ P`, if either `n + 2 * B₀` or `(2 * B₀) * n + 1`
has a divisor `q` with `(8 * B₀) ∣ (q + 2 * B₀ + 1)`, then `HasPosSol n`. -/
lemma hasPosSol_of_even_B_dvd_P {n P B₀ q : ℕ} (hn_eq : n = 4 * P + 1) (hB₀ : 1 ≤ B₀)
    (hB : (2 * B₀) ∣ P) (hq : q ∣ (n + 2 * B₀) ∨ q ∣ ((2 * B₀) * n + 1))
    (hmod : (8 * B₀) ∣ (q + 2 * B₀ + 1)) :
    HasPosSol n := by
  have hcop : Nat.Coprime (8 * B₀) (2 * B₀ + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hd1 : Nat.gcd (8 * B₀) (2 * B₀ + 1) ∣ 8 * B₀ := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (8 * B₀) (2 * B₀ + 1) ∣ (2 * B₀ + 1) := Nat.gcd_dvd_right _ _
    obtain ⟨a, ha⟩ := hd1
    obtain ⟨b, hb⟩ := hd2
    have hle : a * B₀ * B₀ ≤ b * (4 * B₀ * B₀ - 2 * B₀ + 1) := by
      have h1 : 2 * B₀ ≤ 4 * B₀ * B₀ := by nlinarith
      have hsub : 4 * B₀ * B₀ - 2 * B₀ + 2 * B₀ = 4 * B₀ * B₀ := Nat.sub_add_cancel h1
      nlinarith
    refine ⟨b * (4 * B₀ * B₀ - 2 * B₀ + 1) - a * B₀ * B₀, ?_⟩
    have h1 : 2 * B₀ ≤ 4 * B₀ * B₀ := by nlinarith
    have hsub1 : 4 * B₀ * B₀ - 2 * B₀ + 2 * B₀ = 4 * B₀ * B₀ := Nat.sub_add_cancel h1
    have hsub2 : b * (4 * B₀ * B₀ - 2 * B₀ + 1) - a * B₀ * B₀ + a * B₀ * B₀ =
        b * (4 * B₀ * B₀ - 2 * B₀ + 1) := Nat.sub_add_cancel hle
    nlinarith
  rcases hq with hq1 | hq2
  · have hBC : (1 * (2 * B₀)) ∣ P := by simpa using hB
    have hcop1 : Nat.Coprime (4 * 1 * (2 * B₀)) (1 + 2 * B₀) := by
      convert hcop using 1 <;> ring
    have hq1' : q ∣ (n * 1 + 2 * B₀) := by simpa using hq1
    have hmod1 : (4 * 1 * (2 * B₀)) ∣ (q + 1 + 2 * B₀) := by
      convert hmod using 1 <;> ring
    exact hasPosSol_of_BC_dvd_P_dual hn_eq le_rfl (by omega) hBC hcop1 hq1' hmod1
  · have hBC : ((2 * B₀) * 1) ∣ P := by simpa using hB
    have hcop2 : Nat.Coprime (4 * (2 * B₀) * 1) (2 * B₀ + 1) := by
      convert hcop using 1; ring
    have hq2' : q ∣ (n * (2 * B₀) + 1) := by
      convert hq2 using 1; ring
    have hmod2 : (4 * (2 * B₀) * 1) ∣ (q + 2 * B₀ + 1) := by
      convert hmod using 1; ring
    exact hasPosSol_of_BC_dvd_P_dual hn_eq (by omega) le_rfl hBC hcop2 hq2' hmod2

/-- The `P = c * d` Factorization Theorem:
For `n = 4 * P + 1`, if `P = c * d`, `c + 1 = v * w`, and `a ∣ d`, `b ∣ d` with `1 ≤ d, a, b, v, w`,
and either `(4 * d - 1) ∣ (a * w + b * v)` or `(4 * d - 1) ∣ v * (a * w + b)`, then `HasPosSol n`. -/
lemma hasPosSol_of_P_cd_fact {n P c d v w a b : ℕ}
    (hn_eq : n = 4 * P + 1) (hd : 1 ≤ d) (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : 1 ≤ v) (hw : 1 ≤ w)
    (hP : P = c * d) (hc1 : c + 1 = v * w) (had : a ∣ d) (hbd : b ∣ d)
    (hmod : (4 * d - 1) ∣ (a * w + b * v) ∨ (4 * d - 1) ∣ (v * (a * w + b))) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have h4d : 4 * d - 1 + 1 = 4 * d := by omega
  have hx : 1 ≤ d * v * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (d * v * w) = n + (4 * d - 1) := by nlinarith
  obtain ⟨a', ha'⟩ := had
  obtain ⟨b', hb'⟩ := hbd
  rcases hmod with h1 | h2
  · exact hasPosSol_of_dvd_nx_add (x := d * v * w) (s := 4 * d - 1)
      (d₁ := a * w) (d₂ := b * v) hn hx
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
      hx_eq
      ⟨n * a' * v, by linear_combination n * v * w * ha'⟩
      ⟨n * b' * w, by linear_combination n * v * w * hb'⟩
      h1
  · obtain ⟨k, hk⟩ := h2
    exact hasPosSol_of_dvd_nx_add (x := d * v * w) (s := 4 * d - 1)
      (d₁ := n * a) (d₂ := b * v) hn hx
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
      (Nat.one_le_iff_ne_zero.mpr (by positivity))
      hx_eq
      ⟨a' * v * w, by linear_combination n * v * w * ha'⟩
      ⟨n * b' * w, by linear_combination n * v * w * hb'⟩
      ⟨a * c + k, by
        calc n * a + b * v
          _ = (4 * d - 1 + 1) * c * a + a + b * v := by rw [hn_eq, hP, h4d]; ring
          _ = (4 * d - 1) * (a * c) + a * (c + 1) + b * v := by ring
          _ = (4 * d - 1) * (a * c) + v * (a * w + b) := by rw [hc1]; ring
          _ = (4 * d - 1) * (a * c + k) := by rw [hk]; ring⟩

/-- Complete QNR divisor criterion at `s = 23`:
For any `n % 24 = 1` with `n % 23 ∉ {1, 2, 12}`, if `q ∣ (n + 23) / 24` is any quadratic non-residue
modulo 23 (`q % 23 ∈ {5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22}`), then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_twenty_three_all {n q : ℕ} (hn : n % 24 = 1)
    (hn23 : n % 23 = 0 ∨ n % 23 = 3 ∨ n % 23 = 4 ∨ n % 23 = 6 ∨ n % 23 = 7 ∨ n % 23 = 8 ∨ n % 23 = 9 ∨
            n % 23 = 10 ∨ n % 23 = 11 ∨ n % 23 = 13 ∨ n % 23 = 15 ∨ n % 23 = 16 ∨ n % 23 = 17 ∨
            n % 23 = 18 ∨ n % 23 = 19 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22)
    (hq : q ∣ (n + 23) / 24)
    (hmod : q % 23 = 5 ∨ q % 23 = 7 ∨ q % 23 = 10 ∨ q % 23 = 11 ∨ q % 23 = 14 ∨
            q % 23 = 15 ∨ q % 23 = 17 ∨ q % 23 = 19 ∨ q % 23 = 20 ∨ q % 23 = 21 ∨ q % 23 = 22) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  by_cases hn_qnr : n % 23 = 7 ∨ n % 23 = 10 ∨ n % 23 = 11 ∨ n % 23 = 15 ∨ n % 23 = 17 ∨
                    n % 23 = 19 ∨ n % 23 = 20 ∨ n % 23 = 21 ∨ n % 23 = 22
  · exact hasPosSol_of_mod_twenty_three hn_pos hn_qnr
  have hY : 24 * ((n + 23) / 24) = n + 23 := by omega
  have ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · omega
    · exact hpos
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr24 : 24 * (q * r) = n + 23 := by linarith
  have hr_dvd : r ∣ (n + 23) / 24 := ⟨q, by rw [hr]; ring⟩
  clear hY hr
  have hx : 1 ≤ 6 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (6 * (q * r)) = n + 23 := by linarith
  have hmul_qr : ((q % 23) * (r % 23)) % 23 = n % 23 := by
    rw [← Nat.mul_mod]
    omega
  have hn23' : n % 23 = 0 ∨ n % 23 = 3 ∨ n % 23 = 4 ∨ n % 23 = 6 ∨ n % 23 = 8 ∨ n % 23 = 9 ∨
               n % 23 = 13 ∨ n % 23 = 16 ∨ n % 23 = 18 := by
    clear hq hr_dvd hqr24 hx_eq hmul_qr hn
    omega
  clear hqr24 hn23 hn_qnr
  rcases hmod with h5 | h7 | h10 | h11 | h14 | h15 | h17 | h19 | h20 | h21 | h22
  · rw [h5] at hmul_qr
    rcases hn23' with h0' | h3' | h4' | h6' | h8' | h9' | h13' | h16' | h18'
    · rw [h0'] at hmul_qr
      have hr0 : r % 23 = 0 := by
        clear hn hq hr_dvd hx_eq
        omega
      clear hn hmul_qr h0'
      exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := r) (d₂ := 2 * r)
        hn_pos hx hr_pos (by omega) hx_eq
        ⟨n * 6 * q, by ring⟩ ⟨n * 3 * q, by ring⟩ ⟨3 * (r / 23), by omega⟩
    all_goals
      have hr_qnr : r % 23 = 7 ∨ r % 23 = 10 ∨ r % 23 = 11 ∨ r % 23 = 15 ∨ r % 23 = 17 ∨
                    r % 23 = 19 ∨ r % 23 = 20 ∨ r % 23 = 21 ∨ r % 23 = 22 := by
        clear hn hq hr_dvd hx_eq
        omega
      exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd hr_qnr
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inl h7)
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inl h10))
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inr (Or.inl h11)))
  · rw [h14] at hmul_qr
    rcases hn23' with h0' | h3' | h4' | h6' | h8' | h9' | h13' | h16' | h18'
    · rw [h0'] at hmul_qr
      have hr0 : r % 23 = 0 := by
        clear hn hq hr_dvd hx_eq
        omega
      clear hn hmul_qr h0'
      exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23) (d₁ := r) (d₂ := 2 * r)
        hn_pos hx hr_pos (by omega) hx_eq
        ⟨n * 6 * q, by ring⟩ ⟨n * 3 * q, by ring⟩ ⟨3 * (r / 23), by omega⟩
    all_goals
      have hr_qnr : r % 23 = 7 ∨ r % 23 = 10 ∨ r % 23 = 11 ∨ r % 23 = 15 ∨ r % 23 = 17 ∨
                    r % 23 = 19 ∨ r % 23 = 20 ∨ r % 23 = 21 ∨ r % 23 = 22 := by
        clear hn hq hr_dvd hx_eq
        omega
      exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd hr_qnr
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inr (Or.inr (Or.inl h15))))
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17)))))
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h19))))))
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h20)))))))
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h21))))))))
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h22))))))))

/-- Complete divisor criterion at `s = 23` when `n % 23 = 5`:
If `n % 24 = 1`, `n % 23 = 5`, and `q ∣ (n + 23) / 24` with `q % 23 ≠ 1` and `q % 23 ≠ 5`,
then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_twenty_three_mod_five {n q : ℕ} (hn : n % 24 = 1) (hn23 : n % 23 = 5)
    (hq : q ∣ (n + 23) / 24) (hq1 : q % 23 ≠ 1) (hq5 : q % 23 ≠ 5) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 24 * ((n + 23) / 24) = n + 23 := by omega
  have ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · omega
    · exact hpos
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr24 : 24 * (q * r) = n + 23 := by linarith
  have hr_dvd : r ∣ (n + 23) / 24 := ⟨q, by rw [hr]; ring⟩
  clear hY hr
  have hx : 1 ≤ 6 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (6 * (q * r)) = n + 23 := by linarith
  have hmul_qr : ((q % 23) * (r % 23)) % 23 = 5 := by
    rw [← Nat.mul_mod]
    omega
  clear hqr24 hn23
  by_cases hq_qnr : q % 23 = 7 ∨ q % 23 = 10 ∨ q % 23 = 11 ∨ q % 23 = 15 ∨ q % 23 = 17 ∨
                    q % 23 = 19 ∨ q % 23 = 20 ∨ q % 23 = 21 ∨ q % 23 = 22
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq hq_qnr
  have hq_cases : q % 23 = 0 ∨ q % 23 = 2 ∨ q % 23 = 3 ∨ q % 23 = 4 ∨ q % 23 = 6 ∨ q % 23 = 8 ∨
      q % 23 = 9 ∨ q % 23 = 12 ∨ q % 23 = 13 ∨ q % 23 = 14 ∨ q % 23 = 16 ∨ q % 23 = 18 := by omega
  clear hq1 hq5 hq_qnr
  rcases hq_cases with h0 | h2 | h3 | h4 | h6 | h8 | h9 | h12 | h13 | h14 | h16 | h18
  · rw [h0] at hmul_qr; omega
  · rw [h2] at hmul_qr
    have hr14 : r % 23 = 14 := by omega
    clear hn hmul_qr
    have h23 : 23 ∣ (2 * q + 3 * r) := ⟨2 * (q / 23) + 3 * (r / 23) + 2, by omega⟩
    exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23)
      (d₁ := 2 * q) (d₂ := 3 * r) hn_pos hx (by omega) (by omega) hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨n * 2 * q, by ring⟩ h23
  · rw [h3] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h4] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h6] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h8] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h9] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h12] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h13] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h14] at hmul_qr
    have hr2 : r % 23 = 2 := by omega
    clear hn hmul_qr
    have h23 : 23 ∣ (3 * q + 2 * r) := ⟨3 * (q / 23) + 2 * (r / 23) + 2, by omega⟩
    exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23)
      (d₁ := 3 * q) (d₂ := 2 * r) hn_pos hx (by omega) (by omega) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 3 * q, by ring⟩ h23
  · rw [h16] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h18] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)

/-- Complete divisor criterion at `s = 23` when `n % 23 = 14`:
If `n % 24 = 1`, `n % 23 = 14`, and `q ∣ (n + 23) / 24` with `q % 23 ≠ 1` and `q % 23 ≠ 14`,
then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_twenty_three_mod_fourteen {n q : ℕ} (hn : n % 24 = 1) (hn23 : n % 23 = 14)
    (hq : q ∣ (n + 23) / 24) (hq1 : q % 23 ≠ 1) (hq14 : q % 23 ≠ 14) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 24 * ((n + 23) / 24) = n + 23 := by omega
  have ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · omega
    · exact hpos
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr24 : 24 * (q * r) = n + 23 := by linarith
  have hr_dvd : r ∣ (n + 23) / 24 := ⟨q, by rw [hr]; ring⟩
  clear hY hr
  have hx : 1 ≤ 6 * (q * r) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hx_eq : 4 * (6 * (q * r)) = n + 23 := by linarith
  have hmul_qr : ((q % 23) * (r % 23)) % 23 = 14 := by
    rw [← Nat.mul_mod]
    omega
  clear hqr24 hn23
  by_cases hq_qnr : q % 23 = 7 ∨ q % 23 = 10 ∨ q % 23 = 11 ∨ q % 23 = 15 ∨ q % 23 = 17 ∨
                    q % 23 = 19 ∨ q % 23 = 20 ∨ q % 23 = 21 ∨ q % 23 = 22
  · exact hasPosSol_of_dvd_add_twenty_three_qnr hn hq hq_qnr
  have hq_cases : q % 23 = 0 ∨ q % 23 = 2 ∨ q % 23 = 3 ∨ q % 23 = 4 ∨ q % 23 = 5 ∨ q % 23 = 6 ∨
      q % 23 = 8 ∨ q % 23 = 9 ∨ q % 23 = 12 ∨ q % 23 = 13 ∨ q % 23 = 16 ∨ q % 23 = 18 := by omega
  clear hq1 hq14 hq_qnr
  rcases hq_cases with h0 | h2 | h3 | h4 | h5 | h6 | h8 | h9 | h12 | h13 | h16 | h18
  · rw [h0] at hmul_qr; omega
  · rw [h2] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h3] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h4] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h5] at hmul_qr
    have hr12 : r % 23 = 12 := by omega
    clear hn hmul_qr
    have h23 : 23 ∣ (2 * q + 3 * r) := ⟨2 * (q / 23) + 3 * (r / 23) + 2, by omega⟩
    exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23)
      (d₁ := 2 * q) (d₂ := 3 * r) hn_pos hx (by omega) (by omega) hx_eq
      ⟨n * 3 * r, by ring⟩ ⟨n * 2 * q, by ring⟩ h23
  · rw [h6] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h8] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h9] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h12] at hmul_qr
    have hr5 : r % 23 = 5 := by omega
    clear hn hmul_qr
    have h23 : 23 ∣ (3 * q + 2 * r) := ⟨3 * (q / 23) + 2 * (r / 23) + 2, by omega⟩
    exact hasPosSol_of_dvd_nx_add (x := 6 * (q * r)) (s := 23)
      (d₁ := 3 * q) (d₂ := 2 * r) hn_pos hx (by omega) (by omega) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 3 * q, by ring⟩ h23
  · rw [h13] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h16] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)
  · rw [h18] at hmul_qr; exact hasPosSol_of_dvd_add_twenty_three_qnr hn hr_dvd (by omega)

/-- Closed-form solutions for `n % 11 ∈ {2, 6}` when `n % 60 = 49`:
Then `15 ∣ (n + 11) / 4`, unlocking `d₁ = x, d₂ = 5` and `d₁ = x, d₂ = 15` at `s = 11`. -/
lemma hasPosSol_of_mod_eleven_of_mod_60 {n : ℕ} (hn : 1 ≤ n) (hn60 : n % 60 = 49)
    (h11 : n % 11 = 2 ∨ n % 11 = 6) :
    HasPosSol n := by
  set x := (n + 11) / 4
  have hx_eq : 4 * x = n + 11 := by omega
  have hx : 1 ≤ x := by omega
  have hx5 : 5 * (x / 5) = x := by omega
  have hx15 : 15 * (x / 15) = x := by omega
  rcases h11 with h2 | h6
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 11) (d₁ := x) (d₂ := 5)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * (x / 5), by nlinarith⟩ ⟨(x + 5) / 11, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 11) (d₁ := x) (d₂ := 15)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * (x / 15), by nlinarith⟩ ⟨(x + 15) / 11, by omega⟩

/-- Closed-form solutions for `n % 23 ∈ {5, 14}` when `n % 72 = 49`:
Then `18 ∣ (n + 23) / 4`, unlocking `d₁ = x / 6, d₂ = 18` and `d₁ = x / 3, d₂ = 18` at `s = 23`. -/
lemma hasPosSol_of_mod_twenty_three_of_mod_72 {n : ℕ} (hn : 1 ≤ n) (hn72 : n % 72 = 49)
    (h23 : n % 23 = 5 ∨ n % 23 = 14) :
    HasPosSol n := by
  set x := (n + 23) / 4
  have hx_eq : 4 * x = n + 23 := by omega
  have hx : 1 ≤ x := by omega
  have hx3 : 3 * (x / 3) = x := by omega
  have hx6 : 6 * (x / 6) = x := by omega
  have hx18 : 18 * (x / 18) = x := by omega
  rcases h23 with h5 | h14
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 23) (d₁ := x / 6) (d₂ := 18)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 6, by nlinarith⟩
      ⟨n * (x / 18), by nlinarith⟩
      ⟨(x / 6 + 18) / 23, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 23) (d₁ := x / 3) (d₂ := 18)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 3, by nlinarith⟩
      ⟨n * (x / 18), by nlinarith⟩
      ⟨(x / 3 + 18) / 23, by omega⟩

/-- Combined congruence reduction for Erdős Problem 242:
To prove `HasStrictSol n` for all `n > 2`, it suffices to prove `HasPosSol p` for primes `p`
with `p % 120 ∈ {1, 49}`, `p % 7 ∈ {1, 2, 4}`, `p % 11 ∈ {1, 2, 3, 4, 5, 6, 9}`,
and `p % 23 ∈ {1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 16, 18}`. -/
theorem hasStrictSol_of_remaining_primes
    (h_rem : ∀ p : ℕ, Nat.Prime p →
      (p % 120 = 1 ∨ p % 120 = 49) →
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
      (p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨
       p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 16 ∨ p % 23 = 18) →
      HasPosSol p) :
    ∀ n : ℕ, 2 < n → HasStrictSol n := by
  apply hasStrictSol_of_primes_mod_24
  intro p hp hp24
  have hp_pos : 1 ≤ p := hp.pos
  have hp4 : p % 4 = 1 := by omega
  have hp8 : p % 8 = 1 := by omega
  have hp_gt : 24 < p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  by_cases h5_2 : p % 5 = 2
  · exact hasPosSol_of_mod_four_eq_one_mod_five_eq_two hp_pos hp4 h5_2
  by_cases h5_3 : p % 5 = 3
  · exact hasPosSol_of_mod_four_eq_one_mod_five_eq_three hp_pos hp4 h5_3
  by_cases h7_3 : p % 7 = 3
  · exact hasPosSol_of_mod_eight_eq_one_mod_seven_eq_three hp_pos hp8 h7_3
  by_cases h7_5 : p % 7 = 5
  · exact hasPosSol_of_mod_eight_eq_one_mod_seven_eq_five hp_pos hp8 h7_5
  by_cases h7_6 : p % 7 = 6
  · exact hasPosSol_of_mod_eight_eq_one_mod_seven_eq_six hp_pos hp8 h7_6
  by_cases h11 : p % 11 = 7 ∨ p % 11 = 8 ∨ p % 11 = 10
  · exact hasPosSol_of_mod_eleven hp_pos h11
  by_cases h23 : p % 23 = 7 ∨ p % 23 = 10 ∨ p % 23 = 11 ∨ p % 23 = 15 ∨ p % 23 = 17 ∨
                 p % 23 = 19 ∨ p % 23 = 20 ∨ p % 23 = 21 ∨ p % 23 = 22
  · exact hasPosSol_of_mod_twenty_three hp_pos h23
  have hp5_ne0 : p % 5 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp7_ne0 : p % 7 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp11_ne0 : p % 11 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp23_ne0 : p % 23 ≠ 0 := by
    intro h0
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hm120 : p % 120 = 1 ∨ p % 120 = 49 := by
    clear h7_3 h7_5 h7_6 h11 h23 hp7_ne0 hp11_ne0 hp23_ne0
    omega
  have hm7 : p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4 := by
    clear hp24 hp4 hp8 h5_2 h5_3 h11 h23 hp5_ne0 hp11_ne0 hp23_ne0 hm120
    omega
  have hm11 : p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9 := by
    clear hp24 hp4 hp8 h5_2 h5_3 h7_3 h7_5 h7_6 h23 hp5_ne0 hp7_ne0 hp23_ne0 hm120 hm7
    omega
  have hm23 : p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨
              p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 16 ∨ p % 23 = 18 := by
    clear hp24 hp4 hp8 h5_2 h5_3 h7_3 h7_5 h7_6 h11 hp5_ne0 hp7_ne0 hp11_ne0 hm120 hm7 hm11
    omega
  exact h_rem p hp hm120 hm7 hm11 hm23

/-- Two-variable fundamental remainder criterion:
For any `1 ≤ n, k, x`, if `n * k < (4 * k - 1) * x` and `((4 * k - 1) * x - n * k) ∣ n * k * x`,
then `HasPosSol n` via denominators `x`, `n * k * x / ((4 * k - 1) * x - n * k)`, and `n * k`. -/
lemma hasPosSol_of_four_k_sub_one_mul_sub {n k x : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hx : 1 ≤ x)
    (hlt : n * k < (4 * k - 1) * x)
    (hdvd : ((4 * k - 1) * x - n * k) ∣ (n * k * x)) :
    HasPosSol n := by
  set u := (4 * k - 1) * x - n * k
  have hu_pos : 1 ≤ u := by omega
  have hu_eq : u + n * k = (4 * k - 1) * x := Nat.sub_add_cancel (le_of_lt hlt)
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  obtain ⟨w, hw⟩ := hdvd
  have hnkx : 1 ≤ n * k * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hw_pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · omega
    · exact hpos
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, w, n * k, hx, hw_pos, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * x * w * (n * k)
      = ((4 * k - 1 + 1) * x) * (n * w) := by rw [h4k]; ring
    _ = ((4 * k - 1) * x + x) * (n * w) := by ring
    _ = (u + n * k + x) * (n * w) := by rw [← hu_eq]
    _ = n * ((u * w) + x * w + w * (n * k)) := by ring
    _ = n * ((n * k * x) + x * w + w * (n * k)) := by rw [← hw]
    _ = n * (x * w + x * (n * k) + w * (n * k)) := by ring

/-- Symmetric Type I `(r, m)` polynomial criterion for `n = 4 * P + 1`:
For any `1 ≤ r, m`, let `u = 4 * r * m - r - m`. If `u ∣ (P + m) * ((4 * r - 1) * P + r)`,
then `HasPosSol n` via denominators `P + m`, `(P + m) * ((4 * r - 1) * P + r) / u`,
and `n * ((4 * r - 1) * P + r)`. -/
lemma hasPosSol_of_Phi_dvd_mul {n P r m u : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hn_eq : n = 4 * P + 1) (hu_eq : 4 * r * m = r + m + u)
    (hdvd : u ∣ ((P + m) * ((4 * r - 1) * P + r))) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  set A := P + m
  set B := (4 * r - 1) * P + r
  have hu_pos : 1 ≤ u := by nlinarith
  have hA_pos : 1 ≤ A := by omega
  have h4r : 4 * r - 1 + 1 = 4 * r := by omega
  have hB_pos : 1 ≤ B := by omega
  have hBu : B + u = (4 * r - 1) * A := by
    dsimp [B, A]
    nlinarith
  have hnB : n * (4 * r - 1) + 1 = 4 * B := by
    dsimp [B]
    nlinarith
  obtain ⟨w, hw⟩ := hdvd
  have hAB_pos : 1 ≤ A * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hw_pos : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · omega
    · exact hpos
  rw [hasPosSol_iff_poly n hn]
  refine ⟨A, w, n * B, hA_pos, hw_pos, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * A * w * (n * B)
      = n * A * (4 * B) * w := by ring
    _ = n * A * (n * (4 * r - 1) + 1) * w := by rw [← hnB]
    _ = n * (n * ((4 * r - 1) * A) + A) * w := by ring
    _ = n * (n * (B + u) + A) * w := by rw [← hBu]
    _ = n * (A * w + n * B * w + n * (u * w)) := by ring
    _ = n * (A * w + n * B * w + n * (A * B)) := by rw [← hw]
    _ = n * (A * w + A * (n * B) + w * (n * B)) := by ring

/-- Corollary of `hasPosSol_of_Phi_dvd_mul`:
For `n = 4 * P + 1` and `1 ≤ r, m`, if `4 * r * m = r + m + u` and `u ∣ (4 * r - 1) * (P + m)^2`,
then `HasPosSol n`. -/
lemma hasPosSol_of_Phi_dvd_add_sq {n P r m u : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hn_eq : n = 4 * P + 1) (hu_eq : 4 * r * m = r + m + u)
    (hdvd : u ∣ ((4 * r - 1) * ((P + m) * (P + m)))) :
    HasPosSol n := by
  apply hasPosSol_of_Phi_dvd_mul hr hm hn_eq hu_eq
  set A := P + m
  set B := (4 * r - 1) * P + r
  have h4r : 4 * r - 1 + 1 = 4 * r := by omega
  have hBu : B + u = (4 * r - 1) * A := by
    dsimp [B, A]
    nlinarith
  have hid : A * B + u * A = (4 * r - 1) * (A * A) := by nlinarith
  obtain ⟨q, hq⟩ := hdvd
  have hle : A ≤ q := by nlinarith
  have hsub : q - A + A = q := Nat.sub_add_cancel hle
  refine ⟨q - A, ?_⟩
  nlinarith

/-- Corollary of `hasPosSol_of_P_km_dvd`:
For `n = 4 * P + 1` and `1 ≤ k, m`, if `4 * k * m = P + k + m + u` and `u ∣ (4 * k - 1) * (P + m)^2`,
then `HasPosSol n`. -/
lemma hasPosSol_of_P_km_dvd_add_sq {n P k m u : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn_eq : n = 4 * P + 1) (hkm : 4 * k * m = P + k + m + u)
    (hdvd : u ∣ ((4 * k - 1) * ((P + m) * (P + m)))) :
    HasPosSol n := by
  apply hasPosSol_of_P_km_dvd hk hm hn_eq hkm
  set A := P + m
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have hAu : n * k + u = (4 * k - 1) * A := by
    dsimp [A]
    nlinarith
  have hid : n * A * k + u * A = (4 * k - 1) * (A * A) := by nlinarith
  obtain ⟨q, hq⟩ := hdvd
  have hA_pos : 1 ≤ A := by dsimp [A]; omega
  have hn_pos : 1 ≤ n := by omega
  have hnAk : 1 ≤ n * A * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · nlinarith
    · exact hpos
  have hle : A ≤ q := by nlinarith
  have hsub : q - A + A = q := Nat.sub_add_cancel hle
  refine ⟨q - A, ?_⟩
  nlinarith

/-- Pure `(k, m)` divisor criterion for `n = 4 * P + 1`:
For any `1 ≤ k, m`, if `4 * k * m = P + k + m + u` and `u ∣ (4 * k - 1) * (4 * m - 1)^2 * k^2`,
then `HasPosSol n`. Notice the dividend depends only on `k` and `m`, not on `P` or `n`. -/
lemma hasPosSol_of_P_km_dvd_W {n P k m u : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn_eq : n = 4 * P + 1) (hkm : 4 * k * m = P + k + m + u)
    (hdvd : u ∣ ((4 * k - 1) * ((4 * m - 1) * (4 * m - 1)) * (k * k))) :
    HasPosSol n := by
  apply hasPosSol_of_P_km_dvd_add_sq hk hm hn_eq hkm
  set A := P + m
  set M := (4 * m - 1) * k
  have hA_pos : 1 ≤ A := by dsimp [A]; omega
  have h4k_pos : 1 ≤ 4 * k - 1 := by omega
  have h4kAA : 1 ≤ (4 * k - 1) * (A * A) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have h4m : 4 * m - 1 + 1 = 4 * m := by omega
  have hMA : A + u = M := by
    dsimp [A, M]
    nlinarith
  have hid : (4 * k - 1) * (A * A) + u * ((4 * k - 1) * (2 * A + u)) =
      (4 * k - 1) * ((4 * m - 1) * (4 * m - 1)) * (k * k) := by
    calc
      (4 * k - 1) * (A * A) + u * ((4 * k - 1) * (2 * A + u))
        = (4 * k - 1) * ((A + u) * (A + u)) := by ring
      _ = (4 * k - 1) * (M * M) := by rw [hMA]
      _ = (4 * k - 1) * ((4 * m - 1) * (4 * m - 1)) * (k * k) := by dsimp [M]; ring
  obtain ⟨q, hq⟩ := hdvd
  have hu_pos : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | hpos
    · nlinarith
    · exact hpos
  have hle : (4 * k - 1) * (2 * A + u) ≤ q := by nlinarith
  have hsub : q - (4 * k - 1) * (2 * A + u) + (4 * k - 1) * (2 * A + u) = q :=
    Nat.sub_add_cancel hle
  refine ⟨q - (4 * k - 1) * (2 * A + u), ?_⟩
  nlinarith

/-- Dual Universal Divisor-Pair Theorem for `4 * N = s * n + 1`:
For any `n, N, s ≥ 1` with `4 * N = s * n + 1`, if `d₁ ∣ N`, `d₂ ∣ N`, and `s ∣ (d₁ + d₂)`
with `1 ≤ d₁, d₂`, then `HasPosSol n` via `w₁ * k`, `w₂ * k`, and `n * N`. -/
lemma hasPosSol_of_dvd_N_add {n N s d₁ d₂ : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hd₁_pos : 1 ≤ d₁) (hd₂_pos : 1 ≤ d₂)
    (hN_eq : 4 * N = s * n + 1) (hd₁ : d₁ ∣ N) (hd₂ : d₂ ∣ N) (hs : s ∣ (d₁ + d₂)) :
    HasPosSol n := by
  obtain ⟨w₁, hw₁⟩ := hd₁
  obtain ⟨w₂, hw₂⟩ := hd₂
  obtain ⟨k, hk⟩ := hs
  have hw₁_pos : 1 ≤ w₁ := by nlinarith
  have hw₂_pos : 1 ≤ w₂ := by nlinarith
  have hk_pos : 1 ≤ k := by nlinarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨w₁ * k, w₂ * k, n * N,
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity),
    Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
  calc
    4 * (w₁ * k) * (w₂ * k) * (n * N)
      = (4 * N) * w₁ * w₂ * k * k * n := by ring
    _ = (s * n + 1) * w₁ * w₂ * k * k * n := by rw [hN_eq]
    _ = n * (w₁ * w₂ * k * k + n * (s * k) * w₁ * w₂ * k) := by ring
    _ = n * (w₁ * w₂ * k * k + n * (d₁ + d₂) * w₁ * w₂ * k) := by rw [← hk]
    _ = n * (w₁ * w₂ * k * k + n * (d₁ * w₁) * w₂ * k + n * (d₂ * w₂) * w₁ * k) := by ring
    _ = n * (w₁ * w₂ * k * k + n * N * w₂ * k + n * N * w₁ * k) := by rw [← hw₁, ← hw₂]
    _ = n * ((w₁ * k) * (w₂ * k) + (w₁ * k) * (n * N) + (w₂ * k) * (n * N)) := by ring

/-- Complete 4-target divisor-and-cofactor theorem for `B * n + C`:
For any `1 ≤ n, B, C` and any factorization `q * r = B * n + C`, if `4 * B * C` divides
any of `q + 1`, `r + 1`, `n + q`, or `n + r`, then `HasPosSol n`. -/
lemma hasPosSol_of_mul_eq_Bn_add_C {n B C q r : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hqr : q * r = B * n + C)
    (hmod : (4 * B * C) ∣ (q + 1) ∨ (4 * B * C) ∣ (r + 1) ∨
            (4 * B * C) ∣ (n + q) ∨ (4 * B * C) ∣ (n + r)) :
    HasPosSol n := by
  have hBnC : 1 ≤ B * n + C := by omega
  have hq_pos : 1 ≤ q := by nlinarith
  have hr_pos : 1 ≤ r := by nlinarith
  rcases hmod with ⟨d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩
  · have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    have hcomm : 4 * C * B * d = 4 * B * C * d := by ring
    have hsub : 4 * C * B * d - 1 = q := by omega
    exact hasPosSol_of_form2_type2 hn hC hB hd_pos hr_pos (by rw [hsub]; linarith)
  · have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    have hcomm : 4 * C * B * d = 4 * B * C * d := by ring
    have hsub : 4 * C * B * d - 1 = r := by omega
    exact hasPosSol_of_form2_type2 hn hC hB hd_pos hq_pos (by rw [hsub]; linarith)
  · have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    exact hasPosSol_of_form2_type1 (s := q) hn hB hC hd_pos hr_pos (by linarith) hqr
  · have hd_pos : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    exact hasPosSol_of_form2_type1 (s := r) hn hB hC hd_pos hq_pos (by linarith) (by linarith)

/-- Closed-form solutions for `n % 19 ∈ {14, 15, 18}` when `n % 20 = 1`:
Then `5 ∣ (n + 19) / 4`, unlocking `s = 19` with `d₁ = x / 5, d₂ = 5`; `d₁ = x, d₂ = 1`; and `d₁ = x, d₂ = 5`. -/
lemma hasPosSol_of_mod_nineteen_of_mod_20 {n : ℕ} (hn : 1 ≤ n) (hn20 : n % 20 = 1)
    (h19 : n % 19 = 14 ∨ n % 19 = 15 ∨ n % 19 = 18) :
    HasPosSol n := by
  set x := (n + 19) / 4
  have hx_eq : 4 * x = n + 19 := by omega
  have hx : 1 ≤ x := by omega
  have hx5 : 5 * (x / 5) = x := by omega
  rcases h19 with h14 | h15 | h18
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x / 5) (d₂ := 5)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 5, by nlinarith⟩ ⟨n * (x / 5), by nlinarith⟩ ⟨(x / 5 + 5) / 19, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x) (d₂ := 1)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * x, by ring⟩ ⟨(x + 1) / 19, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x) (d₂ := 5)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * (x / 5), by nlinarith⟩ ⟨(x + 5) / 19, by omega⟩

/-- Closed-form solutions for `n % 31 ∈ {15, 23, 27, 29, 30}` when `n % 8 = 1`:
Then `2 ∣ (n + 31) / 4`, unlocking 5 QNR classes mod 31 at `s = 31`. -/
lemma hasPosSol_of_mod_thirty_one_of_mod_8 {n : ℕ} (hn : 1 ≤ n) (hn8 : n % 8 = 1)
    (h31 : n % 31 = 15 ∨ n % 31 = 23 ∨ n % 31 = 27 ∨ n % 31 = 29 ∨ n % 31 = 30) :
    HasPosSol n := by
  set x := (n + 31) / 4
  have hx_eq : 4 * x = n + 31 := by omega
  have hx : 1 ≤ x := by omega
  have hx2 : 2 * (x / 2) = x := by omega
  rcases h31 with h15 | h23 | h27 | h29 | h30
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x / 2) (d₂ := 2)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 2, by nlinarith⟩ ⟨n * (x / 2), by nlinarith⟩ ⟨(x / 2 + 2) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x) (d₂ := 2)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * (x / 2), by nlinarith⟩ ⟨(x + 2) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x) (d₂ := 1)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * x, by ring⟩ ⟨(x + 1) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := 2) (d₂ := n)
      hn hx (by decide) hn hx_eq
      ⟨n * (x / 2), by nlinarith⟩ ⟨x, by ring⟩ ⟨(2 + n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := 1) (d₂ := n)
      hn hx (by decide) hn hx_eq
      ⟨n * x, by ring⟩ ⟨x, by ring⟩ ⟨(1 + n) / 31, by omega⟩

/-- Closed-form solutions for all 15 quadratic non-residues mod 31 when `n % 40 = 9`:
Then `10 ∣ (n + 31) / 4`, unlocking all 15 QNRs `n % 31 ∈ {3, 6, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 27, 29, 30}` at `s = 31`. -/
lemma hasPosSol_of_mod_thirty_one_of_mod_40 {n : ℕ} (hn : 1 ≤ n) (hn40 : n % 40 = 9)
    (h31 : n % 31 = 3 ∨ n % 31 = 6 ∨ n % 31 = 11 ∨ n % 31 = 12 ∨ n % 31 = 13 ∨
           n % 31 = 15 ∨ n % 31 = 17 ∨ n % 31 = 21 ∨ n % 31 = 22 ∨ n % 31 = 23 ∨
           n % 31 = 24 ∨ n % 31 = 26 ∨ n % 31 = 27 ∨ n % 31 = 29 ∨ n % 31 = 30) :
    HasPosSol n := by
  set x := (n + 31) / 4
  have hx_eq : 4 * x = n + 31 := by omega
  have hx : 1 ≤ x := by omega
  have hx2 : 2 * (x / 2) = x := by omega
  have hx5 : 5 * (x / 5) = x := by omega
  have hx10 : 10 * (x / 10) = x := by omega
  rcases h31 with h3 | h6 | h11 | h12 | h13 | h15 | h17 | h21 | h22 | h23 | h24 | h26 | h27 | h29 | h30
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x / 10) (d₂ := 10)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 10, by nlinarith⟩ ⟨n * (x / 10), by nlinarith⟩ ⟨(x / 10 + 10) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := 1) (d₂ := 5 * n)
      hn hx (by decide) (by omega) hx_eq
      ⟨n * x, by ring⟩ ⟨x / 5, by nlinarith⟩ ⟨(1 + 5 * n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x) (d₂ := 5)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * (x / 5), by nlinarith⟩ ⟨(x + 5) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := 2) (d₂ := 5 * n)
      hn hx (by decide) (by omega) hx_eq
      ⟨n * (x / 2), by nlinarith⟩ ⟨x / 5, by nlinarith⟩ ⟨(2 + 5 * n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x / 2) (d₂ := 10)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 2, by nlinarith⟩ ⟨n * (x / 10), by nlinarith⟩ ⟨(x / 2 + 10) / 31, by omega⟩
  · exact hasPosSol_of_mod_thirty_one_of_mod_8 hn (by omega) (Or.inl h15)
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x / 5) (d₂ := 10)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 5, by nlinarith⟩ ⟨n * (x / 10), by nlinarith⟩ ⟨(x / 5 + 10) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := 10) (d₂ := n)
      hn hx (by decide) hn hx_eq
      ⟨n * (x / 10), by nlinarith⟩ ⟨x, by ring⟩ ⟨(10 + n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x) (d₂ := 10)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * (x / 10), by nlinarith⟩ ⟨(x + 10) / 31, by omega⟩
  · exact hasPosSol_of_mod_thirty_one_of_mod_8 hn (by omega) (Or.inr (Or.inl h23))
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := x / 5) (d₂ := 5)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 5, by nlinarith⟩ ⟨n * (x / 5), by nlinarith⟩ ⟨(x / 5 + 5) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 31) (d₁ := 5) (d₂ := n)
      hn hx (by decide) hn hx_eq
      ⟨n * (x / 5), by nlinarith⟩ ⟨x, by ring⟩ ⟨(5 + n) / 31, by omega⟩
  · exact hasPosSol_of_mod_thirty_one_of_mod_8 hn (by omega) (Or.inr (Or.inr (Or.inl h27)))
  · exact hasPosSol_of_mod_thirty_one_of_mod_8 hn (by omega) (Or.inr (Or.inr (Or.inr (Or.inl h29))))
  · exact hasPosSol_of_mod_thirty_one_of_mod_8 hn (by omega) (Or.inr (Or.inr (Or.inr (Or.inr h30))))

/-- Complete QNR divisor theorem for `s = 31` when `n % 40 = 9`:
For any `n % 40 = 9` (including all `n % 120 = 49` and `n % 31 = 1`), if `(n + 31) / 40` has a divisor `q`
whose residue `q % 31` is any of the 15 quadratic non-residues mod 31, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_add_thirty_one_qnr_of_mod_40 {n q : ℕ} (hn40 : n % 40 = 9)
    (hq : q ∣ (n + 31) / 40)
    (hmod : q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨
            q % 31 = 15 ∨ q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨
            q % 31 = 24 ∨ q % 31 = 26 ∨ q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hY : 40 * ((n + 31) / 40) = n + 31 := by omega
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr_eq : 40 * (q * r) = n + 31 := by linarith
  have hx : 1 ≤ 10 * (q * r) := by omega
  have hx_eq : 4 * (10 * (q * r)) = n + 31 := by omega
  have hqr_div : q * r = 31 * (q / 31 * r) + (q % 31) * r := by
    have hq_div : q = 31 * (q / 31) + q % 31 := (Nat.div_add_mod q 31).symm
    nlinarith
  rcases hmod with h3 | h6 | h11 | h12 | h13 | h15 | h17 | h21 | h22 | h23 | h24 | h26 | h27 | h29 | h30
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 10 * q) (d₂ := 1)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * r, by ring⟩ ⟨n * 10 * (q * r), by ring⟩ ⟨(10 * q + 1) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 5 * q) (d₂ := 1)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 10 * (q * r), by ring⟩ ⟨(5 * q + 1) / 31, by omega⟩
  · rw [h11] at hqr_div
    exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := r) (d₂ := 5 * n)
      hn hx hr_pos (by omega) hx_eq
      ⟨n * 10 * q, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(r + 5 * n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 5 * q) (d₂ := 2)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 2 * r, by ring⟩ ⟨n * 5 * (q * r), by ring⟩ ⟨(5 * q + 2) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 2 * q) (d₂ := 5)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 5 * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(2 * q + 5) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 2 * q) (d₂ := 1)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 5 * r, by ring⟩ ⟨n * 10 * (q * r), by ring⟩ ⟨(2 * q + 1) / 31, by omega⟩
  · rw [h17] at hqr_div
    exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 2 * r) (d₂ := n)
      hn hx (by omega) hn hx_eq
      ⟨n * 5 * q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(2 * r + n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 10)
      hn hx hq_pos (by decide) hx_eq
      ⟨n * 10 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(q + 10) / 31, by omega⟩
  · rw [h22] at hqr_div
    exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 2 * r) (d₂ := 5 * n)
      hn hx (by omega) (by omega) hx_eq
      ⟨n * 5 * q, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(2 * r + 5 * n) / 31, by omega⟩
  · rw [h23] at hqr_div
    exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 10 * r) (d₂ := n)
      hn hx (by omega) hn hx_eq
      ⟨n * q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(10 * r + n) / 31, by omega⟩
  · rw [h24] at hqr_div
    exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := r) (d₂ := n)
      hn hx hr_pos hn hx_eq
      ⟨n * 10 * q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(r + n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 5)
      hn hx hq_pos (by decide) hx_eq
      ⟨n * 10 * r, by ring⟩ ⟨n * 2 * (q * r), by ring⟩ ⟨(q + 5) / 31, by omega⟩
  · rw [h27] at hqr_div
    exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := 5 * r) (d₂ := n)
      hn hx (by omega) hn hx_eq
      ⟨n * 2 * q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(5 * r + n) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 2)
      hn hx hq_pos (by decide) hx_eq
      ⟨n * 10 * r, by ring⟩ ⟨n * 5 * (q * r), by ring⟩ ⟨(q + 2) / 31, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 1)
      hn hx hq_pos (by decide) hx_eq
      ⟨n * 10 * r, by ring⟩ ⟨n * 10 * (q * r), by ring⟩ ⟨(q + 1) / 31, by omega⟩

/-- Dual complete QNR divisor theorem for `N_31 = (31 * n + 1) / 4` when `n % 40 = 9`:
For any `n % 40 = 9` (including all `n % 120 = 49` and `n % 31 = 1`), if `(31 * n + 1) / 40` has a divisor `q`
whose residue `q % 31` is any of the 15 quadratic non-residues mod 31, then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_thirty_one_mul_add_one_qnr_of_mod_40 {n q : ℕ} (hn40 : n % 40 = 9)
    (hq : q ∣ (31 * n + 1) / 40)
    (hmod : q % 31 = 3 ∨ q % 31 = 6 ∨ q % 31 = 11 ∨ q % 31 = 12 ∨ q % 31 = 13 ∨
            q % 31 = 15 ∨ q % 31 = 17 ∨ q % 31 = 21 ∨ q % 31 = 22 ∨ q % 31 = 23 ∨
            q % 31 = 24 ∨ q % 31 = 26 ∨ q % 31 = 27 ∨ q % 31 = 29 ∨ q % 31 = 30) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hY : 40 * ((31 * n + 1) / 40) = 31 * n + 1 := by omega
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  have hqr_eq : 40 * (q * r) = 31 * n + 1 := by linarith
  have hN : 1 ≤ 10 * (q * r) := by omega
  have hN_eq : 4 * (10 * (q * r)) = 31 * n + 1 := by omega
  have hqr_div : q * r = 31 * (q / 31 * r) + (q % 31) * r := by
    have hq_div : q = 31 * (q / 31) + q % 31 := (Nat.div_add_mod q 31).symm
    nlinarith
  rcases hmod with h3 | h6 | h11 | h12 | h13 | h15 | h17 | h21 | h22 | h23 | h24 | h26 | h27 | h29 | h30
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 10 * q) (d₂ := 1)
      hn hN (by omega) (by decide) hN_eq
      ⟨r, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(10 * q + 1) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 5 * q) (d₂ := 1)
      hn hN (by omega) (by decide) hN_eq
      ⟨2 * r, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(5 * q + 1) / 31, by omega⟩
  · rw [h11] at hqr_div
    exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := r) (d₂ := 5)
      hn hN hr_pos (by decide) hN_eq
      ⟨10 * q, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(r + 5) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 5 * q) (d₂ := 2)
      hn hN (by omega) (by decide) hN_eq
      ⟨2 * r, by ring⟩ ⟨5 * (q * r), by ring⟩ ⟨(5 * q + 2) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 2 * q) (d₂ := 5)
      hn hN (by omega) (by decide) hN_eq
      ⟨5 * r, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(2 * q + 5) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 2 * q) (d₂ := 1)
      hn hN (by omega) (by decide) hN_eq
      ⟨5 * r, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(2 * q + 1) / 31, by omega⟩
  · rw [h17] at hqr_div
    exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 2 * r) (d₂ := 1)
      hn hN (by omega) (by decide) hN_eq
      ⟨5 * q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(2 * r + 1) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 10)
      hn hN hq_pos (by decide) hN_eq
      ⟨10 * r, by ring⟩ ⟨q * r, by ring⟩ ⟨(q + 10) / 31, by omega⟩
  · rw [h22] at hqr_div
    exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 2 * r) (d₂ := 5)
      hn hN (by omega) (by decide) hN_eq
      ⟨5 * q, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(2 * r + 5) / 31, by omega⟩
  · rw [h23] at hqr_div
    exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 10 * r) (d₂ := 1)
      hn hN (by omega) (by decide) hN_eq
      ⟨q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(10 * r + 1) / 31, by omega⟩
  · rw [h24] at hqr_div
    exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := r) (d₂ := 1)
      hn hN hr_pos (by decide) hN_eq
      ⟨10 * q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(r + 1) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 5)
      hn hN hq_pos (by decide) hN_eq
      ⟨10 * r, by ring⟩ ⟨2 * (q * r), by ring⟩ ⟨(q + 5) / 31, by omega⟩
  · rw [h27] at hqr_div
    exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := 5 * r) (d₂ := 1)
      hn hN (by omega) (by decide) hN_eq
      ⟨2 * q, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(5 * r + 1) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 2)
      hn hN hq_pos (by decide) hN_eq
      ⟨10 * r, by ring⟩ ⟨5 * (q * r), by ring⟩ ⟨(q + 2) / 31, by omega⟩
  · exact hasPosSol_of_dvd_N_add (N := 10 * (q * r)) (s := 31) (d₁ := q) (d₂ := 1)
      hn hN hq_pos (by decide) hN_eq
      ⟨10 * r, by ring⟩ ⟨10 * (q * r), by ring⟩ ⟨(q + 1) / 31, by omega⟩

/-- Complete QNR divisor theorem for `s = 11` (both `x_11` and `N_11`) when `n % 60 = 49`:
For any `n % 60 = 49` (even `n % 11 = 1`), if either `(n + 11) / 60` or `(11 * n + 1) / 60`
has a divisor `q` with `q % 11 ∈ {2, 6, 7, 8, 10}` (any QNR mod 11), then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_eleven_qnr_of_mod_60 {n q : ℕ} (hn60 : n % 60 = 49)
    (hq : q ∣ (n + 11) / 60 ∨ q ∣ (11 * n + 1) / 60)
    (hmod : q % 11 = 2 ∨ q % 11 = 6 ∨ q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hq_pos : 1 ≤ q := by omega
  rcases hq with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hY : 60 * ((n + 11) / 60) = n + 11 := by omega
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · omega
      · exact hpos
    have hx : 1 ≤ 15 * (q * r) := by omega
    have hx_eq : 4 * (15 * (q * r)) = n + 11 := by linarith
    rcases hmod with h2 | h6 | h7 | h8 | h10
    · exact hasPosSol_of_dvd_nx_add (x := 15 * (q * r)) (s := 11) (d₁ := 5 * q) (d₂ := 1)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * 3 * r, by ring⟩ ⟨n * 15 * (q * r), by ring⟩ ⟨(5 * q + 1) / 11, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 15 * (q * r)) (s := 11) (d₁ := 5 * q) (d₂ := 3)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * 3 * r, by ring⟩ ⟨n * 5 * (q * r), by ring⟩ ⟨(5 * q + 3) / 11, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 15 * (q * r)) (s := 11) (d₁ := 3 * q) (d₂ := 1)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * 5 * r, by ring⟩ ⟨n * 15 * (q * r), by ring⟩ ⟨(3 * q + 1) / 11, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 15 * (q * r)) (s := 11) (d₁ := q) (d₂ := 3)
        hn hx hq_pos (by decide) hx_eq
        ⟨n * 15 * r, by ring⟩ ⟨n * 5 * (q * r), by ring⟩ ⟨(q + 3) / 11, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 15 * (q * r)) (s := 11) (d₁ := q) (d₂ := 1)
        hn hx hq_pos (by decide) hx_eq
        ⟨n * 15 * r, by ring⟩ ⟨n * 15 * (q * r), by ring⟩ ⟨(q + 1) / 11, by omega⟩
  · have hY : 60 * ((11 * n + 1) / 60) = 11 * n + 1 := by omega
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · omega
      · exact hpos
    have hN : 1 ≤ 15 * (q * r) := by omega
    have hN_eq : 4 * (15 * (q * r)) = 11 * n + 1 := by linarith
    rcases hmod with h2 | h6 | h7 | h8 | h10
    · exact hasPosSol_of_dvd_N_add (N := 15 * (q * r)) (s := 11) (d₁ := 5 * q) (d₂ := 1)
        hn hN (by omega) (by decide) hN_eq
        ⟨3 * r, by ring⟩ ⟨15 * (q * r), by ring⟩ ⟨(5 * q + 1) / 11, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 15 * (q * r)) (s := 11) (d₁ := 5 * q) (d₂ := 3)
        hn hN (by omega) (by decide) hN_eq
        ⟨3 * r, by ring⟩ ⟨5 * (q * r), by ring⟩ ⟨(5 * q + 3) / 11, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 15 * (q * r)) (s := 11) (d₁ := 3 * q) (d₂ := 1)
        hn hN (by omega) (by decide) hN_eq
        ⟨5 * r, by ring⟩ ⟨15 * (q * r), by ring⟩ ⟨(3 * q + 1) / 11, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 15 * (q * r)) (s := 11) (d₁ := q) (d₂ := 3)
        hn hN hq_pos (by decide) hN_eq
        ⟨15 * r, by ring⟩ ⟨5 * (q * r), by ring⟩ ⟨(q + 3) / 11, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 15 * (q * r)) (s := 11) (d₁ := q) (d₂ := 1)
        hn hN hq_pos (by decide) hN_eq
        ⟨15 * r, by ring⟩ ⟨15 * (q * r), by ring⟩ ⟨(q + 1) / 11, by omega⟩

/-- Closed-form solutions for `n % 19 ∈ {15, 18}` for all `n % 4 = 1`:
At `s = 19`, `x = (n + 19) / 4` gives `d₁ = x, d₂ = 1` for `n % 19 = 15` and `d₁ = 1, d₂ = n` for `n % 19 = 18`. -/
lemma hasPosSol_of_mod_nineteen_of_mod_4 {n : ℕ} (hn : 1 ≤ n) (hn4 : n % 4 = 1)
    (h19 : n % 19 = 15 ∨ n % 19 = 18) :
    HasPosSol n := by
  set x := (n + 19) / 4
  have hx_eq : 4 * x = n + 19 := by omega
  have hx : 1 ≤ x := by omega
  rcases h19 with h15 | h18
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x) (d₂ := 1)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * x, by ring⟩ ⟨(x + 1) / 19, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := 1) (d₂ := n)
      hn hx (by decide) hn hx_eq
      ⟨n * x, by ring⟩ ⟨x, by ring⟩ ⟨(1 + n) / 19, by omega⟩

/-- Closed-form solutions for `n % 19 ∈ {8, 10, 12, 13, 15, 18}` when `n % 28 = 9`:
Then `7 ∣ (n + 19) / 4`, unlocking 6 of the 9 QNR classes mod 19 at `s = 19`. -/
lemma hasPosSol_of_mod_nineteen_of_mod_28 {n : ℕ} (hn : 1 ≤ n) (hn28 : n % 28 = 9)
    (h19 : n % 19 = 8 ∨ n % 19 = 10 ∨ n % 19 = 12 ∨ n % 19 = 13 ∨ n % 19 = 15 ∨ n % 19 = 18) :
    HasPosSol n := by
  set x := (n + 19) / 4
  have hx_eq : 4 * x = n + 19 := by omega
  have hx : 1 ≤ x := by omega
  have hx7 : 7 * (x / 7) = x := by omega
  rcases h19 with h8 | h10 | h12 | h13 | h15 | h18
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := 1) (d₂ := 7 * n)
      hn hx (by decide) (by omega) hx_eq
      ⟨n * x, by ring⟩ ⟨x / 7, by nlinarith⟩ ⟨(1 + 7 * n) / 19, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x) (d₂ := 7)
      hn hx hx (by decide) hx_eq
      ⟨n, by ring⟩ ⟨n * (x / 7), by nlinarith⟩ ⟨(x + 7) / 19, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := 7) (d₂ := n)
      hn hx (by decide) hn hx_eq
      ⟨n * (x / 7), by nlinarith⟩ ⟨x, by ring⟩ ⟨(7 + n) / 19, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x / 7) (d₂ := 7)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 7, by nlinarith⟩ ⟨n * (x / 7), by nlinarith⟩ ⟨(x / 7 + 7) / 19, by omega⟩
  · exact hasPosSol_of_mod_nineteen_of_mod_4 hn (by omega) (Or.inl h15)
  · exact hasPosSol_of_mod_nineteen_of_mod_4 hn (by omega) (Or.inr h18)

/-- Closed-form solutions for all 9 quadratic non-residues mod 19 when `n % 140 = 121`:
Then `35 ∣ (n + 19) / 4`, unlocking all 9 QNRs `n % 19 ∈ {2, 3, 8, 10, 12, 13, 14, 15, 18}` at `s = 19`. -/
lemma hasPosSol_of_mod_nineteen_of_mod_140 {n : ℕ} (hn : 1 ≤ n) (hn140 : n % 140 = 121)
    (h19 : n % 19 = 2 ∨ n % 19 = 3 ∨ n % 19 = 8 ∨ n % 19 = 10 ∨ n % 19 = 12 ∨
           n % 19 = 13 ∨ n % 19 = 14 ∨ n % 19 = 15 ∨ n % 19 = 18) :
    HasPosSol n := by
  set x := (n + 19) / 4
  have hx_eq : 4 * x = n + 19 := by omega
  have hx : 1 ≤ x := by omega
  have hx5 : 5 * (x / 5) = x := by omega
  have hx35 : 35 * (x / 35) = x := by omega
  rcases h19 with h2 | h3 | h8 | h10 | h12 | h13 | h14 | h15 | h18
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x / 35) (d₂ := 35)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 35, by nlinarith⟩ ⟨n * (x / 35), by nlinarith⟩ ⟨(x / 35 + 35) / 19, by omega⟩
  · exact hasPosSol_of_dvd_nx_add (x := x) (s := 19) (d₁ := x / 5) (d₂ := 35)
      hn hx (by omega) (by decide) hx_eq
      ⟨n * 5, by nlinarith⟩ ⟨n * (x / 35), by nlinarith⟩ ⟨(x / 5 + 35) / 19, by omega⟩
  · exact hasPosSol_of_mod_nineteen_of_mod_28 hn (by omega) (Or.inl h8)
  · exact hasPosSol_of_mod_nineteen_of_mod_28 hn (by omega) (Or.inr (Or.inl h10))
  · exact hasPosSol_of_mod_nineteen_of_mod_28 hn (by omega) (Or.inr (Or.inr (Or.inl h12)))
  · exact hasPosSol_of_mod_nineteen_of_mod_28 hn (by omega) (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  · exact hasPosSol_of_mod_nineteen_of_mod_20 hn (by omega) (Or.inl h14)
  · exact hasPosSol_of_mod_nineteen_of_mod_20 hn (by omega) (Or.inr (Or.inl h15))
  · exact hasPosSol_of_mod_nineteen_of_mod_20 hn (by omega) (Or.inr (Or.inr h18))

/-- Complete QNR divisor theorem for `s = 19` (`x_19` when `n % 140 = 121`, and `N_19` when `n % 140 = 81`):
If `(n % 140 = 121 ∧ q ∣ (n + 19) / 140)` or `(n % 140 = 81 ∧ q ∣ (19 * n + 1) / 140)`
with `q % 19 ∈ {2, 3, 8, 10, 12, 13, 14, 15, 18}` (any QNR mod 19), then `HasPosSol n`. -/
lemma hasPosSol_of_dvd_nineteen_qnr_of_mod_140 {n q : ℕ}
    (hq : (n % 140 = 121 ∧ q ∣ (n + 19) / 140) ∨ (n % 140 = 81 ∧ q ∣ (19 * n + 1) / 140))
    (hmod : q % 19 = 2 ∨ q % 19 = 3 ∨ q % 19 = 8 ∨ q % 19 = 10 ∨ q % 19 = 12 ∨
            q % 19 = 13 ∨ q % 19 = 14 ∨ q % 19 = 15 ∨ q % 19 = 18) :
    HasPosSol n := by
  have hq_pos : 1 ≤ q := by omega
  rcases hq with ⟨hn140, r, hr⟩ | ⟨hn140, r, hr⟩
  · have hn : 1 ≤ n := by omega
    have hY : 140 * ((n + 19) / 140) = n + 19 := by omega
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · omega
      · exact hpos
    have hx : 1 ≤ 35 * (q * r) := by omega
    have hx_eq : 4 * (35 * (q * r)) = n + 19 := by linarith
    rcases hmod with h2 | h3 | h8 | h10 | h12 | h13 | h14 | h15 | h18
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := 7 * q) (d₂ := 5)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * 5 * r, by ring⟩ ⟨n * 7 * (q * r), by ring⟩ ⟨(7 * q + 5) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 35)
        hn hx hq_pos (by decide) hx_eq
        ⟨n * 35 * r, by ring⟩ ⟨n * (q * r), by ring⟩ ⟨(q + 35) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := 7 * q) (d₂ := 1)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * 5 * r, by ring⟩ ⟨n * 35 * (q * r), by ring⟩ ⟨(7 * q + 1) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := 5 * q) (d₂ := 7)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * 7 * r, by ring⟩ ⟨n * 5 * (q * r), by ring⟩ ⟨(5 * q + 7) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 7)
        hn hx hq_pos (by decide) hx_eq
        ⟨n * 35 * r, by ring⟩ ⟨n * 5 * (q * r), by ring⟩ ⟨(q + 7) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := 35 * q) (d₂ := 1)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * r, by ring⟩ ⟨n * 35 * (q * r), by ring⟩ ⟨(35 * q + 1) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 5)
        hn hx hq_pos (by decide) hx_eq
        ⟨n * 35 * r, by ring⟩ ⟨n * 7 * (q * r), by ring⟩ ⟨(q + 5) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := 5 * q) (d₂ := 1)
        hn hx (by omega) (by decide) hx_eq
        ⟨n * 7 * r, by ring⟩ ⟨n * 35 * (q * r), by ring⟩ ⟨(5 * q + 1) / 19, by omega⟩
    · exact hasPosSol_of_dvd_nx_add (x := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 1)
        hn hx hq_pos (by decide) hx_eq
        ⟨n * 35 * r, by ring⟩ ⟨n * 35 * (q * r), by ring⟩ ⟨(q + 1) / 19, by omega⟩
  · have hn : 1 ≤ n := by omega
    have hY : 140 * ((19 * n + 1) / 140) = 19 * n + 1 := by omega
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · omega
      · exact hpos
    have hN : 1 ≤ 35 * (q * r) := by omega
    have hN_eq : 4 * (35 * (q * r)) = 19 * n + 1 := by linarith
    rcases hmod with h2 | h3 | h8 | h10 | h12 | h13 | h14 | h15 | h18
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := 7 * q) (d₂ := 5)
        hn hN (by omega) (by decide) hN_eq
        ⟨5 * r, by ring⟩ ⟨7 * (q * r), by ring⟩ ⟨(7 * q + 5) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 35)
        hn hN hq_pos (by decide) hN_eq
        ⟨35 * r, by ring⟩ ⟨q * r, by ring⟩ ⟨(q + 35) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := 7 * q) (d₂ := 1)
        hn hN (by omega) (by decide) hN_eq
        ⟨5 * r, by ring⟩ ⟨35 * (q * r), by ring⟩ ⟨(7 * q + 1) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := 5 * q) (d₂ := 7)
        hn hN (by omega) (by decide) hN_eq
        ⟨7 * r, by ring⟩ ⟨5 * (q * r), by ring⟩ ⟨(5 * q + 7) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 7)
        hn hN hq_pos (by decide) hN_eq
        ⟨35 * r, by ring⟩ ⟨5 * (q * r), by ring⟩ ⟨(q + 7) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := 35 * q) (d₂ := 1)
        hn hN (by omega) (by decide) hN_eq
        ⟨r, by ring⟩ ⟨35 * (q * r), by ring⟩ ⟨(35 * q + 1) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 5)
        hn hN hq_pos (by decide) hN_eq
        ⟨35 * r, by ring⟩ ⟨7 * (q * r), by ring⟩ ⟨(q + 5) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := 5 * q) (d₂ := 1)
        hn hN (by omega) (by decide) hN_eq
        ⟨7 * r, by ring⟩ ⟨35 * (q * r), by ring⟩ ⟨(5 * q + 1) / 19, by omega⟩
    · exact hasPosSol_of_dvd_N_add (N := 35 * (q * r)) (s := 19) (d₁ := q) (d₂ := 1)
        hn hN hq_pos (by decide) hN_eq
        ⟨35 * r, by ring⟩ ⟨35 * (q * r), by ring⟩ ⟨(q + 1) / 19, by omega⟩

/-- Pure `(k, x)` divisor criterion for Erdős Problem 242:
For any `1 ≤ n, k, x` with `n * k < (4 * k - 1) * x`, if `(4 * k - 1) * x - n * k` divides
`(4 * k - 1) * (x * x)`, then `HasPosSol n`. Notice that the dividend `(4 * k - 1) * (x * x)`
depends only on `k` and `x`, not on `n`. -/
theorem hasPosSol_of_four_k_sub_one_mul_sub_dvd_sq {n k x : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hx : 1 ≤ x)
    (hlt : n * k < (4 * k - 1) * x) (hdvd : (4 * k - 1) * x - n * k ∣ (4 * k - 1) * (x * x)) :
    HasPosSol n := by
  obtain ⟨q, hq⟩ := hdvd
  obtain ⟨r, hr_eq⟩ : ∃ r, (4 * k - 1) * x = n * k + r := ⟨(4 * k - 1) * x - n * k, by omega⟩
  have hr_sub : (4 * k - 1) * x - n * k = r := by omega
  rw [hr_sub] at hq
  have hr_pos : 1 ≤ r := by omega
  have hlin : r * q = n * k * x + r * x := by
    calc r * q = (4 * k - 1) * x * x := by linarith
      _ = (n * k + r) * x := by rw [hr_eq]
      _ = n * k * x + r * x := by ring
  have hnk : 1 ≤ n * k := by nlinarith
  have hqx : x ≤ q := by nlinarith
  have hsub : r * (q - x) + r * x = r * q := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hqx]
  have hdvd' : (4 * k - 1) * x - n * k ∣ n * k * x := by
    rw [hr_sub]
    exact ⟨q - x, by linarith⟩
  exact hasPosSol_of_four_k_sub_one_mul_sub hn hk hx hlt hdvd'

/-- Universal Type II direct divisor lemma:
For `4 * D * (q * r) = n + s`, if `D = a * a' = b * b'` and `s ∣ a * q + b`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_X_direct {n s D q r a a' b b' : ℕ} (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b)
    (hDa : D = a * a') (hDb : D = b * b')
    (hX : 4 * (D * (q * r)) = n + s) (hdvd : s ∣ a * q + b) :
    HasPosSol n := by
  have hD : 1 ≤ D := by rw [hDa]; nlinarith
  have hqr : 1 ≤ q * r := by nlinarith
  have hx : 1 ≤ D * (q * r) := by nlinarith
  exact hasPosSol_of_dvd_nx_add (x := D * (q * r)) (s := s) (d₁ := a * q) (d₂ := b)
    hn hx (by nlinarith) hb hX
    ⟨n * a' * r, by rw [hDa]; ring⟩
    ⟨n * b' * (q * r), by rw [hDb]; ring⟩
    hdvd

/-- Universal Type II cofactor Bezout lemma:
For `4 * D * (q * r) = n + s`, if `D = a * a' = b * b'` and `s ∣ 4 * a * b * q + 1`,
then `HasPosSol n` (with zero coprimality hypotheses, via `a' * r + b * n = s * (k * a' * r - b)`). -/
theorem hasPosSol_of_dvd_X_cofactor {n s D q r a a' b b' : ℕ} (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b)
    (hDa : D = a * a') (hDb : D = b * b')
    (hX : 4 * (D * (q * r)) = n + s) (hdvd : s ∣ 4 * a * b * q + 1) :
    HasPosSol n := by
  obtain ⟨k, hk⟩ := hdvd
  have hD : 1 ≤ D := by rw [hDa]; nlinarith
  have hqr : 1 ≤ q * r := by nlinarith
  have hx : 1 ≤ D * (q * r) := by nlinarith
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · omega
    · exact hpos
  have hXa : 4 * (a * a' * (q * r)) = n + s := by rwa [← hDa]
  have hbez : a' * r + b * n + s * b = s * (k * a' * r) := by
    calc a' * r + b * n + s * b
        = a' * r + b * (n + s) := by ring
      _ = a' * r + b * (4 * (a * a' * (q * r))) := by rw [← hXa]
      _ = (4 * a * b * q + 1) * (a' * r) := by ring
      _ = (s * k) * (a' * r) := by rw [hk]
      _ = s * (k * a' * r) := by ring
  have hle : b ≤ k * a' * r := by nlinarith
  have hsub : s * (k * a' * r - b) + s * b = s * (k * a' * r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  exact hasPosSol_of_dvd_nx_add (x := D * (q * r)) (s := s) (d₁ := a' * r) (d₂ := b * n)
    hn hx (by nlinarith) (by nlinarith) hX
    ⟨n * a * q, by rw [hDa]; ring⟩
    ⟨b' * (q * r), by rw [hDb]; ring⟩
    ⟨k * a' * r - b, by linarith⟩

/-- Universal Type I direct divisor lemma:
For `4 * D * (q * r) = s * n + 1`, if `D = a * a' = b * b'` and `s ∣ a * q + b`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_Y_direct {n s D q r a a' b b' : ℕ} (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b)
    (hDa : D = a * a') (hDb : D = b * b')
    (hY : 4 * (D * (q * r)) = s * n + 1) (hdvd : s ∣ a * q + b) :
    HasPosSol n := by
  have hD : 1 ≤ D := by rw [hDa]; nlinarith
  have hqr : 1 ≤ q * r := by nlinarith
  have hN : 1 ≤ D * (q * r) := by nlinarith
  exact hasPosSol_of_dvd_N_add (N := D * (q * r)) (s := s) (d₁ := a * q) (d₂ := b)
    hn hN (by nlinarith) hb hY
    ⟨a' * r, by rw [hDa]; ring⟩
    ⟨b' * (q * r), by rw [hDb]; ring⟩
    hdvd

/-- Universal Type I cofactor Bezout lemma:
For `4 * D * (q * r) = s * n + 1`, if `D = a * a' = b * b'` and `s ∣ 4 * a * b * q + 1`,
then `HasPosSol n` (with zero coprimality hypotheses, via `a' * r + b = s * (k * a' * r - b * n)`). -/
theorem hasPosSol_of_dvd_Y_cofactor {n s D q r a a' b b' : ℕ} (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b)
    (hDa : D = a * a') (hDb : D = b * b')
    (hY : 4 * (D * (q * r)) = s * n + 1) (hdvd : s ∣ 4 * a * b * q + 1) :
    HasPosSol n := by
  obtain ⟨k, hk⟩ := hdvd
  have hD : 1 ≤ D := by rw [hDa]; nlinarith
  have hqr : 1 ≤ q * r := by nlinarith
  have hN : 1 ≤ D * (q * r) := by nlinarith
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · omega
    · exact hpos
  have hYa : 4 * (a * a' * (q * r)) = s * n + 1 := by rwa [← hDa]
  have hbez : a' * r + b + s * (b * n) = s * (k * a' * r) := by
    calc a' * r + b + s * (b * n)
        = a' * r + b * (s * n + 1) := by ring
      _ = a' * r + b * (4 * (a * a' * (q * r))) := by rw [← hYa]
      _ = (4 * a * b * q + 1) * (a' * r) := by ring
      _ = (s * k) * (a' * r) := by rw [hk]
      _ = s * (k * a' * r) := by ring
  have hle : b * n ≤ k * a' * r := by nlinarith
  have hsub : s * (k * a' * r - b * n) + s * (b * n) = s * (k * a' * r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  exact hasPosSol_of_dvd_N_add (N := D * (q * r)) (s := s) (d₁ := a' * r) (d₂ := b)
    hn hN (by nlinarith) hb hY
    ⟨a * q, by rw [hDa]; ring⟩
    ⟨b' * (q * r), by rw [hDb]; ring⟩
    ⟨k * a' * r - b * n, by linarith⟩

/-- Closed-form solutions for `n % 13 ∈ {5, 6, 8, 11}` when `n % 3 = 1`
(via `k = 10, 4 * k - 1 = 39 = 3 * 13` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_thirteen_of_mod_3 {n : ℕ} (hn : 1 ≤ n) (hn3 : n % 3 = 1)
    (h13 : n % 13 = 5 ∨ n % 13 = 6 ∨ n % 13 = 8 ∨ n % 13 = 11) :
    HasPosSol n := by
  rcases h13 with h5 | h6 | h8 | h11
  · refine hasPosSol_of_form8_dvd hn (k := 10) (u := 2) (v := 50) (by decide) (by ring) ?_
    exact ⟨(n + 8) / 39, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 10) (u := 5) (v := 20) (by decide) (by ring) ?_
    exact ⟨(n + 20) / 39, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 10) (u := 50) (v := 2) (by decide) (by ring) ?_
    exact ⟨(n + 200) / 39, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 10) (u := 20) (v := 5) (by decide) (by ring) ?_
    exact ⟨(n + 80) / 39, by omega⟩

/-- Closed-form solutions for `n % 19 ∈ {14, 15, 18}` for all `1 ≤ n`
(via `k = 5, 4 * k - 1 = 19` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_nineteen_general {n : ℕ} (hn : 1 ≤ n)
    (h19 : n % 19 = 14 ∨ n % 19 = 15 ∨ n % 19 = 18) :
    HasPosSol n := by
  rcases h19 with h14 | h15 | h18
  · refine hasPosSol_of_form8_dvd hn (k := 5) (u := 25) (v := 1) (by decide) (by ring) ?_
    exact ⟨(n + 100) / 19, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 5) (u := 1) (v := 25) (by decide) (by ring) ?_
    exact ⟨(n + 4) / 19, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 5) (u := 5) (v := 5) (by decide) (by ring) ?_
    exact ⟨(n + 20) / 19, by omega⟩

/-- Closed-form solutions for `n % 19 ∈ {8, 12}` when `n % 5 = 1`
(via `k = 24, 4 * k - 1 = 95 = 5 * 19` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_nineteen_of_mod_5_eq_1 {n : ℕ} (hn : 1 ≤ n) (hn5 : n % 5 = 1)
    (h19 : n % 19 = 8 ∨ n % 19 = 12) :
    HasPosSol n := by
  rcases h19 with h8 | h12
  · refine hasPosSol_of_form8_dvd hn (k := 24) (u := 36) (v := 16) (by decide) (by ring) ?_
    exact ⟨(n + 144) / 95, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 24) (u := 16) (v := 36) (by decide) (by ring) ?_
    exact ⟨(n + 64) / 95, by omega⟩

/-- Closed-form solutions for `n % 19 ∈ {2, 3, 10, 13}` when `n % 5 = 4`
(via `k = 24, 4 * k - 1 = 95 = 5 * 19` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_nineteen_of_mod_5_eq_4 {n : ℕ} (hn : 1 ≤ n) (hn5 : n % 5 = 4)
    (h19 : n % 19 = 2 ∨ n % 19 = 3 ∨ n % 19 = 10 ∨ n % 19 = 13) :
    HasPosSol n := by
  rcases h19 with h2 | h3 | h10 | h13
  · refine hasPosSol_of_form8_dvd hn (k := 24) (u := 9) (v := 64) (by decide) (by ring) ?_
    exact ⟨(n + 36) / 95, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 24) (u := 4) (v := 144) (by decide) (by ring) ?_
    exact ⟨(n + 16) / 95, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 24) (u := 64) (v := 9) (by decide) (by ring) ?_
    exact ⟨(n + 256) / 95, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 24) (u := 144) (v := 4) (by decide) (by ring) ?_
    exact ⟨(n + 576) / 95, by omega⟩

/-- Sharpened Mordell-class congruence reduction for Erdős Problem 242:
Incorporates `s = 3, 7, 11, 19, 23, 31, 39, 95` closed-form reductions, reducing `HasStrictSol n` for all `n > 2`
to primes `p` in the 6 Mordell classes `p % 840 ∈ {1, 121, 169, 289, 361, 529}` satisfying:
- `p % 11 ∈ {1, 2, 3, 4, 5, 6, 9}`, and if `p % 120 = 49` then `p % 11 ∈ {1, 3, 4, 5, 9}` (QR mod 11);
- `p % 13 ∉ {5, 6, 8, 11}`;
- `p % 19 ∉ {14, 15, 18}`, if `p % 120 = 1` then `p % 19 ∉ {8, 12, 14, 15, 18}`,
  if `p % 120 = 49` then `p % 19 ∉ {2, 3, 10, 13, 14, 15, 18}`,
  if `p % 28 = 9` then `p % 19 ∉ {8, 10, 12, 13, 14, 15, 18}`,
  and if `p % 140 = 121` then `p % 19 ∈ {1, 4, 5, 6, 7, 9, 11, 16, 17}` (QR mod 19);
- `p % 23 ∈ {1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 16, 18}`;
- `p % 31 ∉ {15, 23, 27, 29, 30}`, and if `p % 120 = 49` then `p % 31` is a quadratic residue mod 31. -/
theorem hasStrictSol_of_mordell_primes
    (h_mord : ∀ p : ℕ, Nat.Prime p →
      (p % 120 = 1 ∨ p % 120 = 49) →
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
      (p % 120 = 49 → ¬(p % 11 = 2 ∨ p % 11 = 6)) →
      ¬(p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 8 ∨ p % 13 = 11) →
      ¬(p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18) →
      (p % 120 = 1 → ¬(p % 19 = 8 ∨ p % 19 = 12)) →
      (p % 120 = 49 → ¬(p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 10 ∨ p % 19 = 13)) →
      (p % 28 = 9 → ¬(p % 19 = 8 ∨ p % 19 = 10 ∨ p % 19 = 12 ∨ p % 19 = 13)) →
      (p % 140 = 121 → ¬(p % 19 = 2 ∨ p % 19 = 3)) →
      (p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨
       p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 16 ∨ p % 23 = 18) →
      ¬(p % 31 = 15 ∨ p % 31 = 23 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30) →
      (p % 120 = 49 → ¬(p % 31 = 3 ∨ p % 31 = 6 ∨ p % 31 = 11 ∨ p % 31 = 12 ∨ p % 31 = 13 ∨
                        p % 31 = 15 ∨ p % 31 = 17 ∨ p % 31 = 21 ∨ p % 31 = 22 ∨ p % 31 = 23 ∨
                        p % 31 = 24 ∨ p % 31 = 26 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30)) →
      HasPosSol p) :
    ∀ n : ℕ, 2 < n → HasStrictSol n := by
  apply hasStrictSol_of_remaining_primes
  intro p hp hm120 hm7 hm11 hm23
  have hp_pos : 1 ≤ p := hp.pos
  have hp3 : p % 3 = 1 := by
    clear h_mord hm7 hm11 hm23
    omega
  have hp8 : p % 8 = 1 := by
    clear h_mord hm7 hm11 hm23
    omega
  by_cases h11_49 : p % 120 = 49 ∧ (p % 11 = 2 ∨ p % 11 = 6)
  · have hp60 : p % 60 = 49 := by
      have h49 := h11_49.1
      clear h_mord hm120 hm7 hm11 hm23 h11_49
      omega
    exact hasPosSol_of_mod_eleven_of_mod_60 hp_pos hp60 h11_49.2
  by_cases h13 : p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 8 ∨ p % 13 = 11
  · exact hasPosSol_of_mod_thirteen_of_mod_3 hp_pos hp3 h13
  by_cases h19_gen : p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18
  · exact hasPosSol_of_mod_nineteen_general hp_pos h19_gen
  by_cases h19_1 : p % 120 = 1 ∧ (p % 19 = 8 ∨ p % 19 = 12)
  · have hp5 : p % 5 = 1 := by
      have h1 := h19_1.1
      clear h_mord hm120 hm7 hm11 hm23 h11_49 h13 h19_gen h19_1
      omega
    exact hasPosSol_of_mod_nineteen_of_mod_5_eq_1 hp_pos hp5 h19_1.2
  by_cases h19_49 : p % 120 = 49 ∧ (p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 10 ∨ p % 19 = 13)
  · have hp5 : p % 5 = 4 := by
      have h49 := h19_49.1
      clear h_mord hm120 hm7 hm11 hm23 h11_49 h13 h19_gen h19_1 h19_49
      omega
    exact hasPosSol_of_mod_nineteen_of_mod_5_eq_4 hp_pos hp5 h19_49.2
  by_cases h19_28 : p % 28 = 9 ∧ (p % 19 = 8 ∨ p % 19 = 10 ∨ p % 19 = 12 ∨ p % 19 = 13)
  · rcases h19_28 with ⟨hp28, h8 | h10 | h12 | h13⟩
    · exact hasPosSol_of_mod_nineteen_of_mod_28 hp_pos hp28 (Or.inl h8)
    · exact hasPosSol_of_mod_nineteen_of_mod_28 hp_pos hp28 (Or.inr (Or.inl h10))
    · exact hasPosSol_of_mod_nineteen_of_mod_28 hp_pos hp28 (Or.inr (Or.inr (Or.inl h12)))
    · exact hasPosSol_of_mod_nineteen_of_mod_28 hp_pos hp28 (Or.inr (Or.inr (Or.inr (Or.inl h13))))
  by_cases h19_140 : p % 140 = 121 ∧ (p % 19 = 2 ∨ p % 19 = 3)
  · rcases h19_140 with ⟨hp140, h2 | h3⟩
    · exact hasPosSol_of_mod_nineteen_of_mod_140 hp_pos hp140 (Or.inl h2)
    · exact hasPosSol_of_mod_nineteen_of_mod_140 hp_pos hp140 (Or.inr (Or.inl h3))
  by_cases h31_8 : p % 31 = 15 ∨ p % 31 = 23 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30
  · exact hasPosSol_of_mod_thirty_one_of_mod_8 hp_pos hp8 h31_8
  by_cases h31_40 : p % 120 = 49 ∧
      (p % 31 = 3 ∨ p % 31 = 6 ∨ p % 31 = 11 ∨ p % 31 = 12 ∨ p % 31 = 13 ∨
       p % 31 = 15 ∨ p % 31 = 17 ∨ p % 31 = 21 ∨ p % 31 = 22 ∨ p % 31 = 23 ∨
       p % 31 = 24 ∨ p % 31 = 26 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30)
  · have hp40 : p % 40 = 9 := by
      have h49 := h31_40.1
      clear h_mord hm120 hm7 hm11 hm23 h11_49 h13 h19_gen h19_1 h19_49 h19_28 h19_140 h31_8 h31_40
      omega
    exact hasPosSol_of_mod_thirty_one_of_mod_40 hp_pos hp40 h31_40.2
  exact h_mord p hp hm120 hm7 hm11
    (fun h1 h2 => h11_49 ⟨h1, h2⟩)
    h13
    h19_gen
    (fun h1 h2 => h19_1 ⟨h1, h2⟩)
    (fun h1 h2 => h19_49 ⟨h1, h2⟩)
    (fun h1 h2 => h19_28 ⟨h1, h2⟩)
    (fun h1 h2 => h19_140 ⟨h1, h2⟩)
    hm23
    h31_8
    (fun h1 h2 => h31_40 ⟨h1, h2⟩)

/-- Square-root-core divisor criterion for `n + 4 * u`:
For any `1 ≤ n` and `u * v = c * c`, if `n + 4 * u` has a divisor `d`
such that `4 * c ∣ d + 1`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_four_u {n c u v d : ℕ} (hn : 1 ≤ n)
    (huv : u * v = c * c) (hd_dvd : d ∣ n + 4 * u) (hd_mod : 4 * c ∣ d + 1) :
    HasPosSol n := by
  obtain ⟨k₀, hk₀⟩ := hd_mod
  have hk_pos : 1 ≤ c * k₀ := by
    rcases Nat.eq_zero_or_pos (c * k₀) with h0 | hpos
    · have : 4 * (c * k₀) = 0 := by rw [h0]
      have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
      omega
    · exact hpos
  have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
  have hd_eq : 4 * (c * k₀) - 1 = d := by omega
  have huv' : u * (v * (k₀ * k₀)) = (c * k₀) * (c * k₀) := by
    calc u * (v * (k₀ * k₀))
        = (u * v) * (k₀ * k₀) := by ring
      _ = (c * c) * (k₀ * k₀) := by rw [huv]
      _ = (c * k₀) * (c * k₀) := by ring
  rw [← hd_eq] at hd_dvd
  exact hasPosSol_of_form8_dvd hn hk_pos huv' hd_dvd

/-- Symmetric factorization criterion for `n + 4 * u`:
For any `1 ≤ n`, `u * v = c * c`, and `d * r = n + 4 * u`, if `4 * c ∣ d + 1` or `4 * c ∣ r + 1`,
then `HasPosSol n`. -/
theorem hasPosSol_of_mul_eq_add_four_u {n c u v d r : ℕ} (hn : 1 ≤ n)
    (huv : u * v = c * c) (hdr : d * r = n + 4 * u)
    (hmod : 4 * c ∣ d + 1 ∨ 4 * c ∣ r + 1) :
    HasPosSol n := by
  rcases hmod with hd | hr
  · exact hasPosSol_of_dvd_add_four_u hn huv ⟨r, hdr.symm⟩ hd
  · exact hasPosSol_of_dvd_add_four_u hn huv ⟨d, by linarith⟩ hr

/-- Unified `s = 3` quadratic-nonresidue divisor theorem for `n ≡ 1 (mod 4)`:
If `q ∣ (n + 3) / 4` or `q ∣ (3 * n + 1) / 4` satisfies `q % 3 = 2`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_three_qnr {n q : ℕ} (hn4 : n % 4 = 1) (hq3 : q % 3 = 2)
    (hdvd : q ∣ (n + 3) / 4 ∨ q ∣ (3 * n + 1) / 4) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hk : 1 ≤ (q + 1) / 3 := by omega
  have hq_eq : 3 * ((q + 1) / 3) - 1 = q := by omega
  rcases hdvd with h1 | h2
  · rw [← hq_eq] at h1
    exact hasPosSol_of_dvd_add_three hn hk hn4 h1
  · rw [← hq_eq] at h2
    exact hasPosSol_of_dvd_three_mul_add_one hn hk hn4 h2

/-- Unified `s = 7` quadratic-nonresidue divisor theorem for `n ≡ 1 (mod 8)`:
If `q ∣ (n + 7) / 8` or `q ∣ (7 * n + 1) / 8` satisfies `q % 7 ∈ {3, 5, 6}`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_seven_qnr {n q : ℕ} (hn8 : n % 8 = 1)
    (hq7 : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6)
    (hdvd : q ∣ (n + 7) / 8 ∨ q ∣ (7 * n + 1) / 8) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hn4 : n % 4 = 1 := by omega
  rcases hdvd with h1 | h2
  · exact hasPosSol_of_dvd_add_seven_all hn8 h1 hq7
  · rcases hq7 with h3 | h5 | h6
    · have hk : 1 ≤ (q + 4) / 7 := by omega
      have hq_eq : 7 * ((q + 4) / 7) - 4 = q := by omega
      rw [← hq_eq] at h2
      exact hasPosSol_of_dvd_seven_mul_add_one_mod_three hn hk hn8 h2
    · have hk : 1 ≤ (q + 2) / 7 := by omega
      have hq_eq : 7 * ((q + 2) / 7) - 2 = q := by omega
      rw [← hq_eq] at h2
      exact hasPosSol_of_dvd_seven_mul_add_one_mod_five hn hk hn8 h2
    · have hk : 1 ≤ (q + 1) / 7 := by omega
      have hq_eq : 7 * ((q + 1) / 7) - 1 = q := by omega
      obtain ⟨m, hm⟩ := h2
      have h2' : 7 * ((q + 1) / 7) - 1 ∣ (7 * n + 1) / 4 := by
        rw [hq_eq]
        refine ⟨2 * m, ?_⟩
        rw [show q * (2 * m) = 2 * (q * m) by ring, ← hm]
        omega
      exact hasPosSol_of_dvd_seven_mul_add_one_mod_six hn hk hn4 h2'

/-- Closed-form solutions for `n % 11 ∈ {2, 6, 10}` when `n % 5 = 4`
(via `k = 14, 4 * k - 1 = 55 = 5 * 11` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_eleven_of_mod_5_eq_4 {n : ℕ} (hn : 1 ≤ n) (hn5 : n % 5 = 4)
    (h11 : n % 11 = 2 ∨ n % 11 = 6 ∨ n % 11 = 10) :
    HasPosSol n := by
  rcases h11 with h2 | h6 | h10
  · refine hasPosSol_of_form8_dvd hn (k := 14) (u := 49) (v := 4) (by decide) (by ring) ?_
    exact ⟨(n + 196) / 55, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 14) (u := 4) (v := 49) (by decide) (by ring) ?_
    exact ⟨(n + 16) / 55, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 14) (u := 14) (v := 14) (by decide) (by ring) ?_
    exact ⟨(n + 56) / 55, by omega⟩

/-- Closed-form solutions for `(n % 9 = 7 ∧ n % 11 = 2) ∨ (n % 9 = 4 ∧ n % 11 = 6)`
(via `k = 25, 4 * k - 1 = 99 = 9 * 11` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_eleven_of_mod_9 {n : ℕ} (hn : 1 ≤ n)
    (h : (n % 9 = 7 ∧ n % 11 = 2) ∨ (n % 9 = 4 ∧ n % 11 = 6)) :
    HasPosSol n := by
  rcases h with ⟨h9, h11⟩ | ⟨h9, h11⟩
  · refine hasPosSol_of_form8_dvd hn (k := 25) (u := 5) (v := 125) (by decide) (by ring) ?_
    exact ⟨(n + 20) / 99, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 25) (u := 125) (v := 5) (by decide) (by ring) ?_
    exact ⟨(n + 500) / 99, by omega⟩

/-- Closed-form solutions modulo `17` conditioned on `n % 7 ∈ {1, 2, 4}`
(via `k = 30, 4 * k - 1 = 119 = 7 * 17` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_seventeen_of_mod_7 {n : ℕ} (hn : 1 ≤ n)
    (h : (n % 7 = 1 ∧ (n % 17 = 3 ∨ n % 17 = 6 ∨ n % 17 = 11 ∨ n % 17 = 14)) ∨
         (n % 7 = 2 ∧ (n % 17 = 5 ∨ n % 17 = 7 ∨ n % 17 = 11 ∨ n % 17 = 12)) ∨
         (n % 7 = 4 ∧ (n % 17 = 5 ∨ n % 17 = 7 ∨ n % 17 = 10 ∨ n % 17 = 14))) :
    HasPosSol n := by
  rcases h with ⟨h7, h3 | h6 | h11 | h14⟩ | ⟨h7, h5 | h7' | h11 | h12⟩ | ⟨h7, h5 | h7' | h10 | h14⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 12) (v := 75) (by decide) (by ring) ?_
    exact ⟨(n + 48) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 75) (v := 12) (by decide) (by ring) ?_
    exact ⟨(n + 300) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 180) (v := 5) (by decide) (by ring) ?_
    exact ⟨(n + 720) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 5) (v := 180) (by decide) (by ring) ?_
    exact ⟨(n + 20) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 3) (v := 300) (by decide) (by ring) ?_
    exact ⟨(n + 12) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 45) (v := 20) (by decide) (by ring) ?_
    exact ⟨(n + 180) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 10) (v := 90) (by decide) (by ring) ?_
    exact ⟨(n + 40) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 150) (v := 6) (by decide) (by ring) ?_
    exact ⟨(n + 600) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 20) (v := 45) (by decide) (by ring) ?_
    exact ⟨(n + 80) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 300) (v := 3) (by decide) (by ring) ?_
    exact ⟨(n + 1200) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 6) (v := 150) (by decide) (by ring) ?_
    exact ⟨(n + 24) / 119, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 30) (u := 90) (v := 10) (by decide) (by ring) ?_
    exact ⟨(n + 360) / 119, by omega⟩

/-- Closed-form solutions modulo `143 = 11 * 13`
(via `k = 36, 4 * k - 1 = 143` in `hasPosSol_of_form8_dvd`). -/
theorem hasPosSol_of_mod_143 {n : ℕ} (hn : 1 ≤ n)
    (h : (n % 11 = 1 ∧ (n % 13 = 2 ∨ n % 13 = 7)) ∨
         (n % 11 = 2 ∧ (n % 13 = 1 ∨ n % 13 = 4 ∨ n % 13 = 9)) ∨
         (n % 11 = 5 ∧ n % 13 = 7) ∨
         (n % 11 = 6 ∧ (n % 13 = 1 ∨ n % 13 = 3 ∨ n % 13 = 10)) ∨
         (n % 11 = 9 ∧ n % 13 = 2)) :
    HasPosSol n := by
  rcases h with ⟨h11, h2 | h7⟩ | ⟨h11, h1 | h4 | h9⟩ | ⟨h11, h7⟩ | ⟨h11, h1 | h3 | h10⟩ | ⟨h11, h2⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 162) (v := 8) (by decide) (by ring) ?_
    exact ⟨(n + 648) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 8) (v := 162) (by decide) (by ring) ?_
    exact ⟨(n + 32) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 16) (v := 81) (by decide) (by ring) ?_
    exact ⟨(n + 64) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 324) (v := 4) (by decide) (by ring) ?_
    exact ⟨(n + 1296) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 27) (v := 48) (by decide) (by ring) ?_
    exact ⟨(n + 108) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 216) (v := 6) (by decide) (by ring) ?_
    exact ⟨(n + 864) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 81) (v := 16) (by decide) (by ring) ?_
    exact ⟨(n + 324) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 48) (v := 27) (by decide) (by ring) ?_
    exact ⟨(n + 192) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 4) (v := 324) (by decide) (by ring) ?_
    exact ⟨(n + 16) / 143, by omega⟩
  · refine hasPosSol_of_form8_dvd hn (k := 36) (u := 6) (v := 216) (by decide) (by ring) ?_
    exact ⟨(n + 24) / 143, by omega⟩

/-- Shift-divisor theorem for `c = 1` (`n + 4`):
If `d ∣ n + 4` with `d % 4 = 3`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_four_mod_four {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n + 4) (hmod : d % 4 = 3) :
    HasPosSol n :=
  hasPosSol_of_dvd_add_four_u hn (c := 1) (u := 1) (v := 1) (by ring) hd ⟨(d + 1) / 4, by omega⟩

/-- Shift-divisor theorem for `c = 2` (`n + 8` and `n + 16`):
If `(d ∣ n + 8 ∨ d ∣ n + 16)` with `d % 8 = 7`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_eight_or_sixteen {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 8 ∨ d ∣ n + 16) (hmod : d % 8 = 7) :
    HasPosSol n := by
  rcases hd with h8 | h16
  · exact hasPosSol_of_dvd_add_four_u hn (c := 2) (u := 2) (v := 2) (by ring) h8 ⟨(d + 1) / 8, by omega⟩
  · exact hasPosSol_of_dvd_add_four_u hn (c := 2) (u := 4) (v := 1) (by ring) h16 ⟨(d + 1) / 8, by omega⟩

/-- Shift-divisor theorem for `c = 3` (`n + 12` and `n + 36`):
If `(d ∣ n + 12 ∨ d ∣ n + 36)` with `d % 12 = 11`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_twelve_or_thirty_six {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 12 ∨ d ∣ n + 36) (hmod : d % 12 = 11) :
    HasPosSol n := by
  rcases hd with h12 | h36
  · exact hasPosSol_of_dvd_add_four_u hn (c := 3) (u := 3) (v := 3) (by ring) h12 ⟨(d + 1) / 12, by omega⟩
  · exact hasPosSol_of_dvd_add_four_u hn (c := 3) (u := 9) (v := 1) (by ring) h36 ⟨(d + 1) / 12, by omega⟩

/-- Shift-divisor theorem for `c = 4` (`n + 32` and `n + 64`):
If `(d ∣ n + 32 ∨ d ∣ n + 64)` with `d % 16 = 15`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_thirty_two_or_sixty_four {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 32 ∨ d ∣ n + 64) (hmod : d % 16 = 15) :
    HasPosSol n := by
  rcases hd with h32 | h64
  · exact hasPosSol_of_dvd_add_four_u hn (c := 4) (u := 8) (v := 2) (by ring) h32 ⟨(d + 1) / 16, by omega⟩
  · exact hasPosSol_of_dvd_add_four_u hn (c := 4) (u := 16) (v := 1) (by ring) h64 ⟨(d + 1) / 16, by omega⟩

/-- Shift-divisor theorem for `c = 5` (`n + 20` and `n + 100`):
If `(d ∣ n + 20 ∨ d ∣ n + 100)` with `d % 20 = 19`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_twenty_or_hundred {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 20 ∨ d ∣ n + 100) (hmod : d % 20 = 19) :
    HasPosSol n := by
  rcases hd with h20 | h100
  · exact hasPosSol_of_dvd_add_four_u hn (c := 5) (u := 5) (v := 5) (by ring) h20 ⟨(d + 1) / 20, by omega⟩
  · exact hasPosSol_of_dvd_add_four_u hn (c := 5) (u := 25) (v := 1) (by ring) h100 ⟨(d + 1) / 20, by omega⟩

/-- Shift-divisor theorem for `c = 6` (`n + 24`, `n + 48`, `n + 72`, `n + 144`):
If `(d ∣ n + 24 ∨ d ∣ n + 48 ∨ d ∣ n + 72 ∨ d ∣ n + 144)` with `d % 24 = 23`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_c_six {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 24 ∨ d ∣ n + 48 ∨ d ∣ n + 72 ∨ d ∣ n + 144) (hmod : d % 24 = 23) :
    HasPosSol n := by
  rcases hd with h24 | h48 | h72 | h144
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 6) (v := 6) (by ring) h24 ⟨(d + 1) / 24, by omega⟩
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 12) (v := 3) (by ring) h48 ⟨(d + 1) / 24, by omega⟩
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 18) (v := 2) (by ring) h72 ⟨(d + 1) / 24, by omega⟩
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 36) (v := 1) (by ring) h144 ⟨(d + 1) / 24, by omega⟩

/-- Dual square-root-core divisor criterion for `4 * u * n + 1`:
For any `1 ≤ n` and `u * v = c * c`, if `4 * u * n + 1` has a divisor `d`
such that `4 * c ∣ d + 1`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_four_u_mul_add_one {n c u v d : ℕ} (hn : 1 ≤ n)
    (huv : u * v = c * c) (hd_dvd : d ∣ 4 * u * n + 1) (hd_mod : 4 * c ∣ d + 1) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hd_dvd
  obtain ⟨k₀, hk₀⟩ := hd_mod
  have hk_pos : 1 ≤ c * k₀ := by
    rcases Nat.eq_zero_or_pos (c * k₀) with h0 | hpos
    · have : 4 * (c * k₀) = 0 := by rw [h0]
      have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
      omega
    · exact hpos
  have hd_pos : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · omega
    · exact hpos
  have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
  have hd_eq : 4 * (c * k₀) - 1 = d := by omega
  have huv' : (v * (k₀ * k₀)) * u = (c * k₀) * (c * k₀) := by
    calc (v * (k₀ * k₀)) * u
        = (u * v) * (k₀ * k₀) := by ring
      _ = (c * c) * (k₀ * k₀) := by rw [huv]
      _ = (c * k₀) * (c * k₀) := by ring
  have hid : n + 4 * (v * (k₀ * k₀)) + d * ((d + 2) * n) =
      d * (4 * r * v * (k₀ * k₀)) := by
    calc n + 4 * (v * (k₀ * k₀)) + d * ((d + 2) * n)
        = (d + 1) * (d + 1) * n + 4 * (v * (k₀ * k₀)) := by ring
      _ = (4 * c * k₀) * (4 * c * k₀) * n + 4 * (v * (k₀ * k₀)) := by rw [hk₀]
      _ = 16 * (c * c) * (k₀ * k₀) * n + 4 * (v * (k₀ * k₀)) := by ring
      _ = 16 * (u * v) * (k₀ * k₀) * n + 4 * (v * (k₀ * k₀)) := by rw [← huv]
      _ = (4 * u * n + 1) * (4 * v * (k₀ * k₀)) := by ring
      _ = (d * r) * (4 * v * (k₀ * k₀)) := by rw [hr]
      _ = d * (4 * r * v * (k₀ * k₀)) := by ring
  have hle : (d + 2) * n ≤ 4 * r * v * (k₀ * k₀) := by nlinarith
  have hsub : d * (4 * r * v * (k₀ * k₀) - (d + 2) * n) + d * ((d + 2) * n) =
      d * (4 * r * v * (k₀ * k₀)) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hd_dvd' : 4 * (c * k₀) - 1 ∣ n + 4 * (v * (k₀ * k₀)) := by
    rw [hd_eq]
    exact ⟨4 * r * v * (k₀ * k₀) - (d + 2) * n, by linarith⟩
  exact hasPosSol_of_form8_dvd hn hk_pos huv' hd_dvd'

/-- Linear square-root-core divisor criterion for `c * n + u`:
For any `1 ≤ n` and `u * v = c * c`, if `c * n + u` has a divisor `d`
such that `4 * c ∣ d + 1`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_mul_add_u {n c u v d : ℕ} (hn : 1 ≤ n)
    (huv : u * v = c * c) (hd_dvd : d ∣ c * n + u) (hd_mod : 4 * c ∣ d + 1) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hd_dvd
  obtain ⟨k₀, hk₀⟩ := hd_mod
  have hk_pos : 1 ≤ c * k₀ := by
    rcases Nat.eq_zero_or_pos (c * k₀) with h0 | hpos
    · have : 4 * (c * k₀) = 0 := by rw [h0]
      have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
      omega
    · exact hpos
  have hd_pos : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · have : c * n + u = 0 := by omega
      have : 1 ≤ c := by nlinarith
      nlinarith
    · exact hpos
  have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
  have hd_eq : 4 * (c * k₀) - 1 = d := by omega
  have huv' : (u * k₀) * (v * k₀) = (c * k₀) * (c * k₀) := by
    calc (u * k₀) * (v * k₀)
        = (u * v) * (k₀ * k₀) := by ring
      _ = (c * c) * (k₀ * k₀) := by rw [huv]
      _ = (c * k₀) * (c * k₀) := by ring
  have hid : n + 4 * (u * k₀) + d * n = d * (4 * r * k₀) := by
    calc n + 4 * (u * k₀) + d * n
        = (d + 1) * n + 4 * (u * k₀) := by ring
      _ = (4 * c * k₀) * n + 4 * (u * k₀) := by rw [hk₀]
      _ = (c * n + u) * (4 * k₀) := by ring
      _ = (d * r) * (4 * k₀) := by rw [hr]
      _ = d * (4 * r * k₀) := by ring
  have hle : n ≤ 4 * r * k₀ := by nlinarith
  have hsub : d * (4 * r * k₀ - n) + d * n = d * (4 * r * k₀) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have hd_dvd' : 4 * (c * k₀) - 1 ∣ n + 4 * (u * k₀) := by
    rw [hd_eq]
    exact ⟨4 * r * k₀ - n, by linarith⟩
  exact hasPosSol_of_form8_dvd hn hk_pos huv' hd_dvd'

/-- Divisor criterion for `a * n + b` where `a ∣ c` and `b ∣ c`:
If `c = a * a' = b * b'` and `a * n + b` has a divisor `d` with `4 * c ∣ d + 1`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_a_mul_add_b {n c a a' b b' d : ℕ} (hn : 1 ≤ n)
    (ha : c = a * a') (hb : c = b * b') (hd_dvd : d ∣ a * n + b) (hd_mod : 4 * c ∣ d + 1) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hd_dvd
  refine hasPosSol_of_dvd_c_mul_add_u hn (c := c) (u := a' * b) (v := a * b')
    (by calc (a' * b) * (a * b') = (a * a') * (b * b') := by ring
      _ = c * c := by rw [← ha, ← hb])
    ⟨a' * r, by calc c * n + a' * b = a * a' * n + a' * b := by rw [ha]
      _ = a' * (a * n + b) := by ring
      _ = a' * (d * r) := by rw [hr]
      _ = d * (a' * r) := by ring⟩
    hd_mod

/-- Complete `c = 1` triple divisor theorem (`n + 1`, `n + 4`, `4 * n + 1`):
If any of `n + 1`, `n + 4`, or `4 * n + 1` has a divisor `d` with `d % 4 = 3`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_one {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 1 ∨ d ∣ n + 4 ∨ d ∣ 4 * n + 1) (hmod : d % 4 = 3) :
    HasPosSol n := by
  rcases hd with h1 | h4 | h4n
  · exact hasPosSol_of_dvd_c_mul_add_u hn (c := 1) (u := 1) (v := 1) (by ring)
      (by simpa using h1) ⟨(d + 1) / 4, by omega⟩
  · exact hasPosSol_of_dvd_add_four_mod_four hn h4 hmod
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 1) (u := 1) (v := 1) (by ring)
      (by simpa using h4n) ⟨(d + 1) / 4, by omega⟩

/-- Master `c`-core triple divisor theorem:
For any `1 ≤ n` and `u * v = c * c`, if `d` divides `n + 4 * u`, `4 * u * n + 1`, or `c * n + u`
and `4 * c ∣ d + 1`, then `HasPosSol n`. -/
theorem hasPosSol_of_c_triple {n c u v d : ℕ} (hn : 1 ≤ n)
    (huv : u * v = c * c)
    (hd_dvd : d ∣ n + 4 * u ∨ d ∣ 4 * u * n + 1 ∨ d ∣ c * n + u)
    (hd_mod : 4 * c ∣ d + 1) :
    HasPosSol n := by
  rcases hd_dvd with h1 | h2 | h3
  · exact hasPosSol_of_dvd_add_four_u hn huv h1 hd_mod
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn huv h2 hd_mod
  · exact hasPosSol_of_dvd_c_mul_add_u hn huv h3 hd_mod

/-- Complete `c = 2` sextuple divisor theorem (`n + 2`, `2 * n + 1`, `n + 8`, `8 * n + 1`, `n + 16`, `16 * n + 1`):
If any of `n + 2`, `2 * n + 1`, `n + 8`, `8 * n + 1`, `n + 16`, or `16 * n + 1`
has a divisor `d` with `d % 8 = 7`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_two {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 2 ∨ d ∣ 2 * n + 1 ∨ d ∣ n + 8 ∨ d ∣ 8 * n + 1 ∨ d ∣ n + 16 ∨ d ∣ 16 * n + 1)
    (hmod : d % 8 = 7) :
    HasPosSol n := by
  have hd8 : 4 * 2 ∣ d + 1 := ⟨(d + 1) / 8, by omega⟩
  rcases hd with h1 | h2 | h3 | h4 | h5 | h6
  · exact hasPosSol_of_dvd_a_mul_add_b hn (c := 2) (a := 1) (a' := 2) (b := 2) (b' := 1)
      (by ring) (by ring) (by simpa using h1) hd8
  · exact hasPosSol_of_dvd_c_mul_add_u hn (c := 2) (u := 1) (v := 4) (by ring) h2 hd8
  · exact hasPosSol_of_dvd_add_four_u hn (c := 2) (u := 2) (v := 2) (by ring) h3 hd8
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 2) (u := 2) (v := 2) (by ring) h4 hd8
  · exact hasPosSol_of_dvd_add_four_u hn (c := 2) (u := 4) (v := 1) (by ring) h5 hd8
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 2) (u := 4) (v := 1) (by ring) h6 hd8

/-- Complete `c = 3` sextuple divisor theorem (`n + 3`, `3 * n + 1`, `n + 12`, `12 * n + 1`, `n + 36`, `36 * n + 1`):
If any of `n + 3`, `3 * n + 1`, `n + 12`, `12 * n + 1`, `n + 36`, or `36 * n + 1`
has a divisor `d` with `d % 12 = 11`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_three {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 3 ∨ d ∣ 3 * n + 1 ∨ d ∣ n + 12 ∨ d ∣ 12 * n + 1 ∨ d ∣ n + 36 ∨ d ∣ 36 * n + 1)
    (hmod : d % 12 = 11) :
    HasPosSol n := by
  have hd12 : 4 * 3 ∣ d + 1 := ⟨(d + 1) / 12, by omega⟩
  rcases hd with h1 | h2 | h3 | h4 | h5 | h6
  · exact hasPosSol_of_dvd_a_mul_add_b hn (c := 3) (a := 1) (a' := 3) (b := 3) (b' := 1)
      (by ring) (by ring) (by simpa using h1) hd12
  · exact hasPosSol_of_dvd_c_mul_add_u hn (c := 3) (u := 1) (v := 9) (by ring) h2 hd12
  · exact hasPosSol_of_dvd_add_four_u hn (c := 3) (u := 3) (v := 3) (by ring) h3 hd12
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 3) (u := 3) (v := 3) (by ring) h4 hd12
  · exact hasPosSol_of_dvd_add_four_u hn (c := 3) (u := 9) (v := 1) (by ring) h5 hd12
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 3) (u := 9) (v := 1) (by ring) h6 hd12

/-- Type I `s = 11` quadratic-nonresidue divisor theorem for `n ≡ 1 (mod 12)`:
If `(11 * n + 1) / 12` has a divisor `q` with `q % 11 ∈ {7, 8, 10}`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_eleven_mul_add_one_qnr {n q : ℕ} (hn : n % 12 = 1)
    (hq : q ∣ (11 * n + 1) / 12) (hmod : q % 11 = 7 ∨ q % 11 = 8 ∨ q % 11 = 10) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 4 * (3 * ((11 * n + 1) / 12)) = 11 * n + 1 := by omega
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  rw [hr] at hY
  rcases hmod with h7 | h8 | h10
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 3) (a' := 1) (b := 1) (b' := 3)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(3 * q + 1) / 11, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 1) (a' := 3) (b := 3) (b' := 1)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(1 * q + 3) / 11, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 1) (a' := 3) (b := 1) (b' := 3)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(1 * q + 1) / 11, by omega⟩

/-- Type I `s = 23` quadratic-nonresidue divisor theorem for `n ≡ 1 (mod 24)`:
If `(23 * n + 1) / 24` has a divisor `q` with `q % 23 ∈ {7, 10, 11, 15, 17, 19, 20, 21, 22}`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_twenty_three_mul_add_one_qnr {n q : ℕ} (hn : n % 24 = 1)
    (hq : q ∣ (23 * n + 1) / 24)
    (hmod : q % 23 = 7 ∨ q % 23 = 10 ∨ q % 23 = 11 ∨ q % 23 = 15 ∨ q % 23 = 17 ∨
            q % 23 = 19 ∨ q % 23 = 20 ∨ q % 23 = 21 ∨ q % 23 = 22) :
    HasPosSol n := by
  have hn_pos : 1 ≤ n := by omega
  have hY : 4 * (6 * ((23 * n + 1) / 24)) = 23 * n + 1 := by omega
  obtain ⟨r, hr⟩ := hq
  have hq_pos : 1 ≤ q := by omega
  have hr_pos : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · omega
    · exact hpos
  rw [hr] at hY
  rcases hmod with h7 | h10 | h11 | h15 | h17 | h19 | h20 | h21 | h22
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 3) (a' := 2) (b := 2) (b' := 3)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(3 * q + 2) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 2) (a' := 3) (b := 3) (b' := 2)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(2 * q + 3) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 2) (a' := 3) (b := 1) (b' := 6)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(2 * q + 1) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 3) (a' := 2) (b := 1) (b' := 6)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(3 * q + 1) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 1) (a' := 6) (b := 6) (b' := 1)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(1 * q + 6) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 6) (a' := 1) (b := 1) (b' := 6)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(6 * q + 1) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 1) (a' := 6) (b := 3) (b' := 2)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(1 * q + 3) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 1) (a' := 6) (b := 2) (b' := 3)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(1 * q + 2) / 23, by omega⟩
  · exact hasPosSol_of_dvd_Y_direct hn_pos hq_pos hr_pos (a := 1) (a' := 6) (b := 1) (b' := 6)
      (by decide) (by decide) (by decide) (by ring) (by ring) hY ⟨(1 * q + 1) / 23, by omega⟩

/-- Divisor criterion for `a * n + b` with `4 * c ∣ n + d`:
For any `1 ≤ n, a, b`, if `c = a * a' = b * b'`, `d ∣ a * n + b`, and `4 * c ∣ n + d`,
then `HasPosSol n` (via `x = c * k₀`, `d₁ = n * a * k₀`, `d₂ = b * k₀`). -/
theorem hasPosSol_of_dvd_a_mul_add_b_add_n {n c a a' b b' d : ℕ} (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hca : c = a * a') (hcb : c = b * b')
    (hd_dvd : d ∣ a * n + b) (hd_mod : 4 * c ∣ n + d) :
    HasPosSol n := by
  obtain ⟨r, hr⟩ := hd_dvd
  obtain ⟨k₀, hk₀⟩ := hd_mod
  have hk₀_pos : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with rfl | hpos
    · omega
    · exact hpos
  have hx_pos : 1 ≤ c * k₀ := by
    rcases Nat.eq_zero_or_pos (c * k₀) with h0 | hpos
    · have : 4 * (c * k₀) = 0 := by rw [h0]
      have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
      omega
    · exact hpos
  have hx_eq : 4 * (c * k₀) = n + d := by linarith
  have hd1_pos : 1 ≤ n * a * k₀ := Nat.mul_pos (Nat.mul_pos hn ha) hk₀_pos
  have hd2_pos : 1 ≤ b * k₀ := Nat.mul_pos hb hk₀_pos
  exact hasPosSol_of_dvd_nx_add (x := c * k₀) (s := d) (d₁ := n * a * k₀) (d₂ := b * k₀)
    hn hx_pos hd1_pos hd2_pos hx_eq
    ⟨a', by rw [hca]; ring⟩
    ⟨n * b', by rw [hcb]; ring⟩
    ⟨r * k₀, by
      calc n * a * k₀ + b * k₀
          = (a * n + b) * k₀ := by ring
        _ = (d * r) * k₀ := by rw [hr]
        _ = d * (r * k₀) := by ring⟩

/-- Dual congruence shift-divisor criterion for `n + 4 * u` with `4 * c ∣ n + d`:
For any `n % 4 = 1`, `1 ≤ u`, and `u * v = c * c`, if `d ∣ n + 4 * u` and `4 * c ∣ n + d`,
then `HasPosSol n` (via `hasPosSol_of_four_k_sub_one_mul_sub_dvd_sq`). -/
theorem hasPosSol_of_dvd_add_four_u_add_n {n c u v d : ℕ} (hn4 : n % 4 = 1) (hu : 1 ≤ u)
    (huv : u * v = c * c) (hd_dvd : d ∣ n + 4 * u) (hd_mod : 4 * c ∣ n + d) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := hd_dvd
  obtain ⟨k₀, hk₀⟩ := hd_mod
  have hx_pos : 1 ≤ c * k₀ := by
    rcases Nat.eq_zero_or_pos (c * k₀) with h0 | hpos
    · have : 4 * (c * k₀) = 0 := by rw [h0]
      have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
      omega
    · exact hpos
  have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
  have hd4 : d % 4 = 3 := by omega
  have hdr4 : (d * r) % 4 = 1 := by omega
  have hmul_mod : (d * r) % 4 = ((d % 4) * (r % 4)) % 4 := Nat.mul_mod d r 4
  rw [hd4, hdr4] at hmul_mod
  have hr4 : r % 4 = 3 := by omega
  set k := (r + 1) / 4
  have hk_pos : 1 ≤ k := by omega
  have hr_eq : 4 * k - 1 = r := by omega
  have h4k : 4 * k = r + 1 := by omega
  have hlin : 4 * ((4 * k - 1) * (c * k₀)) = 4 * (n * k + u) := by
    calc 4 * ((4 * k - 1) * (c * k₀))
        = r * (4 * c * k₀) := by rw [hr_eq]; ring
      _ = r * (n + d) := by rw [← hk₀]
      _ = n * r + d * r := by ring
      _ = n * r + (n + 4 * u) := by rw [← hr]
      _ = n * (r + 1) + 4 * u := by ring
      _ = n * (4 * k) + 4 * u := by rw [← h4k]
      _ = 4 * (n * k + u) := by ring
  have hsub_eq : (4 * k - 1) * (c * k₀) - n * k = u := by omega
  have hlt : n * k < (4 * k - 1) * (c * k₀) := by omega
  refine hasPosSol_of_four_k_sub_one_mul_sub_dvd_sq hn hk_pos hx_pos hlt ?_
  rw [hsub_eq]
  refine ⟨(4 * k - 1) * v * (k₀ * k₀), ?_⟩
  calc (4 * k - 1) * ((c * k₀) * (c * k₀))
      = (4 * k - 1) * (c * c) * (k₀ * k₀) := by ring
    _ = (4 * k - 1) * (u * v) * (k₀ * k₀) := by rw [← huv]
    _ = u * ((4 * k - 1) * v * (k₀ * k₀)) := by ring

/-- Explicit `c = 4` divisor theorem (`4 * c = 16`):
For any `1 ≤ n`, if any of `n + 32`, `32 * n + 1`, `n + 64`, or `64 * n + 1`
has a divisor `d ≡ 15 (mod 16)`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_four {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 32 ∨ d ∣ 32 * n + 1 ∨ d ∣ n + 64 ∨ d ∣ 64 * n + 1)
    (hmod : d % 16 = 15) :
    HasPosSol n := by
  have hd16 : 4 * 4 ∣ d + 1 := ⟨(d + 1) / 16, by omega⟩
  rcases hd with h1 | h2 | h3 | h4
  · exact hasPosSol_of_dvd_add_four_u hn (c := 4) (u := 8) (v := 2) rfl h1 hd16
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 4) (u := 8) (v := 2) rfl h2 hd16
  · exact hasPosSol_of_dvd_add_four_u hn (c := 4) (u := 16) (v := 1) rfl h3 hd16
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 4) (u := 16) (v := 1) rfl h4 hd16

/-- Combined `c = 4` divisor theorem for `n % 16 = 9`:
When `n % 16 = 9`, ANY divisor `d % 8 = 7` (whether `d % 16 = 7` or `d % 16 = 15`)
of `n + 32` or `n + 64` gives `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_four_of_mod_16_eq_9 {n d : ℕ} (hn16 : n % 16 = 9)
    (hd : d ∣ n + 32 ∨ d ∣ n + 64) (hmod : d % 8 = 7) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hn4 : n % 4 = 1 := by omega
  have hd16_cases : d % 16 = 15 ∨ d % 16 = 7 := by omega
  rcases hd16_cases with hd15 | hd7
  · rcases hd with h1 | h2
    · exact hasPosSol_of_dvd_c_four hn (Or.inl h1) hd15
    · exact hasPosSol_of_dvd_c_four hn (Or.inr (Or.inr (Or.inl h2))) hd15
  · have hnd16 : 4 * 4 ∣ n + d := ⟨(n + d) / 16, by omega⟩
    rcases hd with h1 | h2
    · exact hasPosSol_of_dvd_add_four_u_add_n hn4 (c := 4) (u := 8) (v := 2)
        (by decide) rfl h1 hnd16
    · exact hasPosSol_of_dvd_add_four_u_add_n hn4 (c := 4) (u := 16) (v := 1)
        (by decide) rfl h2 hnd16

/-- Explicit `c = 6` divisor theorem (`4 * c = 24`):
For any `1 ≤ n`, if any of `n + 6`, `6 * n + 1`, `2 * n + 3`, `3 * n + 2`,
`n + 24`, `24 * n + 1`, `n + 48`, `48 * n + 1`, `n + 72`, `72 * n + 1`,
`n + 144`, or `144 * n + 1` has a divisor `d ≡ 23 (mod 24)`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_six {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 6 ∨ d ∣ 6 * n + 1 ∨ d ∣ 2 * n + 3 ∨ d ∣ 3 * n + 2 ∨
          d ∣ n + 24 ∨ d ∣ 24 * n + 1 ∨ d ∣ n + 48 ∨ d ∣ 48 * n + 1 ∨
          d ∣ n + 72 ∨ d ∣ 72 * n + 1 ∨ d ∣ n + 144 ∨ d ∣ 144 * n + 1)
    (hmod : d % 24 = 23) :
    HasPosSol n := by
  have hd24 : 4 * 6 ∣ d + 1 := ⟨(d + 1) / 24, by omega⟩
  rcases hd with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · exact hasPosSol_of_dvd_a_mul_add_b hn (c := 6) (a := 1) (a' := 6) (b := 6) (b' := 1)
      rfl rfl (by simpa using h1) hd24
  · exact hasPosSol_of_dvd_c_mul_add_u hn (c := 6) (u := 1) (v := 36) rfl h2 hd24
  · exact hasPosSol_of_dvd_a_mul_add_b hn (c := 6) (a := 2) (a' := 3) (b := 3) (b' := 2)
      rfl rfl h3 hd24
  · exact hasPosSol_of_dvd_a_mul_add_b hn (c := 6) (a := 3) (a' := 2) (b := 2) (b' := 3)
      rfl rfl h4 hd24
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 6) (v := 6) rfl h5 hd24
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 6) (u := 6) (v := 6) rfl h6 hd24
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 12) (v := 3) rfl h7 hd24
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 6) (u := 12) (v := 3) rfl h8 hd24
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 18) (v := 2) rfl h9 hd24
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 6) (u := 18) (v := 2) rfl h10 hd24
  · exact hasPosSol_of_dvd_add_four_u hn (c := 6) (u := 36) (v := 1) rfl h11 hd24
  · exact hasPosSol_of_dvd_four_u_mul_add_one hn (c := 6) (u := 36) (v := 1) rfl h12 hd24

/-- Universal two-denominator remainder criterion:
For any `1 ≤ n, X, Z`, if `n * (X + Z) < 4 * X * Z` and `(4 * X * Z - n * (X + Z)) ∣ n * X * Z`,
then `HasPosSol n` via denominators `X`, `n * X * Z / (4 * X * Z - n * (X + Z))`, and `Z`. -/
theorem hasPosSol_of_four_mul_sub {n X Z : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hZ : 1 ≤ Z)
    (hlt : n * (X + Z) < 4 * X * Z)
    (hdvd : (4 * X * Z - n * (X + Z)) ∣ (n * X * Z)) :
    HasPosSol n := by
  set U := 4 * X * Z - n * (X + Z)
  have hU_pos : 1 ≤ U := by omega
  have hU_eq : U + n * (X + Z) = 4 * X * Z := Nat.sub_add_cancel (le_of_lt hlt)
  obtain ⟨Y, hY⟩ := hdvd
  have hnXZ : 1 ≤ n * X * Z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hY_pos : 1 ≤ Y := by
    rcases Nat.eq_zero_or_pos Y with rfl | hpos
    · omega
    · exact hpos
  rw [hasPosSol_iff_poly n hn]
  refine ⟨X, Y, Z, hX, hY_pos, hZ, ?_⟩
  calc 4 * X * Y * Z
      = (4 * X * Z) * Y := by ring
    _ = (U + n * (X + Z)) * Y := by rw [← hU_eq]
    _ = (U * Y) + n * X * Y + n * Y * Z := by ring
    _ = (n * X * Z) + n * X * Y + n * Y * Z := by rw [← hY]
    _ = n * (X * Y + X * Z + Y * Z) := by ring

/-- Pure `(X, Z)` square-divisor criterion:
For any `1 ≤ n, X, Z` with `n * (X + Z) < 4 * X * Z`, if
`(4 * X * Z - n * (X + Z)) ∣ (4 * Z - n) * X^2`, then `HasPosSol n`. -/
theorem hasPosSol_of_four_mul_sub_dvd_sq {n X Z : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hZ : 1 ≤ Z)
    (hlt : n * (X + Z) < 4 * X * Z)
    (hdvd : (4 * X * Z - n * (X + Z)) ∣ (4 * Z - n) * (X * X)) :
    HasPosSol n := by
  apply hasPosSol_of_four_mul_sub hn hX hZ hlt
  set U := 4 * X * Z - n * (X + Z)
  have hU_pos : 1 ≤ U := by omega
  have hU_eq : U + n * (X + Z) = 4 * X * Z := Nat.sub_add_cancel (le_of_lt hlt)
  have hlt_Z : n * X < 4 * X * Z := by nlinarith
  have hn_lt_4Z : n < 4 * Z := by nlinarith
  have hs2_eq : (4 * Z - n) + n = 4 * Z := Nat.sub_add_cancel (le_of_lt hn_lt_4Z)
  have hid : n * X * Z + U * X = (4 * Z - n) * (X * X) := by nlinarith
  obtain ⟨q, hq⟩ := hdvd
  have hnXZ : 1 ≤ n * X * Z := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hle : X ≤ q := by nlinarith
  have hsub : q - X + X = q := Nat.sub_add_cancel hle
  refine ⟨q - X, ?_⟩
  nlinarith

/-- Quadratic shift-divisor theorem for `n^2 + 4 * u` with `4 * c ∣ n + d`:
For any `n % 4 = 1`, `1 ≤ u`, and `u * v = c * c`, if `d ∣ n * n + 4 * u` and `4 * c ∣ n + d`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_sq_add_four_u_add_n {n c u v d : ℕ} (hn4 : n % 4 = 1) (hu : 1 ≤ u)
    (huv : u * v = c * c) (hd_dvd : d ∣ n * n + 4 * u) (hd_mod : 4 * c ∣ n + d) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  obtain ⟨r, hr⟩ := hd_dvd
  obtain ⟨k₀, hk₀⟩ := hd_mod
  have hX_pos : 1 ≤ c * k₀ := by
    rcases Nat.eq_zero_or_pos (c * k₀) with h0 | hpos
    · have : 4 * (c * k₀) = 0 := by rw [h0]
      have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
      omega
    · exact hpos
  have hassoc : 4 * (c * k₀) = 4 * c * k₀ := by ring
  have hd4 : d % 4 = 3 := by omega
  have hn2_4 : (n * n) % 4 = 1 := by
    rw [Nat.mul_mod, hn4]
  have hdr4 : (d * r) % 4 = 1 := by omega
  have hmul_mod : (d * r) % 4 = ((d % 4) * (r % 4)) % 4 := Nat.mul_mod d r 4
  rw [hd4, hdr4] at hmul_mod
  have hr4 : r % 4 = 3 := by omega
  set Z := (n + r) / 4
  have hZ_pos : 1 ≤ Z := by omega
  have h4Z : 4 * Z = n + r := by omega
  have h4Z_sub : 4 * Z - n = r := by omega
  have hlin : 4 * (4 * (c * k₀) * Z) = 4 * (n * (c * k₀ + Z) + u) := by
    calc 4 * (4 * (c * k₀) * Z)
        = (4 * c * k₀) * (4 * Z) := by ring
      _ = (n + d) * (n + r) := by rw [← hk₀, h4Z]
      _ = n * (n + d + r) + d * r := by ring
      _ = n * (n + d + r) + (n * n + 4 * u) := by rw [← hr]
      _ = n * ((n + d) + (n + r)) + 4 * u := by ring
      _ = n * (4 * c * k₀ + 4 * Z) + 4 * u := by rw [hk₀, ← h4Z]
      _ = 4 * (n * (c * k₀ + Z) + u) := by ring
  have hsub_eq : 4 * (c * k₀) * Z - n * (c * k₀ + Z) = u := by omega
  have hlt : n * (c * k₀ + Z) < 4 * (c * k₀) * Z := by omega
  refine hasPosSol_of_four_mul_sub_dvd_sq hn hX_pos hZ_pos hlt ?_
  rw [hsub_eq, h4Z_sub]
  refine ⟨r * v * (k₀ * k₀), ?_⟩
  calc r * ((c * k₀) * (c * k₀))
      = r * (c * c) * (k₀ * k₀) := by ring
    _ = r * (u * v) * (k₀ * k₀) := by rw [← huv]
    _ = u * (r * v * (k₀ * k₀)) := by ring

/-- Type II `(a, s, Δ)` discriminant criterion (`a * (n + s) + Δ^2 = a^2 * s^2`):
For any `1 ≤ n, a` with `4 ∣ n + s`, if `a * (n + s) + Δ * Δ = (a * s) * (a * s)`,
then `HasPosSol n` (equivalently `a * s * (a * s - 1) - n * a = Δ^2`). -/
theorem hasPosSol_of_as_sq_type2 {n a s Δ : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (h4 : 4 ∣ n + s) (heq : a * (n + s) + Δ * Δ = (a * s) * (a * s)) :
    HasPosSol n := by
  obtain ⟨x, hx_eq⟩ := h4
  have hx_pos : 1 ≤ x := by omega
  set S := a * s
  have hsq : Δ * Δ + 4 * (a * x) = S * S := by
    dsimp [S]
    calc Δ * Δ + 4 * (a * x)
        = a * (4 * x) + Δ * Δ := by ring
      _ = a * (n + s) + Δ * Δ := by rw [← hx_eq]
      _ = (a * s) * (a * s) := heq
  have hax_pos : 1 ≤ a * x := Nat.mul_pos ha hx_pos
  have hlt : Δ < S := by nlinarith
  have hS2 : (S * S) % 2 = S % 2 := by
    rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [Nat.mul_mod, h]
  have hΔ2 : (Δ * Δ) % 2 = Δ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one Δ with h | h <;> simp [Nat.mul_mod, h]
  have hpar : (S - Δ) % 2 = 0 := by omega
  set y := (S - Δ) / 2
  set z := (S + Δ) / 2
  have hy : 1 ≤ y := by omega
  have hz : 1 ≤ z := by omega
  have hyz_sum : y + z = S := by omega
  have hy2 : 2 * y + Δ = S := by omega
  have hz2 : 2 * z = S + Δ := by omega
  have h4yz : 4 * (y * z) + Δ * Δ = S * S := by nlinarith
  have hyz_prod : y * z = a * x := by omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, n * y, n * z, hx_pos, Nat.mul_pos hn hy, Nat.mul_pos hn hz, ?_⟩
  calc 4 * x * (n * y) * (n * z)
      = n * n * (4 * x) * (y * z) := by ring
    _ = n * n * (n + s) * (a * x) := by rw [← hx_eq, hyz_prod]
    _ = n * (n * n * (a * x) + n * x * S) := by dsimp [S]; ring
    _ = n * (n * n * (y * z) + n * x * (y + z)) := by rw [← hyz_prod, ← hyz_sum]
    _ = n * (x * (n * y) + x * (n * z) + (n * y) * (n * z)) := by ring

/-- Type I `(a, s, Δ)` discriminant criterion (`a * (s * n + 1) + Δ^2 = a^2 * s^2`):
For any `1 ≤ n, a` with `4 ∣ s * n + 1`, if `a * (s * n + 1) + Δ * Δ = (a * s) * (a * s)`,
then `HasPosSol n` (equivalently `a * s * (a * s - n) - a = Δ^2`). -/
theorem hasPosSol_of_as_sq_type1 {n a s Δ : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (h4 : 4 ∣ s * n + 1) (heq : a * (s * n + 1) + Δ * Δ = (a * s) * (a * s)) :
    HasPosSol n := by
  obtain ⟨N, hN_eq⟩ := h4
  have hN_pos : 1 ≤ N := by omega
  set S := a * s
  have hsq : Δ * Δ + 4 * (a * N) = S * S := by
    dsimp [S]
    calc Δ * Δ + 4 * (a * N)
        = a * (4 * N) + Δ * Δ := by ring
      _ = a * (s * n + 1) + Δ * Δ := by rw [← hN_eq]
      _ = (a * s) * (a * s) := heq
  have haN_pos : 1 ≤ a * N := Nat.mul_pos ha hN_pos
  have hlt : Δ < S := by nlinarith
  have hS2 : (S * S) % 2 = S % 2 := by
    rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [Nat.mul_mod, h]
  have hΔ2 : (Δ * Δ) % 2 = Δ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one Δ with h | h <;> simp [Nat.mul_mod, h]
  have hpar : (S - Δ) % 2 = 0 := by omega
  set y := (S - Δ) / 2
  set z := (S + Δ) / 2
  have hy : 1 ≤ y := by omega
  have hz : 1 ≤ z := by omega
  have hyz_sum : y + z = S := by omega
  have hy2 : 2 * y + Δ = S := by omega
  have hz2 : 2 * z = S + Δ := by omega
  have h4yz : 4 * (y * z) + Δ * Δ = S * S := by nlinarith
  have hyz_prod : y * z = a * N := by omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨y, z, n * N, hy, hz, Nat.mul_pos hn hN_pos, ?_⟩
  calc 4 * y * z * (n * N)
      = n * (4 * N) * (y * z) := by ring
    _ = n * (s * n + 1) * (a * N) := by rw [← hN_eq, hyz_prod]
    _ = n * ((a * N) + S * (n * N)) := by dsimp [S]; ring
    _ = n * ((y * z) + (y + z) * (n * N)) := by rw [← hyz_prod, ← hyz_sum]
    _ = n * (y * z + y * (n * N) + z * (n * N)) := by ring

/-- Third `(a, s, Δ)` discriminant criterion (`a * (s + 1) * n + Δ^2 = a^2 * s^2`):
For any `1 ≤ n, a` with `4 ∣ s + 1`, if `a * (s + 1) * n + Δ * Δ = (a * s) * (a * s)`,
then `HasPosSol n` (equivalently `a * s * (a * s - n) - a * n = Δ^2`). -/
theorem hasPosSol_of_as_sq_mul_n {n a s Δ : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (h4 : 4 ∣ s + 1) (heq : a * (s + 1) * n + Δ * Δ = (a * s) * (a * s)) :
    HasPosSol n := by
  obtain ⟨k, hk_eq⟩ := h4
  have hk_pos : 1 ≤ k := by omega
  set S := a * s
  have hsq : Δ * Δ + 4 * (a * k * n) = S * S := by
    dsimp [S]
    calc Δ * Δ + 4 * (a * k * n)
        = a * (4 * k) * n + Δ * Δ := by ring
      _ = a * (s + 1) * n + Δ * Δ := by rw [← hk_eq]
      _ = (a * s) * (a * s) := heq
  have hakn_pos : 1 ≤ a * k * n := Nat.mul_pos (Nat.mul_pos ha hk_pos) hn
  have hlt : Δ < S := by nlinarith
  have hS2 : (S * S) % 2 = S % 2 := by
    rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [Nat.mul_mod, h]
  have hΔ2 : (Δ * Δ) % 2 = Δ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one Δ with h | h <;> simp [Nat.mul_mod, h]
  have hpar : (S - Δ) % 2 = 0 := by omega
  set y := (S - Δ) / 2
  set z := (S + Δ) / 2
  have hy : 1 ≤ y := by omega
  have hz : 1 ≤ z := by omega
  have hyz_sum : y + z = S := by omega
  have hy2 : 2 * y + Δ = S := by omega
  have hz2 : 2 * z = S + Δ := by omega
  have h4yz : 4 * (y * z) + Δ * Δ = S * S := by nlinarith
  have hyz_prod : y * z = a * k * n := by omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨y, z, n * k, hy, hz, Nat.mul_pos hn hk_pos, ?_⟩
  calc 4 * y * z * (n * k)
      = (4 * k) * (y * z) * n := by ring
    _ = (s + 1) * (a * k * n) * n := by rw [← hk_eq, hyz_prod]
    _ = n * ((a * k * n) + S * (n * k)) := by dsimp [S]; ring
    _ = n * ((y * z) + (y + z) * (n * k)) := by rw [← hyz_prod, ← hyz_sum]
    _ = n * (y * z + y * (n * k) + z * (n * k)) := by ring

/-- Master `(a, s, Δ)` Discriminant Triple Theorem:
For any `n % 4 = 1`, `s % 4 = 3`, `1 ≤ a`, and `Δ : ℕ`, if `(a * s)^2 - Δ^2` equals any of:
1. `a * (n + s)`,
2. `a * (s * n + 1)`, or
3. `a * (s + 1) * n`,
then `HasPosSol n`. -/
theorem hasPosSol_of_as_sq_triple {n a s Δ : ℕ} (hn4 : n % 4 = 1) (hs4 : s % 4 = 3) (ha : 1 ≤ a)
    (heq : a * (n + s) + Δ * Δ = (a * s) * (a * s) ∨
           a * (s * n + 1) + Δ * Δ = (a * s) * (a * s) ∨
           a * (s + 1) * n + Δ * Δ = (a * s) * (a * s)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases heq with h1 | h2 | h3
  · exact hasPosSol_of_as_sq_type2 hn ha ⟨(n + s) / 4, by omega⟩ h1
  · have hsn4 : (s * n) % 4 = 3 := by
      rw [Nat.mul_mod, hs4, hn4]
    exact hasPosSol_of_as_sq_type1 hn ha ⟨(s * n + 1) / 4, by omega⟩ h2
  · exact hasPosSol_of_as_sq_mul_n hn ha ⟨(s + 1) / 4, by omega⟩ h3

/-- Master Discriminant Equation for `n + s` (`n + s + d * δ^2 = c^2 * d * s^2`):
For any `1 ≤ n, c, d` with `4 ∣ n + s`, if `n + s + d * δ * δ = c * c * d * s * s`,
then `HasPosSol n`. -/
theorem hasPosSol_of_master_disc_add_s {n s c d δ : ℕ} (hn : 1 ≤ n)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (h4 : 4 ∣ n + s)
    (heq : n + s + d * δ * δ = c * c * d * s * s) :
    HasPosSol n := by
  refine hasPosSol_of_as_sq_type2 (a := c * c * d) (s := s) (Δ := c * d * δ)
    hn (Nat.mul_pos (Nat.mul_pos hc hc) hd) h4 ?_
  calc (c * c * d) * (n + s) + (c * d * δ) * (c * d * δ)
      = c * c * d * (n + s + d * δ * δ) := by ring
    _ = c * c * d * (c * c * d * s * s) := by rw [heq]
    _ = ((c * c * d) * s) * ((c * c * d) * s) := by ring

/-- Master Discriminant Equation for `s * n + 1` (`s * n + 1 + d * δ^2 = c^2 * d * s^2`):
For any `1 ≤ n, c, d` with `4 ∣ s * n + 1`, if `s * n + 1 + d * δ * δ = c * c * d * s * s`,
then `HasPosSol n`. -/
theorem hasPosSol_of_master_disc_mul_s {n s c d δ : ℕ} (hn : 1 ≤ n)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (h4 : 4 ∣ s * n + 1)
    (heq : s * n + 1 + d * δ * δ = c * c * d * s * s) :
    HasPosSol n := by
  refine hasPosSol_of_as_sq_type1 (a := c * c * d) (s := s) (Δ := c * d * δ)
    hn (Nat.mul_pos (Nat.mul_pos hc hc) hd) h4 ?_
  calc (c * c * d) * (s * n + 1) + (c * d * δ) * (c * d * δ)
      = c * c * d * (s * n + 1 + d * δ * δ) := by ring
    _ = c * c * d * (c * c * d * s * s) := by rw [heq]
    _ = ((c * c * d) * s) * ((c * c * d) * s) := by ring

/-- Universal Single-Equation Discriminant Criterion for Erdős–Straus:
For any odd `n ≥ 1`, if `1 ≤ Z₀, S`, `n < 4 * Z₀`, and
`4 * n * Z₀ * S + (4 * Z₀ - n) * Δ^2 = (4 * Z₀ - n) * S^2`,
then `HasPosSol n` via denominators `Z₀`, `(S - Δ) / 2`, and `(S + Δ) / 2`.
Every positive integer solution to `4 / n = 1 / x + 1 / y + 1 / z` satisfies this single equation
with `Z₀ = x`, `S = y + z`, and `Δ = z - y` (for `y ≤ z`). -/
theorem hasPosSol_of_disc_eq {n Z₀ S Δ : ℕ} (hn_odd : n % 2 = 1) (hZ₀ : 1 ≤ Z₀) (hS : 1 ≤ S)
    (hlt : n < 4 * Z₀)
    (heq : 4 * n * Z₀ * S + (4 * Z₀ - n) * (Δ * Δ) = (4 * Z₀ - n) * (S * S)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  set R := 4 * Z₀ - n
  have hR_pos : 1 ≤ R := by omega
  have hR_eq : R + n = 4 * Z₀ := Nat.sub_add_cancel (le_of_lt hlt)
  have hR_odd : R % 2 = 1 := by omega
  have hnZ₀S : 1 ≤ 4 * n * Z₀ * S := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt_sq : Δ * Δ < S * S := by nlinarith
  have hlt_Δ : Δ < S := by nlinarith
  have hS2 : (S * S) % 2 = S % 2 := by
    rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [Nat.mul_mod, h]
  have hΔ2 : (Δ * Δ) % 2 = Δ % 2 := by
    rcases Nat.mod_two_eq_zero_or_one Δ with h | h <;> simp [Nat.mul_mod, h]
  have hRS2 : (R * (S * S)) % 2 = S % 2 := by
    rw [Nat.mul_mod, hR_odd, hS2]
    omega
  have hRΔ2 : (R * (Δ * Δ)) % 2 = Δ % 2 := by
    rw [Nat.mul_mod, hR_odd, hΔ2]
    omega
  have heq_mod : (R * (S * S)) % 2 = (R * (Δ * Δ)) % 2 := by
    have h4mul : 4 * (n * Z₀ * S) + R * (Δ * Δ) = R * (S * S) := by linarith
    omega
  have hpar : (S - Δ) % 2 = 0 := by omega
  set y := (S - Δ) / 2
  set z := (S + Δ) / 2
  have hy : 1 ≤ y := by omega
  have hz : 1 ≤ z := by omega
  have hyz_sum : y + z = S := by omega
  have hy2 : 2 * y + Δ = S := by omega
  have hz2 : 2 * z = S + Δ := by omega
  have h4yz : 4 * (y * z) + Δ * Δ = S * S := by nlinarith
  have hR4yz : 4 * (R * y * z) + R * (Δ * Δ) = R * (S * S) := by
    calc 4 * (R * y * z) + R * (Δ * Δ)
        = R * (4 * (y * z) + Δ * Δ) := by ring
      _ = R * (S * S) := by rw [h4yz]
  have h4lin : 4 * (n * Z₀ * S) = 4 * (R * y * z) := by linarith
  have hlin : n * Z₀ * S = R * y * z := by omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨Z₀, y, z, hZ₀, hy, hz, ?_⟩
  calc 4 * Z₀ * y * z
      = (R + n) * y * z := by rw [hR_eq]
    _ = R * y * z + n * y * z := by ring
    _ = n * Z₀ * S + n * y * z := by rw [← hlin]
    _ = n * Z₀ * (y + z) + n * y * z := by rw [← hyz_sum]
    _ = n * (Z₀ * y + Z₀ * z + y * z) := by ring

/-- Complete Single-Equation Discriminant Equivalence for Erdős–Straus:
For any odd `n ≥ 1`, `HasPosSol n` holds if and only if there exist `Z₀, S, Δ : ℕ` with
`1 ≤ Z₀`, `1 ≤ S`, `n < 4 * Z₀`, and
`4 * n * Z₀ * S + (4 * Z₀ - n) * Δ^2 = (4 * Z₀ - n) * S^2`. -/
theorem hasPosSol_iff_disc_eq {n : ℕ} (hn_odd : n % 2 = 1) :
    HasPosSol n ↔ ∃ Z₀ S Δ : ℕ, 1 ≤ Z₀ ∧ 1 ≤ S ∧ n < 4 * Z₀ ∧
      4 * n * Z₀ * S + (4 * Z₀ - n) * (Δ * Δ) = (4 * Z₀ - n) * (S * S) := by
  have hn : 1 ≤ n := by omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_poly n hn] at hsol
    obtain ⟨x, y, z, hx, hy, hz, hpoly⟩ := hsol
    have hyz_pos : 1 ≤ y * z := Nat.mul_pos hy hz
    have hnx_pos : 1 ≤ n * x * (y + z) := Nat.mul_pos (Nat.mul_pos hn hx) (by omega)
    have hlt_mul : n * (y * z) < 4 * x * (y * z) := by linarith
    have hlt : n < 4 * x := by nlinarith
    have hR_eq : (4 * x - n) + n = 4 * x := Nat.sub_add_cancel (le_of_lt hlt)
    have hR_yz : (4 * x - n) * (y * z) = n * x * (y + z) := by
      have : (4 * x - n) * (y * z) + n * (y * z) = 4 * x * y * z := by
        calc (4 * x - n) * (y * z) + n * (y * z)
            = ((4 * x - n) + n) * (y * z) := by ring
          _ = 4 * x * (y * z) := by rw [hR_eq]
          _ = 4 * x * y * z := by ring
      linarith
    rcases le_total y z with hyz | hzy
    · refine ⟨x, y + z, z - y, hx, by omega, hlt, ?_⟩
      have hsub : z - y + y = z := Nat.sub_add_cancel hyz
      have hsq : 4 * (y * z) + (z - y) * (z - y) = (y + z) * (y + z) := by nlinarith
      calc 4 * n * x * (y + z) + (4 * x - n) * ((z - y) * (z - y))
          = 4 * (n * x * (y + z)) + (4 * x - n) * ((z - y) * (z - y)) := by ring
        _ = 4 * ((4 * x - n) * (y * z)) + (4 * x - n) * ((z - y) * (z - y)) := by rw [← hR_yz]
        _ = (4 * x - n) * (4 * (y * z) + (z - y) * (z - y)) := by ring
        _ = (4 * x - n) * ((y + z) * (y + z)) := by rw [hsq]
    · refine ⟨x, y + z, y - z, hx, by omega, hlt, ?_⟩
      have hsub : y - z + z = y := Nat.sub_add_cancel hzy
      have hsq : 4 * (y * z) + (y - z) * (y - z) = (y + z) * (y + z) := by nlinarith
      calc 4 * n * x * (y + z) + (4 * x - n) * ((y - z) * (y - z))
          = 4 * (n * x * (y + z)) + (4 * x - n) * ((y - z) * (y - z)) := by ring
        _ = 4 * ((4 * x - n) * (y * z)) + (4 * x - n) * ((y - z) * (y - z)) := by rw [← hR_yz]
        _ = (4 * x - n) * (4 * (y * z) + (y - z) * (y - z)) := by ring
        _ = (4 * x - n) * ((y + z) * (y + z)) := by rw [hsq]
  · rintro ⟨Z₀, S, Δ, hZ₀, hS, hlt, heq⟩
    exact hasPosSol_of_disc_eq hn_odd hZ₀ hS hlt heq

/-- General `(d, S₀, Δ₀)` discriminant-divisor criterion:
For any odd `n ≥ 1` and `1 ≤ d, S₀`, let `W = d * S₀^2 - n * S₀ - d * Δ₀^2`.
If `d * Δ₀^2 + n * S₀ < d * S₀^2` and `4 * W ∣ n * d * (S₀^2 - Δ₀^2)`, then `HasPosSol n`. -/
theorem hasPosSol_of_S_disc_dvd_four {n d S₀ Δ₀ : ℕ} (hn_odd : n % 2 = 1)
    (hd : 1 ≤ d) (hS₀ : 1 ≤ S₀)
    (hlt_W : d * (Δ₀ * Δ₀) + n * S₀ < d * (S₀ * S₀))
    (hdvd : 4 * (d * (S₀ * S₀) - n * S₀ - d * (Δ₀ * Δ₀)) ∣ n * d * (S₀ * S₀ - Δ₀ * Δ₀)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  set W := d * (S₀ * S₀) - n * S₀ - d * (Δ₀ * Δ₀)
  have hW_pos : 1 ≤ W := by omega
  have hW_eq : W + n * S₀ + d * (Δ₀ * Δ₀) = d * (S₀ * S₀) := by omega
  have hlt_sq : Δ₀ * Δ₀ < S₀ * S₀ := by nlinarith
  have hsub_sq : (S₀ * S₀ - Δ₀ * Δ₀) + Δ₀ * Δ₀ = S₀ * S₀ := Nat.sub_add_cancel (le_of_lt hlt_sq)
  have hd_sub : d * (S₀ * S₀ - Δ₀ * Δ₀) = W + n * S₀ := by nlinarith
  obtain ⟨Z₀, hZ₀_eq⟩ := hdvd
  have hnd_pos : 1 ≤ n * d * (S₀ * S₀ - Δ₀ * Δ₀) :=
    Nat.mul_pos (Nat.mul_pos hn hd) (by omega)
  have hZ₀_pos : 1 ≤ Z₀ := by
    rcases Nat.eq_zero_or_pos Z₀ with rfl | hpos
    · omega
    · exact hpos
  have h4WZ₀ : 4 * W * Z₀ = n * W + n * n * S₀ := by nlinarith
  have hnS₀_pos : 1 ≤ n * n * S₀ := Nat.mul_pos (Nat.mul_pos hn hn) hS₀
  have hlt_4Z₀_mul : n * W < 4 * Z₀ * W := by linarith
  have hlt_4Z₀ : n < 4 * Z₀ := by nlinarith
  have hR_eq : (4 * Z₀ - n) + n = 4 * Z₀ := Nat.sub_add_cancel (le_of_lt hlt_4Z₀)
  refine hasPosSol_of_disc_eq (Z₀ := Z₀) (S := d * S₀) (Δ := d * Δ₀)
    hn_odd hZ₀_pos (Nat.mul_pos hd hS₀) hlt_4Z₀ ?_
  have h1 : (4 * Z₀ - n) * W = n * n * S₀ := by nlinarith
  calc 4 * n * Z₀ * (d * S₀) + (4 * Z₀ - n) * ((d * Δ₀) * (d * Δ₀))
      = d * (4 * Z₀ * (n * S₀) + (4 * Z₀ - n) * (d * (Δ₀ * Δ₀))) := by ring
    _ = d * (((4 * Z₀ - n) + n) * (n * S₀) + (4 * Z₀ - n) * (d * (Δ₀ * Δ₀))) := by rw [hR_eq]
    _ = d * (n * n * S₀ + (4 * Z₀ - n) * (n * S₀ + d * (Δ₀ * Δ₀))) := by ring
    _ = d * ((4 * Z₀ - n) * W + (4 * Z₀ - n) * (n * S₀ + d * (Δ₀ * Δ₀))) := by rw [← h1]
    _ = (4 * Z₀ - n) * (d * (W + n * S₀ + d * (Δ₀ * Δ₀))) := by ring
    _ = (4 * Z₀ - n) * (d * (d * (S₀ * S₀))) := by rw [hW_eq]
    _ = (4 * Z₀ - n) * ((d * S₀) * (d * S₀)) := by ring

/-- Pure `W ∣ n^2 * S₀` discriminant-divisor theorem:
For any odd `n ≥ 1`, `1 ≤ d`, and odd `S₀, Δ₀`, if `d * Δ₀^2 + n * S₀ < d * S₀^2` and
`(d * S₀^2 - n * S₀ - d * Δ₀^2) ∣ n^2 * S₀`, then `HasPosSol n`.
Notice the right-hand side `n^2 * S₀` is completely independent of `d` and `Δ₀`! -/
theorem hasPosSol_of_S_disc_dvd {n d S₀ Δ₀ : ℕ} (hn_odd : n % 2 = 1)
    (hd : 1 ≤ d) (hS₀_odd : S₀ % 2 = 1) (hΔ₀_odd : Δ₀ % 2 = 1)
    (hlt_W : d * (Δ₀ * Δ₀) + n * S₀ < d * (S₀ * S₀))
    (hdvd : (d * (S₀ * S₀) - n * S₀ - d * (Δ₀ * Δ₀)) ∣ n * n * S₀) :
    HasPosSol n := by
  have hS₀ : 1 ≤ S₀ := by omega
  set W := d * (S₀ * S₀) - n * S₀ - d * (Δ₀ * Δ₀)
  have hW_eq : W + n * S₀ + d * (Δ₀ * Δ₀) = d * (S₀ * S₀) := by omega
  have hlt_sq : Δ₀ * Δ₀ < S₀ * S₀ := by nlinarith
  have hsub_sq : (S₀ * S₀ - Δ₀ * Δ₀) + Δ₀ * Δ₀ = S₀ * S₀ := Nat.sub_add_cancel (le_of_lt hlt_sq)
  have hS₀_sq4 : (S₀ * S₀) % 4 = 1 := by
    have : S₀ % 4 = 1 ∨ S₀ % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  have hΔ₀_sq4 : (Δ₀ * Δ₀) % 4 = 1 := by
    have : Δ₀ % 4 = 1 ∨ Δ₀ % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  have hdiff4 : (S₀ * S₀ - Δ₀ * Δ₀) % 4 = 0 := by omega
  have hddiff4 : (d * (S₀ * S₀ - Δ₀ * Δ₀)) % 4 = 0 := by
    rw [Nat.mul_mod, hdiff4]
    omega
  have hd_sub : d * (S₀ * S₀ - Δ₀ * Δ₀) = W + n * S₀ := by nlinarith
  have hWnS₀ : (W + n * S₀) % 4 = 0 := by omega
  obtain ⟨Q, hQ⟩ := hdvd
  have hn2_4 : (n * n) % 4 = 1 := by
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  have hn2S₀_4 : (n * n * S₀) % 4 = S₀ % 4 := by
    rw [Nat.mul_mod, hn2_4]
    omega
  have hWQ4 : ((W % 4) * (Q % 4)) % 4 = S₀ % 4 := by
    rw [← Nat.mul_mod, ← hQ, hn2S₀_4]
  have hnS₀_mod : (n * S₀) % 4 = ((n % 4) * (S₀ % 4)) % 4 := Nat.mul_mod n S₀ 4
  have hQ_mod : (n + Q) % 4 = 0 := by
    have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    have hS4 : S₀ % 4 = 1 ∨ S₀ % 4 = 3 := by omega
    rcases hn4 with hn1 | hn3 <;> rcases hS4 with hs1 | hs3
    · rw [hn1, hs1] at hnS₀_mod
      have hW4 : W % 4 = 3 := by omega
      rw [hW4, hs1] at hWQ4
      omega
    · rw [hn1, hs3] at hnS₀_mod
      have hW4 : W % 4 = 1 := by omega
      rw [hW4, hs3] at hWQ4
      omega
    · rw [hn3, hs1] at hnS₀_mod
      have hW4 : W % 4 = 1 := by omega
      rw [hW4, hs1] at hWQ4
      omega
    · rw [hn3, hs3] at hnS₀_mod
      have hW4 : W % 4 = 3 := by omega
      rw [hW4, hs3] at hWQ4
      omega
  refine hasPosSol_of_S_disc_dvd_four hn_odd hd hS₀ hlt_W ⟨(n + Q) / 4, ?_⟩
  have h4nQ : 4 * ((n + Q) / 4) = n + Q := by omega
  calc n * d * (S₀ * S₀ - Δ₀ * Δ₀)
      = n * (d * (S₀ * S₀ - Δ₀ * Δ₀)) := by ring
    _ = n * (W + n * S₀) := by rw [hd_sub]
    _ = W * n + n * n * S₀ := by ring
    _ = W * n + W * Q := by rw [hQ]
    _ = W * (n + Q) := by ring
    _ = W * (4 * ((n + Q) / 4)) := by rw [h4nQ]
    _ = 4 * W * ((n + Q) / 4) := by ring

/-- Universal `(d, S₀, Δ₀, Q)` discriminant-cofactor theorem:
For any odd `n ≥ 1`, `1 ≤ d, S₀`, and `Δ₀, Q : ℕ`, if
`d * Δ₀^2 + n * S₀ < d * S₀^2`, `(d * S₀^2 - n * S₀ - d * Δ₀^2) * Q = n^2 * S₀`,
and `4 ∣ n + Q`, then `HasPosSol n` (with zero parity assumptions on `d, S₀, Δ₀`!). -/
theorem hasPosSol_of_S_disc_mul_eq {n d S₀ Δ₀ Q : ℕ} (hn_odd : n % 2 = 1)
    (hd : 1 ≤ d) (hS₀ : 1 ≤ S₀)
    (hlt_W : d * (Δ₀ * Δ₀) + n * S₀ < d * (S₀ * S₀))
    (hQ : (d * (S₀ * S₀) - n * S₀ - d * (Δ₀ * Δ₀)) * Q = n * n * S₀)
    (h4 : 4 ∣ n + Q) :
    HasPosSol n := by
  set W := d * (S₀ * S₀) - n * S₀ - d * (Δ₀ * Δ₀)
  have hW_eq : W + n * S₀ + d * (Δ₀ * Δ₀) = d * (S₀ * S₀) := by omega
  have hlt_sq : Δ₀ * Δ₀ < S₀ * S₀ := by nlinarith
  have hsub_sq : (S₀ * S₀ - Δ₀ * Δ₀) + Δ₀ * Δ₀ = S₀ * S₀ := Nat.sub_add_cancel (le_of_lt hlt_sq)
  have hd_sub : d * (S₀ * S₀ - Δ₀ * Δ₀) = W + n * S₀ := by nlinarith
  obtain ⟨Z₀, hZ₀⟩ := h4
  refine hasPosSol_of_S_disc_dvd_four hn_odd hd hS₀ hlt_W ⟨Z₀, ?_⟩
  calc n * d * (S₀ * S₀ - Δ₀ * Δ₀)
      = n * (d * (S₀ * S₀ - Δ₀ * Δ₀)) := by ring
    _ = n * (W + n * S₀) := by rw [hd_sub]
    _ = W * n + n * n * S₀ := by ring
    _ = W * n + W * Q := by rw [← hQ]
    _ = W * (n + Q) := by ring
    _ = W * (4 * Z₀) := by rw [hZ₀]
    _ = 4 * W * Z₀ := by ring

/-- Universal `(d, u₀, v₀, Q)` sum-cofactor theorem:
For any `1 ≤ n, d, u₀, v₀` with `n * (u₀ + v₀) < 4 * d * u₀ * v₀`, if
`(4 * d * u₀ * v₀ - n * (u₀ + v₀)) * Q = n^2 * (u₀ + v₀)` and `4 ∣ n + Q`,
then `HasPosSol n` via denominators `(n + Q) / 4`, `d * u₀`, and `d * v₀`. -/
theorem hasPosSol_of_sum_mul_eq {n d u₀ v₀ Q : ℕ} (hn : 1 ≤ n)
    (hd : 1 ≤ d) (hu₀ : 1 ≤ u₀) (hv₀ : 1 ≤ v₀)
    (hlt : n * (u₀ + v₀) < 4 * d * u₀ * v₀)
    (hQ : (4 * d * u₀ * v₀ - n * (u₀ + v₀)) * Q = n * n * (u₀ + v₀))
    (h4 : 4 ∣ n + Q) :
    HasPosSol n := by
  set W := 4 * d * u₀ * v₀ - n * (u₀ + v₀)
  have hW_eq : W + n * (u₀ + v₀) = 4 * d * u₀ * v₀ := Nat.sub_add_cancel (le_of_lt hlt)
  obtain ⟨Z₀, hZ₀⟩ := h4
  have hZ₀_pos : 1 ≤ Z₀ := by omega
  have h4lin : 4 * (W * Z₀) = 4 * (n * d * u₀ * v₀) := by
    calc 4 * (W * Z₀)
        = W * (4 * Z₀) := by ring
      _ = W * (n + Q) := by rw [← hZ₀]
      _ = n * W + W * Q := by ring
      _ = n * W + n * n * (u₀ + v₀) := by rw [hQ]
      _ = n * (W + n * (u₀ + v₀)) := by ring
      _ = n * (4 * d * u₀ * v₀) := by rw [hW_eq]
      _ = 4 * (n * d * u₀ * v₀) := by ring
  have hWZ₀ : W * Z₀ = n * d * u₀ * v₀ := by omega
  rw [hasPosSol_iff_poly n hn]
  refine ⟨Z₀, d * u₀, d * v₀, hZ₀_pos, Nat.mul_pos hd hu₀, Nat.mul_pos hd hv₀, ?_⟩
  calc 4 * Z₀ * (d * u₀) * (d * v₀)
      = d * (4 * d * u₀ * v₀) * Z₀ := by ring
    _ = d * (W + n * (u₀ + v₀)) * Z₀ := by rw [← hW_eq]
    _ = d * (W * Z₀) + n * Z₀ * d * (u₀ + v₀) := by ring
    _ = d * (n * d * u₀ * v₀) + n * Z₀ * d * (u₀ + v₀) := by rw [hWZ₀]
    _ = n * (Z₀ * (d * u₀) + Z₀ * (d * v₀) + (d * u₀) * (d * v₀)) := by ring

/-- Pure `W ∣ n^2 * (u₀ + v₀)` odd-sum divisor criterion:
For any odd `n ≥ 1` and `1 ≤ d, u₀, v₀` with `u₀ + v₀` odd, if
`n * (u₀ + v₀) < 4 * d * u₀ * v₀` and `(4 * d * u₀ * v₀ - n * (u₀ + v₀)) ∣ n^2 * (u₀ + v₀)`,
then `HasPosSol n`. Notice the dividend `n^2 * (u₀ + v₀)` depends only on the sum `u₀ + v₀`! -/
theorem hasPosSol_of_sum_odd_dvd {n d u₀ v₀ : ℕ} (hn_odd : n % 2 = 1)
    (hd : 1 ≤ d) (hu₀ : 1 ≤ u₀) (hv₀ : 1 ≤ v₀) (hsum_odd : (u₀ + v₀) % 2 = 1)
    (hlt : n * (u₀ + v₀) < 4 * d * u₀ * v₀)
    (hdvd : (4 * d * u₀ * v₀ - n * (u₀ + v₀)) ∣ n * n * (u₀ + v₀)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  set S₀ := u₀ + v₀
  set W := 4 * d * u₀ * v₀ - n * S₀
  have hW_eq : W + n * S₀ = 4 * d * u₀ * v₀ := Nat.sub_add_cancel (le_of_lt hlt)
  have hWnS₀ : (W + n * S₀) % 4 = 0 := by
    have : (4 * (d * u₀ * v₀)) % 4 = 0 := by omega
    have hassoc : 4 * d * u₀ * v₀ = 4 * (d * u₀ * v₀) := by ring
    omega
  obtain ⟨Q, hQ⟩ := hdvd
  have hn2_4 : (n * n) % 4 = 1 := by
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.mul_mod, h]
  have hn2S₀_4 : (n * n * S₀) % 4 = S₀ % 4 := by
    rw [Nat.mul_mod, hn2_4]
    omega
  have hWQ4 : ((W % 4) * (Q % 4)) % 4 = S₀ % 4 := by
    rw [← Nat.mul_mod, ← hQ, hn2S₀_4]
  have hnS₀_mod : (n * S₀) % 4 = ((n % 4) * (S₀ % 4)) % 4 := Nat.mul_mod n S₀ 4
  have hQ_mod : (n + Q) % 4 = 0 := by
    have hn4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
    have hS4 : S₀ % 4 = 1 ∨ S₀ % 4 = 3 := by omega
    rcases hn4 with hn1 | hn3 <;> rcases hS4 with hs1 | hs3
    · rw [hn1, hs1] at hnS₀_mod
      have hW4 : W % 4 = 3 := by omega
      rw [hW4, hs1] at hWQ4
      omega
    · rw [hn1, hs3] at hnS₀_mod
      have hW4 : W % 4 = 1 := by omega
      rw [hW4, hs3] at hWQ4
      omega
    · rw [hn3, hs1] at hnS₀_mod
      have hW4 : W % 4 = 1 := by omega
      rw [hW4, hs1] at hWQ4
      omega
    · rw [hn3, hs3] at hnS₀_mod
      have hW4 : W % 4 = 3 := by omega
      rw [hW4, hs3] at hWQ4
      omega
  exact hasPosSol_of_sum_mul_eq hn hd hu₀ hv₀ hlt hQ.symm ⟨(n + Q) / 4, by omega⟩

/-- Master Divisor-Free Mordell Reduction for Erdős Problem 242:
Combines `hasStrictSol_of_mordell_primes` with the closed-form reductions modulo 9, 11, 16, 17, 23, 36, 72
and the unconditional divisor theorems for `c ∈ {1, 2, 3, 4, 6}` and `s ∈ {3, 7}`.
Not a single prime up to `4.2 × 10^7` survives these hypotheses. -/
theorem hasStrictSol_of_divisor_free_mordell_primes
    (h_df : ∀ p : ℕ, Nat.Prime p →
      (p % 120 = 1 ∨ p % 120 = 49) →
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
      (p % 120 = 49 → ¬(p % 11 = 2 ∨ p % 11 = 6)) →
      ¬((p % 9 = 7 ∧ p % 11 = 2) ∨ (p % 9 = 4 ∧ p % 11 = 6)) →
      ¬(p % 36 = 25 ∧ (p % 11 = 2 ∨ p % 11 = 6)) →
      ¬(p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 8 ∨ p % 13 = 11) →
      ¬((p % 7 = 1 ∧ (p % 17 = 3 ∨ p % 17 = 6 ∨ p % 17 = 11 ∨ p % 17 = 14)) ∨
        (p % 7 = 2 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 11 ∨ p % 17 = 12)) ∨
        (p % 7 = 4 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 10 ∨ p % 17 = 14))) →
      ¬(p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18) →
      (p % 120 = 1 → ¬(p % 19 = 8 ∨ p % 19 = 12)) →
      (p % 120 = 49 → ¬(p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 10 ∨ p % 19 = 13)) →
      (p % 28 = 9 → ¬(p % 19 = 8 ∨ p % 19 = 10 ∨ p % 19 = 12 ∨ p % 19 = 13)) →
      (p % 140 = 121 → ¬(p % 19 = 2 ∨ p % 19 = 3)) →
      (p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨
       p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 16 ∨ p % 23 = 18) →
      ¬(p % 16 = 9 ∧ (p % 23 = 5 ∨ p % 23 = 14)) →
      ¬(p % 72 = 49 ∧ (p % 23 = 5 ∨ p % 23 = 14)) →
      ¬(p % 31 = 15 ∨ p % 31 = 23 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30) →
      (p % 120 = 49 → ¬(p % 31 = 3 ∨ p % 31 = 6 ∨ p % 31 = 11 ∨ p % 31 = 12 ∨ p % 31 = 13 ∨
                        p % 31 = 15 ∨ p % 31 = 17 ∨ p % 31 = 21 ∨ p % 31 = 22 ∨ p % 31 = 23 ∨
                        p % 31 = 24 ∨ p % 31 = 26 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30)) →
      (∀ d : ℕ, (d ∣ p + 1 ∨ d ∣ p + 4 ∨ d ∣ 4 * p + 1) → d % 4 ≠ 3) →
      (∀ d : ℕ, (d ∣ (p + 3) / 4 ∨ d ∣ (3 * p + 1) / 4) → d % 3 ≠ 2) →
      (∀ d : ℕ, (d ∣ (p + 7) / 8 ∨ d ∣ (7 * p + 1) / 8) → ¬(d % 7 = 3 ∨ d % 7 = 5 ∨ d % 7 = 6)) →
      (∀ d : ℕ, (d ∣ p + 2 ∨ d ∣ 2 * p + 1 ∨ d ∣ p + 8 ∨ d ∣ 8 * p + 1 ∨
                 d ∣ p + 16 ∨ d ∣ 16 * p + 1) → d % 8 ≠ 7) →
      (∀ d : ℕ, (d ∣ p + 3 ∨ d ∣ 3 * p + 1 ∨ d ∣ p + 12 ∨ d ∣ 12 * p + 1 ∨
                 d ∣ p + 36 ∨ d ∣ 36 * p + 1) → d % 12 ≠ 11) →
      (∀ d : ℕ, (d ∣ p + 32 ∨ d ∣ 32 * p + 1 ∨ d ∣ p + 64 ∨ d ∣ 64 * p + 1) → d % 16 ≠ 15) →
      (p % 16 = 9 → ∀ d : ℕ, (d ∣ p + 32 ∨ d ∣ p + 64) → d % 8 ≠ 7) →
      (∀ d : ℕ, (d ∣ p + 6 ∨ d ∣ 6 * p + 1 ∨ d ∣ 2 * p + 3 ∨ d ∣ 3 * p + 2 ∨
                 d ∣ p + 24 ∨ d ∣ 24 * p + 1 ∨ d ∣ p + 48 ∨ d ∣ 48 * p + 1 ∨
                 d ∣ p + 72 ∨ d ∣ 72 * p + 1 ∨ d ∣ p + 144 ∨ d ∣ 144 * p + 1) → d % 24 ≠ 23) →
      HasPosSol p) :
    ∀ n : ℕ, 2 < n → HasStrictSol n := by
  apply hasStrictSol_of_mordell_primes
  intro p hp hm120 hm7 hm11 h11_49 h13 h19_gen h19_1 h19_49 h19_28 h19_140 hm23 h31_8 h31_40
  have hp_pos : 1 ≤ p := hp.pos
  have hp4 : p % 4 = 1 := by
    clear h_df hm7 hm11 h11_49 h13 h19_gen h19_1 h19_49 h19_28 h19_140 hm23 h31_8 h31_40
    omega
  have hp8 : p % 8 = 1 := by
    clear h_df hm7 hm11 h11_49 h13 h19_gen h19_1 h19_49 h19_28 h19_140 hm23 h31_8 h31_40
    omega
  by_cases h11_9 : (p % 9 = 7 ∧ p % 11 = 2) ∨ (p % 9 = 4 ∧ p % 11 = 6)
  · exact hasPosSol_of_mod_eleven_of_mod_9 hp_pos h11_9
  by_cases h11_36 : p % 36 = 25 ∧ (p % 11 = 2 ∨ p % 11 = 6)
  · exact hasPosSol_of_mod_eleven_of_mod_36 hp_pos h11_36.1 h11_36.2
  by_cases h17_7 : (p % 7 = 1 ∧ (p % 17 = 3 ∨ p % 17 = 6 ∨ p % 17 = 11 ∨ p % 17 = 14)) ∨
                   (p % 7 = 2 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 11 ∨ p % 17 = 12)) ∨
                   (p % 7 = 4 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 10 ∨ p % 17 = 14))
  · exact hasPosSol_of_mod_seventeen_of_mod_7 hp_pos h17_7
  by_cases h23_16 : p % 16 = 9 ∧ (p % 23 = 5 ∨ p % 23 = 14)
  · exact hasPosSol_of_mod_twenty_three_of_mod_16 hp_pos h23_16.1 h23_16.2
  by_cases h23_72 : p % 72 = 49 ∧ (p % 23 = 5 ∨ p % 23 = 14)
  · exact hasPosSol_of_mod_twenty_three_of_mod_72 hp_pos h23_72.1 h23_72.2
  by_cases hc1 : ∃ d : ℕ, (d ∣ p + 1 ∨ d ∣ p + 4 ∨ d ∣ 4 * p + 1) ∧ d % 4 = 3
  · obtain ⟨d, hd, hmod⟩ := hc1
    exact hasPosSol_of_dvd_c_one hp_pos hd hmod
  by_cases hs3 : ∃ d : ℕ, (d ∣ (p + 3) / 4 ∨ d ∣ (3 * p + 1) / 4) ∧ d % 3 = 2
  · obtain ⟨d, hd, hmod⟩ := hs3
    exact hasPosSol_of_dvd_three_qnr hp4 hmod hd
  by_cases hs7 : ∃ d : ℕ, (d ∣ (p + 7) / 8 ∨ d ∣ (7 * p + 1) / 8) ∧ (d % 7 = 3 ∨ d % 7 = 5 ∨ d % 7 = 6)
  · obtain ⟨d, hd, hmod⟩ := hs7
    exact hasPosSol_of_dvd_seven_qnr hp8 hmod hd
  by_cases hc2 : ∃ d : ℕ, (d ∣ p + 2 ∨ d ∣ 2 * p + 1 ∨ d ∣ p + 8 ∨ d ∣ 8 * p + 1 ∨
                            d ∣ p + 16 ∨ d ∣ 16 * p + 1) ∧ d % 8 = 7
  · obtain ⟨d, hd, hmod⟩ := hc2
    exact hasPosSol_of_dvd_c_two hp_pos hd hmod
  by_cases hc3 : ∃ d : ℕ, (d ∣ p + 3 ∨ d ∣ 3 * p + 1 ∨ d ∣ p + 12 ∨ d ∣ 12 * p + 1 ∨
                            d ∣ p + 36 ∨ d ∣ 36 * p + 1) ∧ d % 12 = 11
  · obtain ⟨d, hd, hmod⟩ := hc3
    exact hasPosSol_of_dvd_c_three hp_pos hd hmod
  by_cases hc4 : ∃ d : ℕ, (d ∣ p + 32 ∨ d ∣ 32 * p + 1 ∨ d ∣ p + 64 ∨ d ∣ 64 * p + 1) ∧ d % 16 = 15
  · obtain ⟨d, hd, hmod⟩ := hc4
    exact hasPosSol_of_dvd_c_four hp_pos hd hmod
  by_cases hc4_9 : p % 16 = 9 ∧ ∃ d : ℕ, (d ∣ p + 32 ∨ d ∣ p + 64) ∧ d % 8 = 7
  · obtain ⟨hp16, d, hd, hmod⟩ := hc4_9
    exact hasPosSol_of_dvd_c_four_of_mod_16_eq_9 hp16 hd hmod
  by_cases hc6 : ∃ d : ℕ, (d ∣ p + 6 ∨ d ∣ 6 * p + 1 ∨ d ∣ 2 * p + 3 ∨ d ∣ 3 * p + 2 ∨
                            d ∣ p + 24 ∨ d ∣ 24 * p + 1 ∨ d ∣ p + 48 ∨ d ∣ 48 * p + 1 ∨
                            d ∣ p + 72 ∨ d ∣ 72 * p + 1 ∨ d ∣ p + 144 ∨ d ∣ 144 * p + 1) ∧ d % 24 = 23
  · obtain ⟨d, hd, hmod⟩ := hc6
    exact hasPosSol_of_dvd_c_six hp_pos hd hmod
  exact h_df p hp hm120 hm7 hm11 h11_49 h11_9 h11_36 h13 h17_7 h19_gen h19_1 h19_49 h19_28 h19_140
    hm23 h23_16 h23_72 h31_8 h31_40
    (fun d hd hmod => hc1 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hs3 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hs7 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hc2 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hc3 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hc4 ⟨d, hd, hmod⟩)
    (fun hp16 d hd hmod => hc4_9 ⟨hp16, d, hd, hmod⟩)
    (fun d hd hmod => hc6 ⟨d, hd, hmod⟩)

/-- Pure `(k, t)` quadratic-shift divisor theorem (`(k * (n + k) - t^2) ∣ n^2 * (n + k)`):
For any odd `n ≥ 1`, even `k`, and odd `t`, if `t^2 < k * (n + k)` and
`(k * (n + k) - t^2) ∣ n^2 * (n + k)`, then `HasPosSol n`
(via denominators `(n + Q) / 4`, `(n + k - t) / 2`, and `(n + k + t) / 2`). -/
theorem hasPosSol_of_add_k_sub_sq_dvd {n k t : ℕ} (hn_odd : n % 2 = 1)
    (hk_even : k % 2 = 0) (ht_odd : t % 2 = 1)
    (hlt : t * t < k * (n + k))
    (hdvd : (k * (n + k) - t * t) ∣ n * n * (n + k)) :
    HasPosSol n := by
  have hS₀_odd : (n + k) % 2 = 1 := by omega
  have hid : 1 * ((n + k) * (n + k)) - n * (n + k) - 1 * (t * t) = k * (n + k) - t * t := by
    have : 1 * ((n + k) * (n + k)) - n * (n + k) = k * (n + k) := by
      have hring : 1 * ((n + k) * (n + k)) = k * (n + k) + n * (n + k) := by ring
      omega
    omega
  refine hasPosSol_of_S_disc_dvd (d := 1) (S₀ := n + k) (Δ₀ := t)
    hn_odd le_rfl hS₀_odd ht_odd (by nlinarith) ?_
  rw [hid]
  exact hdvd

/-- Triple square-shift theorem for divisors `U ∣ n + k` (with `k` even):
For any odd `n ≥ 1`, even `k`, `1 ≤ U` with `U ∣ n + k`, and `t : ℕ`,
if `k * (n + k) = t^2 + U`, `t^2 + n * U`, or `t^2 + n^2 * U`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_k_eq_sq_triple {n k U t : ℕ} (hn_odd : n % 2 = 1)
    (hk_even : k % 2 = 0) (hU_pos : 1 ≤ U) (hU_dvd : U ∣ n + k)
    (heq : k * (n + k) = t * t + U ∨
           k * (n + k) = t * t + n * U ∨
           k * (n + k) = t * t + n * n * U) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  obtain ⟨m, hm⟩ := hU_dvd
  have hnk_odd : (n + k) % 2 = 1 := by omega
  have hUm_odd : (U * m) % 2 = 1 := by omega
  have hmul_Um : (U * m) % 2 = ((U % 2) * (m % 2)) % 2 := Nat.mul_mod U m 2
  have hU_odd : U % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one U with hU0 | hU1
    · rw [hU0] at hmul_Um; omega
    · exact hU1
  have hknk_even : (k * (n + k)) % 2 = 0 := by
    rw [Nat.mul_mod, hk_even]
    omega
  have ht2_mod : (t * t) % 2 = t % 2 := by
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [Nat.mul_mod, h]
  rcases heq with h0 | h1 | h2
  · have ht2_odd : (t * t) % 2 = 1 := by omega
    have ht_odd : t % 2 = 1 := by omega
    refine hasPosSol_of_add_k_sub_sq_dvd hn_odd hk_even ht_odd (by omega) ?_
    rw [show k * (n + k) - t * t = U by omega]
    exact ⟨n * n * m, by rw [hm]; ring⟩
  · have hnU_odd : (n * U) % 2 = 1 := by
      rw [Nat.mul_mod, hn_odd, hU_odd]
    have ht2_odd : (t * t) % 2 = 1 := by omega
    have ht_odd : t % 2 = 1 := by omega
    have hnU_pos : 1 ≤ n * U := Nat.mul_pos hn hU_pos
    refine hasPosSol_of_add_k_sub_sq_dvd hn_odd hk_even ht_odd (by omega) ?_
    rw [show k * (n + k) - t * t = n * U by omega]
    exact ⟨n * m, by rw [hm]; ring⟩
  · have hn2U_odd : (n * n * U) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.mul_mod n n 2, hn_odd, hU_odd]
    have ht2_odd : (t * t) % 2 = 1 := by omega
    have ht_odd : t % 2 = 1 := by omega
    have hn2U_pos : 1 ≤ n * n * U := Nat.mul_pos (Nat.mul_pos hn hn) hU_pos
    refine hasPosSol_of_add_k_sub_sq_dvd hn_odd hk_even ht_odd (by omega) ?_
    rw [show k * (n + k) - t * t = n * n * U by omega]
    exact ⟨m, by rw [hm]; ring⟩

/-- Coprimality-free `(a + b) * n` divisor theorem (`d ∣ (a + b) * n` with `4 * c ∣ n + d`):
For any `1 ≤ n, a, b` and `c = a * a' = b * b'`, if `d ∣ (a + b) * n` and `4 * c ∣ n + d`,
then `HasPosSol n` via denominators `c * m`, `a' * m * K`, and `b' * m * K`
(where `n + d = 4 * c * m` and `(a + b) * n = d * K`), with zero coprimality or parity hypotheses. -/
theorem hasPosSol_of_dvd_add_mul_n_add_n {n c a a' b b' d : ℕ} (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hca : c = a * a') (hcb : c = b * b')
    (hd_dvd : d ∣ (a + b) * n) (hd_mod : 4 * c ∣ n + d) :
    HasPosSol n := by
  obtain ⟨K, hK⟩ := hd_dvd
  obtain ⟨m, hm⟩ := hd_mod
  have habn_pos : 1 ≤ (a + b) * n := Nat.mul_pos (by omega) hn
  have hK_pos : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | hpos
    · omega
    · exact hpos
  have h4cm_pos : 1 ≤ 4 * c * m := by omega
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · omega
    · exact hpos
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · omega
    · exact hpos
  have ha'_pos : 1 ≤ a' := by
    rcases Nat.eq_zero_or_pos a' with rfl | hpos
    · omega
    · exact hpos
  have hb'_pos : 1 ≤ b' := by
    rcases Nat.eq_zero_or_pos b' with rfl | hpos
    · omega
    · exact hpos
  rw [hasPosSol_iff_poly n hn]
  refine ⟨c * m, a' * m * K, b' * m * K,
    Nat.mul_pos hc_pos hm_pos,
    Nat.mul_pos (Nat.mul_pos ha'_pos hm_pos) hK_pos,
    Nat.mul_pos (Nat.mul_pos hb'_pos hm_pos) hK_pos, ?_⟩
  calc 4 * (c * m) * (a' * m * K) * (b' * m * K)
      = (4 * c * m) * (a' * b' * m * m * K * K) := by ring
    _ = (n + d) * (a' * b' * m * m * K * K) := by rw [← hm]
    _ = n * (a' * b' * m * m * K * K) + (d * K) * (a' * b' * m * m * K) := by ring
    _ = n * (a' * b' * m * m * K * K) + ((a + b) * n) * (a' * b' * m * m * K) := by rw [← hK]
    _ = n * ((b * b') * m * (a' * m * K) + (a * a') * m * (b' * m * K) + (a' * m * K) * (b' * m * K)) := by ring
    _ = n * ((c * m) * (a' * m * K) + (c * m) * (b' * m * K) + (a' * m * K) * (b' * m * K)) := by rw [← hca, ← hcb]

/-- Master Coprimality-Free `(c, a, b, d)` Divisor Theorem:
For any `1 ≤ n, a, b` and `c = a * a' = b * b'`, if `4 * c ∣ n + d` and
`d ∣ a * n + b ∨ d ∣ b * n + a ∨ d ∣ (a + b) * n ∨ d ∣ a + b`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_ab_master {n c a a' b b' d : ℕ} (hn : 1 ≤ n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hca : c = a * a') (hcb : c = b * b')
    (hd_mod : 4 * c ∣ n + d)
    (hd_dvd : d ∣ a * n + b ∨ d ∣ b * n + a ∨ d ∣ (a + b) * n ∨ d ∣ a + b) :
    HasPosSol n := by
  rcases hd_dvd with h1 | h2 | h3 | h4
  · exact hasPosSol_of_dvd_a_mul_add_b_add_n hn ha hb hca hcb h1 hd_mod
  · exact hasPosSol_of_dvd_a_mul_add_b_add_n hn hb ha hcb hca h2 hd_mod
  · exact hasPosSol_of_dvd_add_mul_n_add_n hn ha hb hca hcb h3 hd_mod
  · obtain ⟨k, hk⟩ := h4
    exact hasPosSol_of_dvd_add_mul_n_add_n hn ha hb hca hcb ⟨k * n, by rw [hk]; ring⟩ hd_mod

/-- Universal `(x, d₀)` linear-shift divisor theorem (`(4 * x - n) ∣ x + d₀` for `d₀ ∣ x^2`):
For any `1 ≤ n, x` with `n < 4 * x` and `d₀ ∣ x * x`, if `(4 * x - n) ∣ x + d₀`,
then `HasPosSol n` via denominators `x`, `(x^2 / d₀) * (4 * k - 1) - x`, and `n * k`
(where `k = (x + d₀) / (4 * x - n)`), with zero parity or congruence hypotheses on `n`. -/
theorem hasPosSol_of_four_mul_sub_dvd_add {n x d₀ : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x)
    (hlt : n < 4 * x) (hd₀ : d₀ ∣ x * x) (hdvd : (4 * x - n) ∣ x + d₀) :
    HasPosSol n := by
  obtain ⟨B, hB⟩ := hd₀
  obtain ⟨k, hk⟩ := hdvd
  have hxx_pos : 1 ≤ x * x := Nat.mul_pos hx hx
  have hd₀_pos : 1 ≤ d₀ := by
    rcases Nat.eq_zero_or_pos d₀ with rfl | hpos
    · omega
    · exact hpos
  have hB_pos : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | hpos
    · omega
    · exact hpos
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · omega
    · exact hpos
  have h4x_sub : 4 * x - n + n = 4 * x := Nat.sub_add_cancel (le_of_lt hlt)
  have h4k_sub : 4 * k - 1 + 1 = 4 * k := by omega
  have hxd₀ : d₀ + n * k = x * (4 * k - 1) := by
    have : x + d₀ + n * k = 4 * x * k := by
      calc x + d₀ + n * k
          = (4 * x - n) * k + n * k := by rw [hk]
        _ = (4 * x - n + n) * k := by ring
        _ = 4 * x * k := by rw [h4x_sub]
    nlinarith
  have hxy_prod : x * x + B * n * k = x * (B * (4 * k - 1)) := by
    calc x * x + B * n * k
        = d₀ * B + B * (n * k) := by rw [hB]; ring
      _ = B * (d₀ + n * k) := by ring
      _ = B * (x * (4 * k - 1)) := by rw [hxd₀]
      _ = x * (B * (4 * k - 1)) := by ring
  have hBnk_pos : 1 ≤ B * n * k := Nat.mul_pos (Nat.mul_pos hB_pos hn) hk_pos
  have hlt_y : x < B * (4 * k - 1) := by nlinarith
  set y := B * (4 * k - 1) - x
  have hy_pos : 1 ≤ y := by omega
  have hxy_sum : x + y = B * (4 * k - 1) := by omega
  have hxy_eq : x * y = B * n * k := by nlinarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, y, n * k, hx, hy_pos, Nat.mul_pos hn hk_pos, ?_⟩
  calc 4 * x * y * (n * k)
      = 4 * k * (x * y) * n := by ring
    _ = (4 * k - 1 + 1) * (B * n * k) * n := by rw [h4k_sub, hxy_eq]
    _ = n * (B * n * k + B * (4 * k - 1) * (n * k)) := by ring
    _ = n * (x * y + (x + y) * (n * k)) := by rw [← hxy_eq, ← hxy_sum]
    _ = n * (x * y + x * (n * k) + y * (n * k)) := by ring

/-- Universal `(x, d₀)` unit-shift divisor theorem (`(4 * x - n) ∣ 4 * d₀ + 1` for `d₀ ∣ x^2`):
For any `n ≡ 1 (mod 4)`, `1 ≤ x` with `n < 4 * x`, and `d₀ ∣ x * x`,
if `(4 * x - n) ∣ 4 * d₀ + 1`, then `HasPosSol n` via denominators `x`,
`(x^2 / d₀) * s - x`, and `n * ((n * s + 1) / 4)` (where `s = (4 * d₀ + 1) / (4 * x - n)`). -/
theorem hasPosSol_of_four_mul_sub_dvd_four_mul_add_one {n x d₀ : ℕ} (hn4 : n % 4 = 1)
    (hlt : n < 4 * x) (hd₀ : d₀ ∣ x * x) (hdvd : (4 * x - n) ∣ 4 * d₀ + 1) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hx : 1 ≤ x := by omega
  obtain ⟨B, hB⟩ := hd₀
  obtain ⟨s, hs⟩ := hdvd
  have hxx_pos : 1 ≤ x * x := Nat.mul_pos hx hx
  have hd₀_pos : 1 ≤ d₀ := by
    rcases Nat.eq_zero_or_pos d₀ with rfl | hpos
    · omega
    · exact hpos
  have hB_pos : 1 ≤ B := by
    rcases Nat.eq_zero_or_pos B with rfl | hpos
    · omega
    · exact hpos
  have h4x_sub : 4 * x - n + n = 4 * x := Nat.sub_add_cancel (le_of_lt hlt)
  have hr4 : (4 * x - n) % 4 = 3 := by omega
  have hrs_mod : ((4 * x - n) * s) % 4 = (((4 * x - n) % 4) * (s % 4)) % 4 := Nat.mul_mod (4 * x - n) s 4
  have hs4 : s % 4 = 3 := by
    rw [← hs, hr4] at hrs_mod
    omega
  have hns_mod : (n * s + 1) % 4 = 0 := by
    have : (n * s) % 4 = ((n % 4) * (s % 4)) % 4 := Nat.mul_mod n s 4
    rw [hn4, hs4] at this
    omega
  set k := (n * s + 1) / 4
  have h4k : 4 * k = n * s + 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hd₀k : d₀ + k = x * s := by
    have : 4 * (d₀ + k) = 4 * (x * s) := by
      calc 4 * (d₀ + k)
          = 4 * d₀ + 4 * k := by ring
        _ = 4 * d₀ + (n * s + 1) := by rw [h4k]
        _ = (4 * d₀ + 1) + n * s := by ring
        _ = (4 * x - n) * s + n * s := by rw [hs]
        _ = (4 * x - n + n) * s := by ring
        _ = 4 * x * s := by rw [h4x_sub]
        _ = 4 * (x * s) := by ring
    omega
  have hxy_prod : x * x + B * k = x * (B * s) := by
    calc x * x + B * k
        = d₀ * B + B * k := by rw [hB]
      _ = B * (d₀ + k) := by ring
      _ = B * (x * s) := by rw [hd₀k]
      _ = x * (B * s) := by ring
  have hBk_pos : 1 ≤ B * k := Nat.mul_pos hB_pos hk_pos
  have hlt_y : x < B * s := by nlinarith
  set y := B * s - x
  have hy_pos : 1 ≤ y := by omega
  have hxy_sum : x + y = B * s := by omega
  have hxy_eq : x * y = B * k := by nlinarith
  rw [hasPosSol_iff_poly n hn]
  refine ⟨x, y, n * k, hx, hy_pos, Nat.mul_pos hn hk_pos, ?_⟩
  calc 4 * x * y * (n * k)
      = (4 * k) * (x * y) * n := by ring
    _ = (n * s + 1) * (B * k) * n := by rw [h4k, hxy_eq]
    _ = n * (B * k + (B * s) * (n * k)) := by ring
    _ = n * (x * y + (x + y) * (n * k)) := by rw [← hxy_eq, ← hxy_sum]
    _ = n * (x * y + x * (n * k) + y * (n * k)) := by ring

/-- Master `(x, d₀)` Divisor Theorem for `n ≡ 1 (mod 4)`:
For any `n ≡ 1 (mod 4)`, `1 ≤ x` with `n < 4 * x`, and `d₀ ∣ x * x`, if
`(4 * x - n) ∣ 4 * d₀ + 1 ∨ (4 * x - n) ∣ x + d₀ ∨ (4 * x - n) ∣ 4 * d₀ + n`,
then `HasPosSol n`. -/
theorem hasPosSol_of_four_mul_sub_dvd_master {n x d₀ : ℕ} (hn4 : n % 4 = 1)
    (hlt : n < 4 * x) (hd₀ : d₀ ∣ x * x)
    (hdvd : (4 * x - n) ∣ 4 * d₀ + 1 ∨ (4 * x - n) ∣ x + d₀ ∨ (4 * x - n) ∣ 4 * d₀ + n) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hx : 1 ≤ x := by omega
  rcases hdvd with h1 | h2 | h3
  · exact hasPosSol_of_four_mul_sub_dvd_four_mul_add_one hn4 hlt hd₀ h1
  · exact hasPosSol_of_four_mul_sub_dvd_add hn hx hlt hd₀ h2
  · obtain ⟨s, hs⟩ := h3
    have h4x_sub : 4 * x - n + n = 4 * x := Nat.sub_add_cancel (le_of_lt hlt)
    have hr4 : (4 * x - n) % 4 = 3 := by omega
    have hrs_mod : ((4 * x - n) * s) % 4 = (((4 * x - n) % 4) * (s % 4)) % 4 := Nat.mul_mod (4 * x - n) s 4
    have hs4 : s % 4 = 3 := by
      rw [← hs, hr4] at hrs_mod
      omega
    set k := (s + 1) / 4
    have h4k : 4 * k = s + 1 := by omega
    have h4xd₀ : 4 * (x + d₀) = 4 * ((4 * x - n) * k) := by
      calc 4 * (x + d₀)
          = (4 * d₀ + n) + (4 * x - n) := by omega
        _ = (4 * x - n) * s + (4 * x - n) := by rw [hs]
        _ = (4 * x - n) * (s + 1) := by ring
        _ = (4 * x - n) * (4 * k) := by rw [← h4k]
        _ = 4 * ((4 * x - n) * k) := by ring
    exact hasPosSol_of_four_mul_sub_dvd_add hn hx hlt hd₀ ⟨k, by omega⟩

/-- For any prime `p > 3`, if `HasPosSol p`, then up to permuting the three denominators `(x, y, z)`,
one denominator is divisible by `p` (written `p * k`) and another (`x`) is not divisible by `p`,
yielding `(4 * k - 1) * x * y = p * k * (x + y)` with `¬(p ∣ x)`. -/
theorem exists_mul_four_k_sub_one_of_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p)
    (hsol : HasPosSol p) :
    ∃ x y k : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ k ∧ ¬(p ∣ x) ∧ (4 * k - 1) * x * y = p * k * (x + y) := by
  have hp_pos : 1 ≤ p := hp.pos
  obtain ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, heq⟩ := (hasPosSol_iff_poly p hp_pos).mp hsol
  have hdvd_prod : p ∣ 4 * x₁ * y₁ * z₁ := ⟨x₁ * y₁ + x₁ * z₁ + y₁ * z₁, heq⟩
  have hp_not_dvd_4 : ¬(p ∣ 4) := by
    intro h4
    have hle := Nat.le_of_dvd (by decide) h4
    have hp4_ne : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  have hp_dvd : p ∣ x₁ ∨ p ∣ y₁ ∨ p ∣ z₁ := by
    rcases hp.dvd_mul.mp hdvd_prod with h1 | hz
    · rcases hp.dvd_mul.mp h1 with h2 | hy
      · rcases hp.dvd_mul.mp h2 with h4 | hx
        · exact False.elim (hp_not_dvd_4 h4)
        · exact Or.inl hx
      · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hz)
  have hp_not_all : ¬(p ∣ x₁ ∧ p ∣ y₁ ∧ p ∣ z₁) := by
    rintro ⟨⟨x₀, rfl⟩, ⟨y₀, rfl⟩, ⟨z₀, rfl⟩⟩
    have hx₀ : 1 ≤ x₀ := by nlinarith
    have hy₀ : 1 ≤ y₀ := by nlinarith
    have hz₀ : 1 ≤ z₀ := by nlinarith
    have h1 : x₀ * y₀ * 1 ≤ x₀ * y₀ * z₀ := Nat.mul_le_mul_left (x₀ * y₀) hz₀
    have h2 : x₀ * z₀ * 1 ≤ x₀ * z₀ * y₀ := Nat.mul_le_mul_left (x₀ * z₀) hy₀
    have h3 : y₀ * z₀ * 1 ≤ y₀ * z₀ * x₀ := Nat.mul_le_mul_left (y₀ * z₀) hx₀
    have heq0 : (p * p * p) * (4 * (x₀ * y₀ * z₀)) = (p * p * p) * (x₀ * y₀ + x₀ * z₀ + y₀ * z₀) := by
      linear_combination heq
    have hppp_pos : 1 ≤ p * p * p := Nat.mul_pos (Nat.mul_pos hp_pos hp_pos) hp_pos
    have heq1 : 4 * (x₀ * y₀ * z₀) = x₀ * y₀ + x₀ * z₀ + y₀ * z₀ := by nlinarith
    have hxyz_pos : 1 ≤ x₀ * y₀ * z₀ := Nat.mul_pos (Nat.mul_pos hx₀ hy₀) hz₀
    linarith
  have hperm : ∃ u v w : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ 1 ≤ w ∧ ¬(p ∣ u) ∧ (p ∣ w) ∧
      4 * u * v * w = p * (u * v + u * w + v * w) := by
    by_cases hpx : p ∣ x₁ <;> by_cases hpy : p ∣ y₁ <;> by_cases hpz : p ∣ z₁
    · exfalso; exact hp_not_all ⟨hpx, hpy, hpz⟩
    · exact ⟨z₁, y₁, x₁, hz₁, hy₁, hx₁, hpz, hpx, by linarith [heq]⟩
    · exact ⟨y₁, z₁, x₁, hy₁, hz₁, hx₁, hpy, hpx, by linarith [heq]⟩
    · exact ⟨y₁, z₁, x₁, hy₁, hz₁, hx₁, hpy, hpx, by linarith [heq]⟩
    · exact ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hpx, hpz, by linarith [heq]⟩
    · exact ⟨x₁, z₁, y₁, hx₁, hz₁, hy₁, hpx, hpy, by linarith [heq]⟩
    · exact ⟨x₁, y₁, z₁, hx₁, hy₁, hz₁, hpx, hpz, by linarith [heq]⟩
    · exfalso; rcases hp_dvd with h | h | h <;> contradiction
  obtain ⟨x, y, w, hx, hy, hw, hpx, ⟨k, rfl⟩, heqw⟩ := hperm
  have hk : 1 ≤ k := by nlinarith
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have heq_p : p * ((4 * k - 1) * x * y + x * y) = p * (p * k * (x + y) + x * y) := by
    calc p * ((4 * k - 1) * x * y + x * y)
        = p * ((4 * k - 1 + 1) * x * y) := by ring
      _ = 4 * x * y * (p * k) := by rw [h4k]; ring
      _ = p * (x * y + x * (p * k) + y * (p * k)) := heqw
      _ = p * (p * k * (x + y) + x * y) := by ring
  exact ⟨x, y, k, hx, hy, hk, hpx, by nlinarith⟩

/-- Forward `(x, d₀)` extraction for any prime `p > 3`:
If `HasPosSol p`, then there exist `x, d₀ : ℕ` with `p < 4 * x`, `¬(p ∣ 4 * x - p)`, and `d₀ ∣ x * x`
such that `(4 * x - p) ∣ 4 * d₀ + 1` or `(4 * x - p) ∣ x + d₀`. -/
theorem exists_four_mul_sub_dvd_of_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p)
    (hsol : HasPosSol p) :
    ∃ x d₀ : ℕ, p < 4 * x ∧ ¬(p ∣ 4 * x - p) ∧ d₀ ∣ x * x ∧
      ((4 * x - p) ∣ 4 * d₀ + 1 ∨ (4 * x - p) ∣ x + d₀) := by
  have hp_pos : 1 ≤ p := hp.pos
  obtain ⟨x, y, k, hx, hy, hk, hpx, heq⟩ := exists_mul_four_k_sub_one_of_prime hp hp3 hsol
  have h4k : 4 * k - 1 + 1 = 4 * k := by omega
  have hky_pos : 1 ≤ k * y := Nat.mul_pos hk hy
  have hpkx_pos : 1 ≤ p * k * x := Nat.mul_pos (Nat.mul_pos hp_pos hk) hx
  have hxy_pos : 1 ≤ x * y := Nat.mul_pos hx hy
  have hlin_4x : p * (k * y) + p * k * x + x * y = 4 * x * (k * y) := by
    calc p * (k * y) + p * k * x + x * y
        = p * k * (x + y) + x * y := by ring
      _ = (4 * k - 1) * x * y + x * y := by rw [← heq]
      _ = (4 * k - 1 + 1) * x * y := by ring
      _ = 4 * x * (k * y) := by rw [h4k]; ring
  have hlt_4x : p < 4 * x := by nlinarith
  have h4x_sub : 4 * x - p + p = 4 * x := Nat.sub_add_cancel (le_of_lt hlt_4x)
  have hlin_rk : (4 * x - p) * k * y = x * y + p * k * x := by
    have : (4 * x - p) * k * y + p * (k * y) = 4 * x * (k * y) := by
      calc (4 * x - p) * k * y + p * (k * y)
          = (4 * x - p + p) * (k * y) := by ring
        _ = 4 * x * (k * y) := by rw [h4x_sub]
    omega
  have hlt_rk : x < (4 * x - p) * k := by nlinarith
  set U := (4 * x - p) * k - x
  have hU_pos : 1 ≤ U := by omega
  have hU_eq : (4 * x - p) * k = x + U := by omega
  have hUy : U * y = p * k * x := by
    have : (x + U) * y = x * y + p * k * x := by rw [← hU_eq, hlin_rk]
    nlinarith
  have hU_px2 : U * ((4 * x - p) * y) = U * (p * x) + p * (x * x) := by
    calc U * ((4 * x - p) * y)
        = (4 * x - p) * (U * y) := by ring
      _ = (4 * x - p) * (p * k * x) := by rw [hUy]
      _ = p * x * ((4 * x - p) * k) := by ring
      _ = p * x * (x + U) := by rw [hU_eq]
      _ = U * (p * x) + p * (x * x) := by ring
  have hlt_ry : p * x < (4 * x - p) * y := by
    have : 1 ≤ p * (x * x) := Nat.mul_pos hp_pos (Nat.mul_pos hx hx)
    nlinarith
  have hU_dvd : U ∣ p * (x * x) := ⟨(4 * x - p) * y - p * x, by
    have : U * ((4 * x - p) * y - p * x) + U * (p * x) = U * ((4 * x - p) * y) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hlt_ry)]
    omega⟩
  have hp_not_dvd_4 : ¬(p ∣ 4) := by
    intro h4
    have hle := Nat.le_of_dvd (by decide) h4
    have hp4_ne : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  have hp_not_dvd_r : ¬(p ∣ 4 * x - p) := by
    intro hr
    have h4x_dvd : p ∣ 4 * x := by
      rw [← h4x_sub]
      exact Nat.dvd_add hr (dvd_refl p)
    rcases hp.dvd_mul.mp h4x_dvd with h4 | hx_dvd
    · exact hp_not_dvd_4 h4
    · exact hpx hx_dvd
  by_cases hpU : p ∣ U
  · obtain ⟨d₀, hd₀_eq⟩ := hpU
    obtain ⟨B, hB⟩ := hU_dvd
    rw [hd₀_eq] at hB hU_eq
    have hd₀_dvd : d₀ ∣ x * x := ⟨B, by nlinarith⟩
    have hr_dvd_p : (4 * x - p) ∣ p * (4 * d₀ + 1) := ⟨4 * k - 1, by
      have : (4 * x - p) * (4 * k - 1) + (4 * x - p) = p * (4 * d₀ + 1) + (4 * x - p) := by
        calc (4 * x - p) * (4 * k - 1) + (4 * x - p)
            = (4 * x - p) * (4 * k - 1 + 1) := by ring
          _ = 4 * ((4 * x - p) * k) := by rw [h4k]; ring
          _ = 4 * (x + p * d₀) := by rw [hU_eq]
          _ = 4 * x + 4 * (p * d₀) := by ring
          _ = (4 * x - p + p) + 4 * (p * d₀) := by rw [h4x_sub]
          _ = p * (4 * d₀ + 1) + (4 * x - p) := by ring
      omega⟩
    have hcop_r : Nat.Coprime (4 * x - p) p := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_r).symm
    exact ⟨x, d₀, hlt_4x, hp_not_dvd_r, hd₀_dvd, Or.inl (hcop_r.dvd_of_dvd_mul_left hr_dvd_p)⟩
  · have hcop_U : Nat.Coprime U p := (hp.coprime_iff_not_dvd.mpr hpU).symm
    have hU_dvd_x2 : U ∣ x * x := hcop_U.dvd_of_dvd_mul_left hU_dvd
    exact ⟨x, U, hlt_4x, hp_not_dvd_r, hU_dvd_x2, Or.inr ⟨k, hU_eq.symm⟩⟩

/-- Exact `(x, d₀)` characterization of Erdős–Straus solutions for primes `p ≡ 1 (mod 4)`:
For any prime `p` with `p % 4 = 1`, `HasPosSol p` holds if and only if there exist `x, d₀ : ℕ`
with `p < 4 * x` and `d₀ ∣ x * x` such that `(4 * x - p) ∣ 4 * d₀ + 1` or `(4 * x - p) ∣ x + d₀`. -/
theorem hasPosSol_iff_four_mul_sub_dvd {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    HasPosSol p ↔ ∃ x d₀ : ℕ, p < 4 * x ∧ d₀ ∣ x * x ∧
      ((4 * x - p) ∣ 4 * d₀ + 1 ∨ (4 * x - p) ∣ x + d₀) := by
  constructor
  · intro hsol
    have hp3 : 3 < p := by have := hp.two_le; omega
    obtain ⟨x, d₀, hlt_4x, _, hd₀_dvd, hdvd⟩ := exists_four_mul_sub_dvd_of_prime hp hp3 hsol
    exact ⟨x, d₀, hlt_4x, hd₀_dvd, hdvd⟩
  · rintro ⟨x, d₀, hlt, hd₀, h1 | h2⟩
    · exact hasPosSol_of_four_mul_sub_dvd_master hp4 hlt hd₀ (Or.inl h1)
    · exact hasPosSol_of_four_mul_sub_dvd_master hp4 hlt hd₀ (Or.inr (Or.inl h2))

/-- Exact `(a, b, d)` characterization of Erdős–Straus solutions for primes `p > 3`:
For any prime `p > 3`, `HasPosSol p` holds if and only if there exist `a, b, d ≥ 1`
such that `4 * a * b ∣ p + d` and either `d ∣ b * p + a` or `d ∣ a + b`. -/
theorem hasPosSol_iff_abD_pure {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    HasPosSol p ↔ ∃ a b d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 4 * a * b ∣ p + d ∧
      (d ∣ b * p + a ∨ d ∣ a + b) := by
  constructor
  · intro hsol
    obtain ⟨x, d₀, hlt_4x, hp_not_dvd_d, hd₀, hdvd⟩ := exists_four_mul_sub_dvd_of_prime hp hp3 hsol
    have hx : 1 ≤ x := by omega
    obtain ⟨B, hB⟩ := hd₀
    have hd₀_pos : 1 ≤ d₀ := by
      rcases Nat.eq_zero_or_pos d₀ with rfl | hpos
      · have : 1 ≤ x * x := Nat.mul_pos hx hx
        omega
      · exact hpos
    set g := Nat.gcd x d₀
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₀ hx
    obtain ⟨a, ha_eq⟩ := Nat.gcd_dvd_left x d₀
    obtain ⟨b, hb_eq⟩ := Nat.gcd_dvd_right x d₀
    have ha_pos : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · omega
      · exact hpos
    have hb_pos : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | hpos
      · omega
      · exact hpos
    have hcop_ab : Nat.Coprime a b := by
      have hgcd : Nat.gcd (g * a) (g * b) = g * Nat.gcd a b := Nat.gcd_mul_left g a b
      rw [← ha_eq, ← hb_eq] at hgcd
      have hgcd1 : g * 1 = g * Nat.gcd a b := by linarith [hgcd]
      exact Nat.coprime_iff_gcd_eq_one.mpr (by nlinarith)
    have hgb_dvd : g * b ∣ g * (g * (a * a)) := ⟨B, by
      calc g * (g * (a * a))
          = (g * a) * (g * a) := by ring
        _ = x * x := by rw [← ha_eq]
        _ = d₀ * B := hB
        _ = (g * b) * B := by rw [hb_eq]⟩
    obtain ⟨B', hB'⟩ := hgb_dvd
    have hb_dvd_ga2 : b ∣ g * (a * a) := ⟨B', by nlinarith⟩
    have hcop_ba2 : Nat.Coprime b (a * a) := hcop_ab.symm.mul_right hcop_ab.symm
    obtain ⟨m, hm_eq⟩ := hcop_ba2.dvd_of_dvd_mul_right hb_dvd_ga2
    have hx_abm : x = a * b * m := by
      calc x = g * a := ha_eq
        _ = (b * m) * a := by rw [hm_eq]
        _ = a * b * m := by ring
    have hd₀_b2m : d₀ = b * b * m := by
      calc d₀ = g * b := hb_eq
        _ = (b * m) * b := by rw [hm_eq]
        _ = b * b * m := by ring
    set d := 4 * x - p
    have hd_pos : 1 ≤ d := by omega
    have hpd : p + d = 4 * a * b * m := by
      have : p + d = 4 * x := by omega
      rw [this, hx_abm]
      ring
    have h4ab : 4 * a * b ∣ p + d := ⟨m, hpd⟩
    rcases hdvd with h1 | h2
    · obtain ⟨s, hs⟩ := h1
      have hid1 : b * p + a + d * b = d * (a * s) := by
        calc b * p + a + d * b
            = b * (p + d) + a := by ring
          _ = b * (4 * a * b * m) + a := by rw [hpd]
          _ = a * (4 * (b * b * m) + 1) := by ring
          _ = a * (4 * d₀ + 1) := by rw [← hd₀_b2m]
          _ = a * (d * s) := by rw [hs]
          _ = d * (a * s) := by ring
      have hbp_pos : 1 ≤ b * p + a := by omega
      have hle_b : b ≤ a * s := by nlinarith
      refine ⟨a, b, d, ha_pos, hb_pos, h4ab, Or.inl ⟨a * s - b, ?_⟩⟩
      have : d * (a * s - b) + d * b = d * (a * s) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle_b]
      omega
    · obtain ⟨k, hk⟩ := h2
      have hid2 : (a + b) * p + d * (a + b) = d * (4 * a * k) := by
        calc (a + b) * p + d * (a + b)
            = (a + b) * (p + d) := by ring
          _ = (a + b) * (4 * a * b * m) := by rw [hpd]
          _ = 4 * a * (a * b * m + b * b * m) := by ring
          _ = 4 * a * (x + d₀) := by rw [← hx_abm, ← hd₀_b2m]
          _ = 4 * a * (d * k) := by rw [hk]
          _ = d * (4 * a * k) := by ring
      have habp_pos : 1 ≤ (a + b) * p := Nat.mul_pos (by omega) hp.pos
      have hle_ab : a + b ≤ 4 * a * k := by nlinarith
      have hd_dvd_abp : d ∣ (a + b) * p := ⟨4 * a * k - (a + b), by
        have : d * (4 * a * k - (a + b)) + d * (a + b) = d * (4 * a * k) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle_ab]
        omega⟩
      have hcop_dp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_d).symm
      exact ⟨a, b, d, ha_pos, hb_pos, h4ab, Or.inr (hcop_dp.dvd_of_dvd_mul_right hd_dvd_abp)⟩
  · rintro ⟨a, b, d, ha, hb, h4ab, h1 | h2⟩
    · rw [Nat.mul_assoc] at h4ab
      exact hasPosSol_of_dvd_ab_master hp.pos ha hb (c := a * b) (a' := b) (b' := a)
        rfl (by ring) h4ab (Or.inr (Or.inl h1))
    · rw [Nat.mul_assoc] at h4ab
      exact hasPosSol_of_dvd_ab_master hp.pos ha hb (c := a * b) (a' := b) (b' := a)
        rfl (by ring) h4ab (Or.inr (Or.inr (Or.inr h2)))

/-- Exact `(a, b, d)` characterization of Erdős–Straus solutions for primes `p ≡ 1 (mod 4)`:
For any prime `p` with `p % 4 = 1`, `HasPosSol p` holds if and only if there exist `a, b, d ≥ 1`
such that `4 * a * b ∣ p + d` and either `d ∣ b * p + a` or `d ∣ (a + b) * p`. -/
theorem hasPosSol_iff_abD {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    HasPosSol p ↔ ∃ a b d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 4 * a * b ∣ p + d ∧
      (d ∣ b * p + a ∨ d ∣ (a + b) * p) := by
  have hp3 : 3 < p := by have := hp.two_le; omega
  constructor
  · intro hsol
    obtain ⟨a, b, d, ha, hb, h4ab, h1 | ⟨k, hk⟩⟩ := (hasPosSol_iff_abD_pure hp hp3).mp hsol
    · exact ⟨a, b, d, ha, hb, h4ab, Or.inl h1⟩
    · exact ⟨a, b, d, ha, hb, h4ab, Or.inr ⟨k * p, by rw [hk]; ring⟩⟩
  · rintro ⟨a, b, d, ha, hb, h4ab, h1 | h2⟩
    · rw [Nat.mul_assoc] at h4ab
      exact hasPosSol_of_dvd_ab_master hp.pos ha hb (c := a * b) (a' := b) (b' := a)
        rfl (by ring) h4ab (Or.inr (Or.inl h1))
    · rw [Nat.mul_assoc] at h4ab
      exact hasPosSol_of_dvd_ab_master hp.pos ha hb (c := a * b) (a' := b) (b' := a)
        rfl (by ring) h4ab (Or.inr (Or.inr (Or.inl h2)))

/-- The Complete Elsholtz–Tao Characterization Theorem for primes `p > 3`:
`HasPosSol p` holds if and only if `p` satisfies either the Type I equation
`4 * a * b * c * d = p * (a + b) + c` or the Type II equation
`4 * a * b * c * d = a + b + p * c` for positive integers `a, b, c, d ≥ 1`. -/
theorem hasPosSol_iff_type1_or_type2 {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    HasPosSol p ↔
      (∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 4 * a * b * c * d = p * (a + b) + c) ∨
      (∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 4 * a * b * c * d = a + b + p * c) := by
  constructor
  · intro hsol
    obtain ⟨a, b, d, ha, hb, ⟨m, hm⟩, h1 | h2⟩ := (hasPosSol_iff_abD_pure hp hp3).mp hsol
    · obtain ⟨k, hk⟩ := h1
      have hbp_pos : 1 ≤ b * p + a := by omega
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · omega
        · exact hpos
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · omega
        · exact hpos
      refine Or.inl ⟨b, k, a, m, hb, hk_pos, ha, hm_pos, ?_⟩
      calc 4 * b * k * a * m
          = (4 * a * b * m) * k := by ring
        _ = (p + d) * k := by rw [← hm]
        _ = p * k + d * k := by ring
        _ = p * k + (b * p + a) := by rw [← hk]
        _ = p * (b + k) + a := by ring
    · obtain ⟨k, hk⟩ := h2
      have hab_pos : 1 ≤ a + b := by omega
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · omega
        · exact hpos
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · omega
        · exact hpos
      refine Or.inr ⟨a, b, k, m, ha, hb, hk_pos, hm_pos, ?_⟩
      calc 4 * a * b * k * m
          = (4 * a * b * m) * k := by ring
        _ = (p + d) * k := by rw [← hm]
        _ = d * k + p * k := by ring
        _ = (a + b) + p * k := by rw [← hk]
  · rintro (⟨a, b, c, d, ha, hb, hc, hd, h1⟩ | ⟨a, b, c, d, ha, hb, hc, hd, h2⟩)
    · exact hasPosSol_of_type1 hp.pos ha hb hc hd h1
    · exact hasPosSol_of_type2 hp.pos ha hb hc hd h2

/-- Symmetric `(a, b, k)` sufficient criterion for Erdős–Straus:
For any `1 ≤ n, a, b`, if `k ∣ a + b` and either `4 * a * b ∣ n + k` or `4 * a * b ∣ k * n + 1`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_add_ab {n a b k : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hk_dvd : k ∣ a + b) (hdvd : 4 * a * b ∣ n + k ∨ 4 * a * b ∣ k * n + 1) :
    HasPosSol n := by
  obtain ⟨c, hc_eq⟩ := hk_dvd
  have hc : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with rfl | hpos
    · omega
    · exact hpos
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · omega
    · exact hpos
  rcases hdvd with ⟨d, hd1⟩ | ⟨d, hd2⟩
  · have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    refine hasPosSol_of_type2 hn ha hb hc hd ?_
    calc 4 * a * b * c * d
        = (4 * a * b * d) * c := by ring
      _ = (n + k) * c := by rw [← hd1]
      _ = k * c + n * c := by ring
      _ = a + b + n * c := by rw [← hc_eq]
  · have hkn_pos : 1 ≤ k * n + 1 := by omega
    have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    refine hasPosSol_of_type1 hn ha hb hc hd ?_
    calc 4 * a * b * c * d
        = (4 * a * b * d) * c := by ring
      _ = (k * n + 1) * c := by rw [← hd2]
      _ = n * (k * c) + c := by ring
      _ = n * (a + b) + c := by rw [← hc_eq]

/-- The Symmetric `(a, b, k)` Characterization Theorem for primes `p > 3`:
`HasPosSol p` holds if and only if there exist `a, b, k ≥ 1` with `k ∣ a + b`
such that `4 * a * b ∣ p + k` or `4 * a * b ∣ k * p + 1`. -/
theorem hasPosSol_iff_dvd_add_ab {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    HasPosSol p ↔ ∃ a b k : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ k ∣ a + b ∧
      (4 * a * b ∣ p + k ∨ 4 * a * b ∣ k * p + 1) := by
  constructor
  · intro hsol
    rcases (hasPosSol_iff_type1_or_type2 hp hp3).mp hsol with
      ⟨a, b, c, d, ha, hb, hc, hd, h1⟩ | ⟨a, b, c, d, ha, hb, hc, hd, h2⟩
    · have h4abd : 4 * a * b * d - 1 + 1 = 4 * a * b * d := by
        have : 1 ≤ 4 * a * b * d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ha) hb) hd
        omega
      have hc_dvd_pab : c ∣ p * (a + b) := ⟨4 * a * b * d - 1, by
        have : c * (4 * a * b * d - 1) + c = p * (a + b) + c := by
          calc c * (4 * a * b * d - 1) + c
              = c * (4 * a * b * d - 1 + 1) := by ring
            _ = 4 * a * b * c * d := by rw [h4abd]; ring
            _ = p * (a + b) + c := h1
        omega⟩
      have hp_not_dvd_c : ¬(p ∣ c) := by
        rintro ⟨c₀, rfl⟩
        have hc₀ : 1 ≤ c₀ := by nlinarith
        have habc₀d : 1 ≤ a * b * c₀ * d :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc₀) hd
        have hle1 : a * 1 ≤ a * (b * c₀ * d) := Nat.mul_le_mul_left a (Nat.mul_pos (Nat.mul_pos hb hc₀) hd)
        have hle2 : b * 1 ≤ b * (a * c₀ * d) := Nat.mul_le_mul_left b (Nat.mul_pos (Nat.mul_pos ha hc₀) hd)
        have hle3 : c₀ * 1 ≤ c₀ * (a * b * d) := Nat.mul_le_mul_left c₀ (Nat.mul_pos (Nat.mul_pos ha hb) hd)
        have heq_p : p * (4 * (a * b * c₀ * d)) = p * (a + b + c₀) := by linear_combination h1
        have heq0 : 4 * (a * b * c₀ * d) = a + b + c₀ := by
          have hp_pos : 1 ≤ p := hp.pos
          nlinarith
        linarith
      have hcop_cp : Nat.Coprime c p := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_c).symm
      obtain ⟨k, hk_eq⟩ := hcop_cp.dvd_of_dvd_mul_left hc_dvd_pab
      have hk_dvd : k ∣ a + b := ⟨c, by rw [hk_eq]; ring⟩
      have h4ab_dvd : 4 * a * b ∣ k * p + 1 := ⟨d, by
        have : c * (k * p + 1) = c * (4 * a * b * d) := by
          calc c * (k * p + 1)
              = p * (c * k) + c := by ring
            _ = p * (a + b) + c := by rw [← hk_eq]
            _ = 4 * a * b * c * d := h1.symm
            _ = c * (4 * a * b * d) := by ring
        nlinarith⟩
      exact ⟨a, b, k, ha, hb, hk_dvd, Or.inr h4ab_dvd⟩
    · obtain ⟨a', b', d', ha', hb', h4ab', h1' | h2'⟩ := (hasPosSol_iff_abD_pure hp hp3).mp hsol
      · obtain ⟨k, hk⟩ := h1'
        obtain ⟨m, hm⟩ := h4ab'
        have hbp_pos : 1 ≤ b' * p + a' := by omega
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · omega
          · exact hpos
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · omega
          · exact hpos
        have htype1 : 4 * b' * k * a' * m = p * (b' + k) + a' := by
          calc 4 * b' * k * a' * m
              = (4 * a' * b' * m) * k := by ring
            _ = (p + d') * k := by rw [← hm]
            _ = p * k + d' * k := by ring
            _ = p * k + (b' * p + a') := by rw [← hk]
            _ = p * (b' + k) + a' := by ring
        have h4bkm : 4 * b' * k * m - 1 + 1 = 4 * b' * k * m := by
          have : 1 ≤ 4 * b' * k * m := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hb') hk_pos) hm_pos
          omega
        have ha'_dvd : a' ∣ p * (b' + k) := ⟨4 * b' * k * m - 1, by
          have : a' * (4 * b' * k * m - 1) + a' = p * (b' + k) + a' := by
            calc a' * (4 * b' * k * m - 1) + a'
                = a' * (4 * b' * k * m - 1 + 1) := by ring
              _ = 4 * b' * k * a' * m := by rw [h4bkm]; ring
              _ = p * (b' + k) + a' := htype1
          omega⟩
        have hp_not_dvd_a' : ¬(p ∣ a') := by
          rintro ⟨a₀, rfl⟩
          have ha₀ : 1 ≤ a₀ := by nlinarith
          have h1 : b' * 1 ≤ b' * (k * a₀ * m) := Nat.mul_le_mul_left b' (Nat.mul_pos (Nat.mul_pos hk_pos ha₀) hm_pos)
          have h2 : k * 1 ≤ k * (b' * a₀ * m) := Nat.mul_le_mul_left k (Nat.mul_pos (Nat.mul_pos hb' ha₀) hm_pos)
          have h3 : a₀ * 1 ≤ a₀ * (b' * k * m) := Nat.mul_le_mul_left a₀ (Nat.mul_pos (Nat.mul_pos hb' hk_pos) hm_pos)
          have heq_p : p * (4 * (b' * k * a₀ * m)) = p * (b' + k + a₀) := by linear_combination htype1
          have hp_pos : 1 ≤ p := hp.pos
          have heq0 : 4 * (b' * k * a₀ * m) = b' + k + a₀ := by nlinarith
          linarith
        have hcop_ap : Nat.Coprime a' p := (hp.coprime_iff_not_dvd.mpr hp_not_dvd_a').symm
        obtain ⟨k₀, hk₀_eq⟩ := hcop_ap.dvd_of_dvd_mul_left ha'_dvd
        refine ⟨b', k, k₀, hb', hk_pos, ⟨a', by rw [hk₀_eq]; ring⟩, Or.inr ⟨m, ?_⟩⟩
        have : a' * (k₀ * p + 1) = a' * (4 * b' * k * m) := by
          calc a' * (k₀ * p + 1)
              = p * (a' * k₀) + a' := by ring
            _ = p * (b' + k) + a' := by rw [← hk₀_eq]
            _ = 4 * b' * k * a' * m := htype1.symm
            _ = a' * (4 * b' * k * m) := by ring
        nlinarith
      · exact ⟨a', b', d', ha', hb', h2', Or.inl h4ab'⟩
  · rintro ⟨a, b, k, ha, hb, hk_dvd, hdvd⟩
    exact hasPosSol_of_dvd_add_ab hp.pos ha hb hk_dvd hdvd

/-- Unified `(a, c, q)` divisor criterion on `a * n + c`:
For any `1 ≤ n, a, c`, if `q ∣ a * n + c` and either `4 * a * c ∣ q + 1` or `4 * a * c ∣ n + q`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_an_add_c {n a c q : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hq_dvd : q ∣ a * n + c) (hdvd : 4 * a * c ∣ q + 1 ∨ 4 * a * c ∣ n + q) :
    HasPosSol n := by
  obtain ⟨b, hb_eq⟩ := hq_dvd
  have hanc_pos : 1 ≤ a * n + c := by omega
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · omega
    · exact hpos
  rcases hdvd with ⟨d, hd1⟩ | ⟨d, hd2⟩
  · have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    refine hasPosSol_of_type2 hn hc hb ha hd ?_
    calc 4 * c * b * a * d
        = (4 * a * c * d) * b := by ring
      _ = (q + 1) * b := by rw [← hd1]
      _ = q * b + b := by ring
      _ = (a * n + c) + b := by rw [← hb_eq]
      _ = c + b + n * a := by ring
  · have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · omega
      · exact hpos
    refine hasPosSol_of_type1 hn ha hb hc hd ?_
    calc 4 * a * b * c * d
        = (4 * a * c * d) * b := by ring
      _ = (n + q) * b := by rw [← hd2]
      _ = n * b + q * b := by ring
      _ = n * b + (a * n + c) := by rw [← hb_eq]
      _ = n * (a + b) + c := by ring

/-- The Unified `q ∣ a * p + c` Characterization Theorem for primes `p > 3`:
`HasPosSol p` holds if and only if there exist `a, c, q ≥ 1` with `q ∣ a * p + c`
such that `4 * a * c ∣ q + 1` or `4 * a * c ∣ p + q`. -/
theorem hasPosSol_iff_dvd_ap_add_c {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    HasPosSol p ↔ ∃ a c q : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ q ∣ a * p + c ∧
      (4 * a * c ∣ q + 1 ∨ 4 * a * c ∣ p + q) := by
  constructor
  · intro hsol
    rcases (hasPosSol_iff_type1_or_type2 hp hp3).mp hsol with
      ⟨a, b, c, d, ha, hb, hc, hd, h1⟩ | ⟨a, b, c, d, ha, hb, hc, hd, h2⟩
    · have hapc_pos : 1 ≤ a * p + c := by omega
      have hlin : (4 * a * c * d) * b = (a * p + c) + p * b := by
        calc (4 * a * c * d) * b
            = 4 * a * b * c * d := by ring
          _ = p * (a + b) + c := h1
          _ = (a * p + c) + p * b := by ring
      have hlt : p < 4 * a * c * d := by nlinarith
      set q := 4 * a * c * d - p
      have hq_eq : p + q = 4 * a * c * d := by omega
      have hqb : q * b = a * p + c := by
        have : (p + q) * b = (a * p + c) + p * b := by rw [hq_eq, hlin]
        nlinarith
      exact ⟨a, c, q, ha, hc, ⟨b, hqb.symm⟩, Or.inr ⟨d, hq_eq⟩⟩
    · have h4acd : 1 ≤ 4 * c * a * d :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hc) ha) hd
      set q := 4 * c * a * d - 1
      have hq_eq : q + 1 = 4 * c * a * d := by omega
      have hqb : q * b = c * p + a := by
        have : (q + 1) * b = a + b + p * c := by
          calc (q + 1) * b = 4 * a * b * c * d := by rw [hq_eq]; ring
            _ = a + b + p * c := h2
        nlinarith
      exact ⟨c, a, q, hc, ha, ⟨b, hqb.symm⟩, Or.inl ⟨d, hq_eq⟩⟩
  · rintro ⟨a, c, q, ha, hc, hq_dvd, hdvd⟩
    exact hasPosSol_of_dvd_an_add_c hp.pos ha hc hq_dvd hdvd

/-- Multiplier-shift divisor criterion (`d ∣ (n + k) / (4 * m₀)` or `d ∣ (k * n + 1) / (4 * m₀)`):
For any `1 ≤ n, m₀, k, u, v, d` with `u * v ∣ m₀` and `k ∣ u * d + v`:
if either `4 * m₀ ∣ n + k` and `d ∣ (n + k) / (4 * m₀)`, or
`4 * m₀ ∣ k * n + 1` and `d ∣ (k * n + 1) / (4 * m₀)`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_div_four_m₀ {n m₀ k u v d : ℕ} (hn : 1 ≤ n)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hd : 1 ≤ d)
    (huv : u * v ∣ m₀) (hk_dvd : k ∣ u * d + v)
    (hdiv : (4 * m₀ ∣ n + k ∧ d ∣ (n + k) / (4 * m₀)) ∨
            (4 * m₀ ∣ k * n + 1 ∧ d ∣ (k * n + 1) / (4 * m₀))) :
    HasPosSol n := by
  obtain ⟨w, hw⟩ := huv
  have hud : 1 ≤ u * d := Nat.mul_pos hu hd
  rcases hdiv with ⟨h4m₀, q, hq⟩ | ⟨h4m₀, q, hq⟩
  · have hdiv_eq : 4 * m₀ * ((n + k) / (4 * m₀)) = n + k := Nat.mul_div_cancel' h4m₀
    refine hasPosSol_of_dvd_add_ab hn hud hv hk_dvd (Or.inl ⟨w * q, ?_⟩)
    calc n + k
        = 4 * m₀ * ((n + k) / (4 * m₀)) := hdiv_eq.symm
      _ = 4 * (u * v * w) * (d * q) := by rw [hq, hw]
      _ = 4 * (u * d) * v * (w * q) := by ring
  · have hdiv_eq : 4 * m₀ * ((k * n + 1) / (4 * m₀)) = k * n + 1 := Nat.mul_div_cancel' h4m₀
    refine hasPosSol_of_dvd_add_ab hn hud hv hk_dvd (Or.inr ⟨w * q, ?_⟩)
    calc k * n + 1
        = 4 * m₀ * ((k * n + 1) / (4 * m₀)) := hdiv_eq.symm
      _ = 4 * (u * v * w) * (d * q) := by rw [hq, hw]
      _ = 4 * (u * d) * v * (w * q) := by ring

/-- Unconditional `k = 11` divisor theorem for `n ≡ 1 (mod 12)`:
If `d ∣ (n + 11) / 12` or `d ∣ (11 * n + 1) / 12` with `d % 11 ∈ {7, 8, 10}`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_eleven {n d : ℕ} (hn12 : n % 12 = 1)
    (hmod : d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10)
    (hd : d ∣ (n + 11) / 12 ∨ d ∣ (11 * n + 1) / 12) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h12_1 : 4 * 3 ∣ n + 11 := by omega
  have h12_2 : 4 * 3 ∣ 11 * n + 1 := by omega
  have hdiv : (4 * 3 ∣ n + 11 ∧ d ∣ (n + 11) / (4 * 3)) ∨
              (4 * 3 ∣ 11 * n + 1 ∧ d ∣ (11 * n + 1) / (4 * 3)) := by
    rcases hd with h1 | h2
    · exact Or.inl ⟨h12_1, h1⟩
    · exact Or.inr ⟨h12_2, h2⟩
  rcases hmod with hm7 | hm8 | hm10
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 3) (v := 1) ⟨1, by ring⟩ ⟨(3 * d + 1) / 11, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 3) ⟨1, by ring⟩ ⟨(1 * d + 3) / 11, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 1) ⟨3, by ring⟩ ⟨(1 * d + 1) / 11, by omega⟩ hdiv

/-- Unconditional `k = 15` divisor theorem for `n ≡ 1 (mod 8)`:
If `d ∣ (n + 15) / 8` or `d ∣ (15 * n + 1) / 8` with `d % 15 ∈ {7, 13, 14}`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_fifteen {n d : ℕ} (hn8 : n % 8 = 1)
    (hmod : d % 15 = 7 ∨ d % 15 = 13 ∨ d % 15 = 14)
    (hd : d ∣ (n + 15) / 8 ∨ d ∣ (15 * n + 1) / 8) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h8_1 : 4 * 2 ∣ n + 15 := by omega
  have h8_2 : 4 * 2 ∣ 15 * n + 1 := by omega
  have hdiv : (4 * 2 ∣ n + 15 ∧ d ∣ (n + 15) / (4 * 2)) ∨
              (4 * 2 ∣ 15 * n + 1 ∧ d ∣ (15 * n + 1) / (4 * 2)) := by
    rcases hd with h1 | h2
    · exact Or.inl ⟨h8_1, h1⟩
    · exact Or.inr ⟨h8_2, h2⟩
  rcases hmod with hm7 | hm13 | hm14
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 2) (v := 1) ⟨1, by ring⟩ ⟨(2 * d + 1) / 15, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 2) ⟨1, by ring⟩ ⟨(1 * d + 2) / 15, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 1) ⟨2, by ring⟩ ⟨(1 * d + 1) / 15, by omega⟩ hdiv

/-- Unconditional `k = 23` divisor theorem for `n ≡ 1 (mod 24)`:
If `d ∣ (n + 23) / 24` or `d ∣ (23 * n + 1) / 24` with
`d % 23 ∈ {7, 10, 11, 15, 17, 19, 20, 21, 22}`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_twenty_three {n d : ℕ} (hn24 : n % 24 = 1)
    (hmod : d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 15 ∨ d % 23 = 17 ∨
            d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)
    (hd : d ∣ (n + 23) / 24 ∨ d ∣ (23 * n + 1) / 24) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h24_1 : 4 * 6 ∣ n + 23 := by omega
  have h24_2 : 4 * 6 ∣ 23 * n + 1 := by omega
  have hdiv : (4 * 6 ∣ n + 23 ∧ d ∣ (n + 23) / (4 * 6)) ∨
              (4 * 6 ∣ 23 * n + 1 ∧ d ∣ (23 * n + 1) / (4 * 6)) := by
    rcases hd with h1 | h2
    · exact Or.inl ⟨h24_1, h1⟩
    · exact Or.inr ⟨h24_2, h2⟩
  rcases hmod with hm7 | hm10 | hm11 | hm15 | hm17 | hm19 | hm20 | hm21 | hm22
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 3) (v := 2) ⟨1, by ring⟩ ⟨(3 * d + 2) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 2) (v := 3) ⟨1, by ring⟩ ⟨(2 * d + 3) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 2) (v := 1) ⟨3, by ring⟩ ⟨(2 * d + 1) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 3) (v := 1) ⟨2, by ring⟩ ⟨(3 * d + 1) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 6) ⟨1, by ring⟩ ⟨(1 * d + 6) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 6) (v := 1) ⟨1, by ring⟩ ⟨(6 * d + 1) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 3) ⟨2, by ring⟩ ⟨(1 * d + 3) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 2) ⟨3, by ring⟩ ⟨(1 * d + 2) / 23, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 1) ⟨6, by ring⟩ ⟨(1 * d + 1) / 23, by omega⟩ hdiv

/-- Unconditional `c = 5` divisor theorem:
For any `1 ≤ n` and `d` dividing `n + 5`, `5 * n + 1`, `n + 20`, `20 * n + 1`,
`n + 100`, or `100 * n + 1`, if `d % 20 = 19`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_five {n d : ℕ} (hn : 1 ≤ n)
    (hd : d ∣ n + 5 ∨ d ∣ 5 * n + 1 ∨ d ∣ n + 20 ∨ d ∣ 20 * n + 1 ∨ d ∣ n + 100 ∨ d ∣ 100 * n + 1)
    (hmod : d % 20 = 19) :
    HasPosSol n := by
  set k := (d + 1) / 20
  have hk : 1 ≤ k := by omega
  have h20k_eq : 20 * k = d + 1 := by omega
  rcases hd with h1 | h2 | h3 | h4 | h5 | h6
  · exact hasPosSol_of_dvd_an_add_c hn (a := 1) (c := 5) le_rfl (by decide)
      (by simpa using h1) (Or.inl ⟨k, by omega⟩)
  · exact hasPosSol_of_dvd_an_add_c hn (a := 5) (c := 1) (by decide) le_rfl
      (by simpa using h2) (Or.inl ⟨k, by omega⟩)
  · have hd20 : 4 * 1 * 5 * k - 1 = d := by omega
    rw [← hd20] at h3
    exact hasPosSol_of_bilinear_type2_two hn hk (c := 1) (d := 5) le_rfl (by decide) (by simpa using h3)
  · obtain ⟨s, hs⟩ := h4
    have hks : 20 * (k * s) = 20 * n + 1 + s := by nlinarith
    have hs_mod : (s + 1) % 20 = 0 := by omega
    set b := (s + 1) / 20
    have hb : 1 ≤ b := by omega
    have hbil : (4 * 1 * 5 * k - 1) * (4 * 1 * 5 * b - 1) = 4 * 1 * 1 * 5 * n + 1 := by
      have hk20 : 4 * 1 * 5 * k - 1 = d := by omega
      have hb20 : 4 * 1 * 5 * b - 1 = s := by omega
      rw [hk20, hb20]
      linarith
    exact hasPosSol_of_bilinear_type2_one hn hk hb le_rfl (by decide) hbil
  · have hd20 : 4 * 5 * 1 * k - 1 = d := by omega
    rw [← hd20] at h5
    exact hasPosSol_of_bilinear_type2_two hn hk (c := 5) (d := 1) (by decide) le_rfl (by simpa using h5)
  · obtain ⟨s, hs⟩ := h6
    have hks : 20 * (k * s) = 100 * n + 1 + s := by nlinarith
    have hs_mod : (s + 1) % 20 = 0 := by omega
    set b := (s + 1) / 20
    have hb : 1 ≤ b := by omega
    have hbil : (4 * 5 * 1 * k - 1) * (4 * 5 * 1 * b - 1) = 4 * 5 * 5 * 1 * n + 1 := by
      have hk20 : 4 * 5 * 1 * k - 1 = d := by omega
      have hb20 : 4 * 5 * 1 * b - 1 = s := by omega
      rw [hk20, hb20]
      linarith
    exact hasPosSol_of_bilinear_type2_one hn hk hb (by decide) le_rfl hbil

/-- Enhanced `c = 5` divisor theorem for `n % 20 = 9`:
If `d ∣ n + 5 ∨ d ∣ 5 * n + 1 ∨ d ∣ n + 20 ∨ d ∣ n + 100` with `d % 20 ∈ {11, 19}`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_five_of_mod_20_eq_9 {n d : ℕ} (hn20 : n % 20 = 9)
    (hd : d ∣ n + 5 ∨ d ∣ 5 * n + 1 ∨ d ∣ n + 20 ∨ d ∣ n + 100)
    (hmod : d % 20 = 11 ∨ d % 20 = 19) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hn4 : n % 4 = 1 := by omega
  rcases hmod with hm11 | hm19
  · have h20 : 4 * 5 ∣ n + d := ⟨(n + d) / 20, by omega⟩
    rcases hd with h1 | h2 | h3 | h4
    · exact hasPosSol_of_dvd_a_mul_add_b_add_n hn (a := 1) (b := 5) le_rfl (by decide)
        (c := 5) (a' := 5) (b' := 1) rfl rfl (by simpa using h1) h20
    · exact hasPosSol_of_dvd_a_mul_add_b_add_n hn (a := 5) (b := 1) (by decide) le_rfl
        (c := 5) (a' := 1) (b' := 5) rfl rfl (by simpa using h2) h20
    · exact hasPosSol_of_dvd_add_four_u_add_n hn4 (c := 5) (u := 5) (v := 5)
        (by decide) rfl h3 h20
    · exact hasPosSol_of_dvd_add_four_u_add_n hn4 (c := 5) (u := 25) (v := 1)
        (by decide) rfl h4 h20
  · rcases hd with h1 | h2 | h3 | h4
    · exact hasPosSol_of_dvd_c_five hn (Or.inl h1) hm19
    · exact hasPosSol_of_dvd_c_five hn (Or.inr (Or.inl h2)) hm19
    · exact hasPosSol_of_dvd_c_five hn (Or.inr (Or.inr (Or.inl h3))) hm19
    · exact hasPosSol_of_dvd_c_five hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))) hm19

/-- Cofactor-dual `c = 5` divisor theorem for `n % 40 = 9` (which holds for all `n % 120 = 49`):
If `d ∣ (n + 5) / 2` or `d ∣ (5 * n + 1) / 2` with `d % 20 ∈ {11, 13, 17, 19}`
(i.e. Kronecker symbol `(-5 / d) = -1`), then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_five_half_of_mod_40_eq_9 {n d : ℕ} (hn40 : n % 40 = 9)
    (hd : d ∣ (n + 5) / 2 ∨ d ∣ (5 * n + 1) / 2)
    (hmod : d % 20 = 11 ∨ d % 20 = 13 ∨ d % 20 = 17 ∨ d % 20 = 19) :
    HasPosSol n := by
  have hn20 : n % 20 = 9 := by omega
  rcases hd with ⟨q, hq1⟩ | ⟨q, hq2⟩
  · have h2 : 2 * ((n + 5) / 2) = n + 5 := by omega
    have hd_dvd : d ∣ n + 5 := ⟨2 * q, by linarith⟩
    have hq_dvd : q ∣ n + 5 := ⟨2 * d, by linarith⟩
    have hdq_mod : ((d % 20) * (q % 20)) % 20 = 7 := by
      rw [← Nat.mul_mod, ← hq1]
      omega
    rcases hmod with hm11 | hm13 | hm17 | hm19
    · exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inl hd_dvd) (Or.inl hm11)
    · rw [hm13] at hdq_mod
      exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inl hq_dvd) (Or.inr (by omega))
    · rw [hm17] at hdq_mod
      exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inl hq_dvd) (Or.inl (by omega))
    · exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inl hd_dvd) (Or.inr hm19)
  · have h2 : 2 * ((5 * n + 1) / 2) = 5 * n + 1 := by omega
    have hd_dvd : d ∣ 5 * n + 1 := ⟨2 * q, by linarith⟩
    have hq_dvd : q ∣ 5 * n + 1 := ⟨2 * d, by linarith⟩
    have hdq_mod : ((d % 20) * (q % 20)) % 20 = 3 := by
      rw [← Nat.mul_mod, ← hq2]
      omega
    rcases hmod with hm11 | hm13 | hm17 | hm19
    · exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inr (Or.inl hd_dvd)) (Or.inl hm11)
    · rw [hm13] at hdq_mod
      exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inr (Or.inl hq_dvd)) (Or.inl (by omega))
    · rw [hm17] at hdq_mod
      exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inr (Or.inl hq_dvd)) (Or.inr (by omega))
    · exact hasPosSol_of_dvd_c_five_of_mod_20_eq_9 hn20 (Or.inr (Or.inl hd_dvd)) (Or.inr hm19)

/-- Universal `(a, d, q)` divisor criterion (`4 * a * d ∣ q + 1 ∧ q ∣ n + 4 * a^2 * d` or
`4 * a * d ∣ n + q ∧ q ∣ 4 * a^2 * d + 1` or `4 * a * d ∣ q * n + 1 ∧ q ∣ 4 * a^2 * d + 1`):
Holds unconditionally for all `1 ≤ n, a, d, q` with zero inequalities or coprimality assumptions. -/
theorem hasPosSol_of_dvd_add_four_sq_ad {n a d q : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) (_hd : 1 ≤ d)
    (hdvd : (4 * a * d ∣ q + 1 ∧ q ∣ n + 4 * a * a * d) ∨
            (4 * a * d ∣ n + q ∧ q ∣ 4 * a * a * d + 1) ∨
            (4 * a * d ∣ q * n + 1 ∧ q ∣ 4 * a * a * d + 1)) :
    HasPosSol n := by
  rcases hdvd with ⟨⟨c, hc⟩, ⟨k, hk⟩⟩ | ⟨⟨c, hc⟩, ⟨k, hk⟩⟩ | ⟨⟨b, hb⟩, ⟨m, hm⟩⟩
  · have hck : 4 * a * d * (c * k) = n + 4 * a * a * d + k := by
      calc 4 * a * d * (c * k)
          = (4 * a * d * c) * k := by ring
        _ = (q + 1) * k := by rw [← hc]
        _ = q * k + k := by ring
        _ = n + 4 * a * a * d + k := by rw [← hk]
    have hlt : a < c * k := by nlinarith
    set b := c * k - a
    have hb_pos : 1 ≤ b := by omega
    have hab_eq : a + b = c * k := by omega
    have h4abd : 4 * a * b * d = n + k := by
      have : 4 * a * d * a + 4 * a * b * d = 4 * a * d * (a + b) := by ring
      rw [hab_eq, hck] at this
      linarith
    exact hasPosSol_of_dvd_add_ab hn ha hb_pos (k := k) ⟨c, by linarith⟩ (Or.inl ⟨d, h4abd.symm⟩)
  · have hck : 4 * a * d * (c * k) = k * n + 4 * a * a * d + 1 := by
      calc 4 * a * d * (c * k)
          = (4 * a * d * c) * k := by ring
        _ = (n + q) * k := by rw [← hc]
        _ = k * n + q * k := by ring
        _ = k * n + (4 * a * a * d + 1) := by rw [← hk]
        _ = k * n + 4 * a * a * d + 1 := by ring
    have hlt : a < c * k := by nlinarith
    set b := c * k - a
    have hb_pos : 1 ≤ b := by omega
    have hab_eq : a + b = c * k := by omega
    have h4abd : 4 * a * b * d = k * n + 1 := by
      have : 4 * a * d * a + 4 * a * b * d = 4 * a * d * (a + b) := by ring
      rw [hab_eq, hck] at this
      linarith
    exact hasPosSol_of_dvd_add_ab hn ha hb_pos (k := k) ⟨c, by linarith⟩ (Or.inr ⟨d, h4abd.symm⟩)
  · have hb_pos : 1 ≤ b := by
      rcases b with _ | b
      · simp at hb
      · omega
    have hpoly : a + b + q * (a * n) = q * (b * m) := by
      calc a + b + q * (a * n)
          = a * (q * n + 1) + b := by ring
        _ = a * (4 * a * d * b) + b := by rw [hb]
        _ = b * (4 * a * a * d + 1) := by ring
        _ = b * (q * m) := by rw [hm]
        _ = q * (b * m) := by ring
    have hle : a * n ≤ b * m := by nlinarith
    have hk_dvd : q ∣ a + b := ⟨b * m - a * n, by
      have : q * (b * m - a * n) + q * (a * n) = q * (b * m) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      omega⟩
    exact hasPosSol_of_dvd_add_ab hn ha hb_pos hk_dvd (Or.inr ⟨d, by linarith⟩)

/-- Complete `(a, d, q)` Characterization of `HasPosSol p` for prime `p > 3`:
`HasPosSol p` holds iff there exist `1 ≤ a, d, q` such that either
`4 * a * d ∣ q + 1 ∧ q ∣ p + 4 * a^2 * d` (Type II) or
`4 * a * d ∣ p + q ∧ q ∣ 4 * a^2 * d + 1` (Type I). -/
theorem hasPosSol_iff_dvd_add_four_sq_mul {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    HasPosSol p ↔ ∃ a d q : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      ((4 * a * d ∣ q + 1 ∧ q ∣ p + 4 * a * a * d) ∨
       (4 * a * d ∣ p + q ∧ q ∣ 4 * a * a * d + 1)) := by
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_add_ab hp hp3] at hsol
    obtain ⟨a, b, k, ha, hb, ⟨c, hc⟩, hdvd⟩ := hsol
    have hc_pos : 1 ≤ c := by nlinarith
    have hk_pos : 1 ≤ k := by nlinarith
    rcases hdvd with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hd_pos : 1 ≤ d := by
        rcases d with _ | d
        · simp at hd; omega
        · omega
      have h1 : 1 ≤ 4 * a * c * d := by
        have : 1 ≤ a * c := Nat.mul_pos ha hc_pos
        nlinarith
      have h4adc : 4 * a * c * d - 1 + 1 = 4 * a * d * c := by
        have hcomm : 4 * a * c * d = 4 * a * d * c := by ring
        omega
      refine ⟨a, d, 4 * a * c * d - 1, ha, hd_pos, Or.inl ⟨⟨c, h4adc⟩, ⟨k, ?_⟩⟩⟩
      have hsum : p + 4 * a * a * d + k = 4 * a * c * d * k := by
        calc p + 4 * a * a * d + k
            = (p + k) + 4 * a * a * d := by ring
          _ = 4 * a * b * d + 4 * a * a * d := by rw [hd]
          _ = 4 * a * d * (a + b) := by ring
          _ = 4 * a * d * (k * c) := by rw [hc]
          _ = 4 * a * c * d * k := by ring
      have hsub : (4 * a * c * d - 1) * k + k = 4 * a * c * d * k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel h1]
      omega
    · have hd_pos : 1 ≤ d := by
        rcases d with _ | d
        · simp at hd
        · omega
      have hck : 4 * a * c * d * k = 4 * a * a * d + k * p + 1 := by
        calc 4 * a * c * d * k
            = 4 * a * d * (k * c) := by ring
          _ = 4 * a * d * (a + b) := by rw [← hc]
          _ = 4 * a * a * d + 4 * a * b * d := by ring
          _ = 4 * a * a * d + (k * p + 1) := by rw [← hd]
          _ = 4 * a * a * d + k * p + 1 := by ring
      have hlt : p < 4 * a * c * d := by
        have : 1 ≤ a * a * d := Nat.mul_pos (Nat.mul_pos ha ha) hd_pos
        have : 4 * a * a * d = 4 * (a * a * d) := by ring
        nlinarith
      have h4adc : p + (4 * a * c * d - p) = 4 * a * d * c := by
        have hcomm : 4 * a * c * d = 4 * a * d * c := by ring
        omega
      refine ⟨a, d, 4 * a * c * d - p, ha, hd_pos, Or.inr ⟨⟨c, h4adc⟩, ⟨k, ?_⟩⟩⟩
      have hsub : (4 * a * c * d - p) * k + p * k = 4 * a * c * d * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hlt)]
      linarith
  · rintro ⟨a, d, q, ha, hd, h1 | h2⟩
    · exact hasPosSol_of_dvd_add_four_sq_ad hp.pos ha hd (Or.inl h1)
    · exact hasPosSol_of_dvd_add_four_sq_ad hp.pos ha hd (Or.inr (Or.inl h2))

/-- Self-dual `(a, d, k)` Characterization of `HasPosSol p` for prime `p ≡ 1 (mod 4)`:
`HasPosSol p` holds iff there exist `1 ≤ a, d, k` such that either
`4 * a * d ∣ p + k ∧ k ∣ p + 4 * a^2 * d` (Type II) or
`4 * a * d ∣ k * p + 1 ∧ k ∣ 4 * a^2 * d + 1` (Type I). -/
theorem hasPosSol_iff_dvd_add_four_sq_mul_self {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    HasPosSol p ↔ ∃ a d k : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
      ((4 * a * d ∣ p + k ∧ k ∣ p + 4 * a * a * d) ∨
       (4 * a * d ∣ k * p + 1 ∧ k ∣ 4 * a * a * d + 1)) := by
  have hp3 : 3 < p := by
    have := hp.two_le
    omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_add_ab hp hp3] at hsol
    obtain ⟨a, b, k, ha, hb, ⟨c, hc⟩, hdvd⟩ := hsol
    have hc_pos : 1 ≤ c := by nlinarith
    rcases hdvd with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hd_pos : 1 ≤ d := by
        rcases d with _ | d
        · simp at hd; omega
        · omega
      have hk_dvd : k ∣ p + 4 * a * a * d := ⟨4 * a * c * d - 1, by
        have hsum : p + 4 * a * a * d + k = k * (4 * a * c * d) := by
          calc p + 4 * a * a * d + k
              = (p + k) + 4 * a * a * d := by ring
            _ = 4 * a * b * d + 4 * a * a * d := by rw [hd]
            _ = 4 * a * d * (a + b) := by ring
            _ = 4 * a * d * (k * c) := by rw [hc]
            _ = k * (4 * a * c * d) := by ring
        have h1 : 1 ≤ 4 * a * c * d := by
          have : 1 ≤ a * c := Nat.mul_pos ha hc_pos
          nlinarith
        have hsub : k * (4 * a * c * d - 1) + k = k * (4 * a * c * d) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel h1]
        omega⟩
      exact ⟨a, d, k, ha, hd_pos, Or.inl ⟨⟨b, by linarith⟩, hk_dvd⟩⟩
    · have hd_pos : 1 ≤ d := by
        rcases d with _ | d
        · simp at hd
        · omega
      have hk_dvd : k ∣ 4 * a * a * d + 1 := ⟨4 * a * c * d - p, by
        have hsum : 4 * a * a * d + 1 + k * p = k * (4 * a * c * d) := by
          calc 4 * a * a * d + 1 + k * p
              = 4 * a * a * d + (k * p + 1) := by ring
            _ = 4 * a * a * d + 4 * a * b * d := by rw [hd]
            _ = 4 * a * d * (a + b) := by ring
            _ = 4 * a * d * (k * c) := by rw [hc]
            _ = k * (4 * a * c * d) := by ring
        have hlt : p ≤ 4 * a * c * d := by
          have : 1 ≤ a * a * d := Nat.mul_pos (Nat.mul_pos ha ha) hd_pos
          have : 4 * a * a * d = 4 * (a * a * d) := by ring
          nlinarith
        have hsub : k * (4 * a * c * d - p) + k * p = k * (4 * a * c * d) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hlt]
        omega⟩
      exact ⟨a, d, k, ha, hd_pos, Or.inr ⟨⟨b, by linarith⟩, hk_dvd⟩⟩
  · rintro ⟨a, d, k, ha, hd, ⟨hmod, hdvd⟩ | h2⟩
    · exact hasPosSol_of_dvd_add_four_u_add_n hp4 (c := a * d) (u := a * a * d) (v := d)
        (Nat.mul_pos (Nat.mul_pos ha ha) hd) (by ring) (by simpa [mul_assoc] using hdvd)
        (by simpa [mul_assoc] using hmod)
    · exact hasPosSol_of_dvd_add_four_sq_ad hp.pos ha hd (Or.inr (Or.inr h2))

/-- Complete `s ≡ 3 (mod 4)` Sum-of-Divisors Characterization of `HasPosSol p` for `p ≡ 1 (mod 4)`:
`HasPosSol p` holds iff there exist `s ≡ 3 (mod 4)` and `1 ≤ a, b` with `s ∣ a + b` such that
`a * b ∣ (p + s) / 4` (Type II) or `a * b ∣ (s * p + 1) / 4` (Type I). -/
theorem hasPosSol_iff_mod_four_eq_three_div_four {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    HasPosSol p ↔ ∃ s a b : ℕ, s % 4 = 3 ∧ 1 ≤ a ∧ 1 ≤ b ∧
      s ∣ a + b ∧ (a * b ∣ (p + s) / 4 ∨ a * b ∣ (s * p + 1) / 4) := by
  have hp3 : 3 < p := by
    have := hp.two_le
    omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_dvd_add_ab hp hp3] at hsol
    obtain ⟨a, b, s, ha, hb, hs_ab, hdvd⟩ := hsol
    rcases hdvd with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hs4 : s % 4 = 3 := by
        have : (p + s) % 4 = 0 := by
          have : 4 * a * b * d = 4 * (a * b * d) := by ring
          omega
        omega
      refine ⟨s, a, b, hs4, ha, hb, hs_ab, Or.inl ⟨d, ?_⟩⟩
      have : 4 * ((p + s) / 4) = 4 * (a * b * d) := by
        have hdiv : 4 * ((p + s) / 4) = p + s := by omega
        linarith
      omega
    · have hsp4 : (s * p) % 4 = s % 4 := by
        rw [Nat.mul_mod, hp4]
        omega
      have hs4 : s % 4 = 3 := by
        have : (s * p + 1) % 4 = 0 := by
          have : 4 * a * b * d = 4 * (a * b * d) := by ring
          omega
        omega
      refine ⟨s, a, b, hs4, ha, hb, hs_ab, Or.inr ⟨d, ?_⟩⟩
      have : 4 * ((s * p + 1) / 4) = 4 * (a * b * d) := by
        have hdiv : 4 * ((s * p + 1) / 4) = s * p + 1 := by omega
        linarith
      omega
  · rintro ⟨s, a, b, hs4, ha, hb, hs_ab, ⟨d, hd⟩ | ⟨d, hd⟩⟩
    · have hdiv : p + s = 4 * ((p + s) / 4) := by omega
      exact hasPosSol_of_dvd_add_ab hp.pos ha hb hs_ab (Or.inl ⟨d, by linarith⟩)
    · have hsp4 : (s * p) % 4 = 3 := by
        rw [Nat.mul_mod, hp4, hs4]
      have hdiv2 : s * p + 1 = 4 * ((s * p + 1) / 4) := by omega
      exact hasPosSol_of_dvd_add_ab hp.pos ha hb hs_ab (Or.inr ⟨d, by linarith⟩)

/-- Complete `X_s = (p + s) / 4` Divisor-Pair Characterization of `HasPosSol p` for `p ≡ 1 (mod 4)`:
`HasPosSol p` holds iff there exist `s ≡ 3 (mod 4)` and divisors `a, b ∣ (p + s) / 4` such that
`s ∣ a + b` (Type II) or `s ∣ b * p + a` (Type I). -/
theorem hasPosSol_iff_divisors_of_add_div_four {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    HasPosSol p ↔ ∃ s a b : ℕ, s % 4 = 3 ∧
      a ∣ (p + s) / 4 ∧ b ∣ (p + s) / 4 ∧ (s ∣ a + b ∨ s ∣ b * p + a) := by
  have hp3 : 3 < p := by
    have := hp.two_le
    omega
  constructor
  · intro hsol
    rw [hasPosSol_iff_abD_pure hp hp3] at hsol
    obtain ⟨a, b, s, ha, hb, ⟨d, hd⟩, hs_dvd⟩ := hsol
    have hs4 : s % 4 = 3 := by
      have : (p + s) % 4 = 0 := by
        have : 4 * a * b * d = 4 * (a * b * d) := by ring
        omega
      omega
    have hX : (p + s) / 4 = a * b * d := by
      have hdiv : 4 * ((p + s) / 4) = p + s := by omega
      have : 4 * ((p + s) / 4) = 4 * (a * b * d) := by linarith
      omega
    refine ⟨s, a, b, hs4, ⟨b * d, by linarith⟩, ⟨a * d, by linarith⟩, ?_⟩
    rcases hs_dvd with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2
  · rintro ⟨s, a, b, hs4, ⟨a', ha'⟩, ⟨b', hb'⟩, hs_dvd⟩
    have hX_pos : 1 ≤ (p + s) / 4 := by omega
    have ha_pos : 1 ≤ a := by
      rcases a with _ | a
      · simp at ha'; omega
      · omega
    have hb_pos : 1 ≤ b := by
      rcases b with _ | b
      · simp at hb'; omega
      · omega
    have hmod : 4 * ((p + s) / 4) ∣ p + s := ⟨1, by omega⟩
    rcases hs_dvd with h1 | h2
    · exact hasPosSol_of_dvd_ab_master hp.pos ha_pos hb_pos ha' hb' hmod (Or.inr (Or.inr (Or.inr h1)))
    · exact hasPosSol_of_dvd_ab_master hp.pos ha_pos hb_pos ha' hb' hmod (Or.inr (Or.inl h2))

/-- Cofactor-dual `c = 2` divisor theorem for `n % 8 = 1`:
If `d ∣ n + 2` or `d ∣ 2 * n + 1` with `d % 8 ∈ {5, 7}` (i.e. Kronecker symbol `(-2 / d) = -1`),
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_two_kronecker {n d : ℕ} (hn8 : n % 8 = 1)
    (hd : d ∣ n + 2 ∨ d ∣ 2 * n + 1)
    (hmod : d % 8 = 5 ∨ d % 8 = 7) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hd with ⟨q, hq1⟩ | ⟨q, hq2⟩
  · have hd_dvd : d ∣ n + 2 := ⟨q, hq1⟩
    have hq_dvd : q ∣ n + 2 := ⟨d, by linarith⟩
    have hdq_mod : ((d % 8) * (q % 8)) % 8 = 3 := by
      rw [← Nat.mul_mod, ← hq1]
      omega
    rcases hmod with hm5 | hm7
    · rw [hm5] at hdq_mod
      exact hasPosSol_of_dvd_c_two hn (Or.inl hq_dvd) (by omega)
    · exact hasPosSol_of_dvd_c_two hn (Or.inl hd_dvd) hm7
  · have hd_dvd : d ∣ 2 * n + 1 := ⟨q, hq2⟩
    have hq_dvd : q ∣ 2 * n + 1 := ⟨d, by linarith⟩
    have hdq_mod : ((d % 8) * (q % 8)) % 8 = 3 := by
      rw [← Nat.mul_mod, ← hq2]
      omega
    rcases hmod with hm5 | hm7
    · rw [hm5] at hdq_mod
      exact hasPosSol_of_dvd_c_two hn (Or.inr (Or.inl hq_dvd)) (by omega)
    · exact hasPosSol_of_dvd_c_two hn (Or.inr (Or.inl hd_dvd)) hm7

/-- Cofactor-dual `c = 5` divisor theorem for `n % 40 = 1` (which holds for all `n % 120 = 1`):
If `d ∣ (n + 5) / 2` or `d ∣ (5 * n + 1) / 2` with `d % 20 ∈ {17, 19}`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_five_half_of_mod_40_eq_1 {n d : ℕ} (hn40 : n % 40 = 1)
    (hd : d ∣ (n + 5) / 2 ∨ d ∣ (5 * n + 1) / 2)
    (hmod : d % 20 = 17 ∨ d % 20 = 19) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hd with ⟨q, hq1⟩ | ⟨q, hq2⟩
  · have h2 : 2 * ((n + 5) / 2) = n + 5 := by omega
    have hd_dvd : d ∣ n + 5 := ⟨2 * q, by linarith⟩
    have hq_dvd : q ∣ n + 5 := ⟨2 * d, by linarith⟩
    have hdq_mod : ((d % 20) * (q % 20)) % 20 = 3 := by
      rw [← Nat.mul_mod, ← hq1]
      omega
    rcases hmod with hm17 | hm19
    · rw [hm17] at hdq_mod
      exact hasPosSol_of_dvd_c_five hn (Or.inl hq_dvd) (by omega)
    · exact hasPosSol_of_dvd_c_five hn (Or.inl hd_dvd) hm19
  · have h2 : 2 * ((5 * n + 1) / 2) = 5 * n + 1 := by omega
    have hd_dvd : d ∣ 5 * n + 1 := ⟨2 * q, by linarith⟩
    have hq_dvd : q ∣ 5 * n + 1 := ⟨2 * d, by linarith⟩
    have hdq_mod : ((d % 20) * (q % 20)) % 20 = 3 := by
      rw [← Nat.mul_mod, ← hq2]
      omega
    rcases hmod with hm17 | hm19
    · rw [hm17] at hdq_mod
      exact hasPosSol_of_dvd_c_five hn (Or.inr (Or.inl hq_dvd)) (by omega)
    · exact hasPosSol_of_dvd_c_five hn (Or.inr (Or.inl hd_dvd)) hm19

/-- Cofactor-dual `c = 6` divisor theorem for `n % 24 = 1`:
If `(d ∣ n + 6 ∨ d ∣ 6 * n + 1) ∧ d % 24 ∈ {17, 23}` or
`(d ∣ 2 * n + 3 ∨ d ∣ 3 * n + 2) ∧ d % 24 ∈ {19, 23}`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_c_six_cofactor {n d : ℕ} (hn24 : n % 24 = 1)
    (hd : ((d ∣ n + 6 ∨ d ∣ 6 * n + 1) ∧ (d % 24 = 17 ∨ d % 24 = 23)) ∨
          ((d ∣ 2 * n + 3 ∨ d ∣ 3 * n + 2) ∧ (d % 24 = 19 ∨ d % 24 = 23))) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hd with ⟨⟨q, hq⟩ | ⟨q, hq⟩, hm17 | hm23⟩ | ⟨⟨q, hq⟩ | ⟨q, hq⟩, hm19 | hm23⟩
  · have hq_dvd : q ∣ n + 6 := ⟨d, by linarith⟩
    have hdq_mod : ((d % 24) * (q % 24)) % 24 = 7 := by
      rw [← Nat.mul_mod, ← hq]
      omega
    rw [hm17] at hdq_mod
    exact hasPosSol_of_dvd_c_six hn (Or.inl hq_dvd) (by omega)
  · exact hasPosSol_of_dvd_c_six hn (Or.inl ⟨q, hq⟩) hm23
  · have hq_dvd : q ∣ 6 * n + 1 := ⟨d, by linarith⟩
    have hdq_mod : ((d % 24) * (q % 24)) % 24 = 7 := by
      rw [← Nat.mul_mod, ← hq]
      omega
    rw [hm17] at hdq_mod
    exact hasPosSol_of_dvd_c_six hn (Or.inr (Or.inl hq_dvd)) (by omega)
  · exact hasPosSol_of_dvd_c_six hn (Or.inr (Or.inl ⟨q, hq⟩)) hm23
  · have hq_dvd : q ∣ 2 * n + 3 := ⟨d, by linarith⟩
    have hdq_mod : ((d % 24) * (q % 24)) % 24 = 5 := by
      rw [← Nat.mul_mod, ← hq]
      omega
    rw [hm19] at hdq_mod
    exact hasPosSol_of_dvd_c_six hn (Or.inr (Or.inr (Or.inl hq_dvd))) (by omega)
  · exact hasPosSol_of_dvd_c_six hn (Or.inr (Or.inr (Or.inl ⟨q, hq⟩))) hm23
  · have hq_dvd : q ∣ 3 * n + 2 := ⟨d, by linarith⟩
    have hdq_mod : ((d % 24) * (q % 24)) % 24 = 5 := by
      rw [← Nat.mul_mod, ← hq]
      omega
    rw [hm19] at hdq_mod
    exact hasPosSol_of_dvd_c_six hn (Or.inr (Or.inr (Or.inr (Or.inl hq_dvd)))) (by omega)
  · exact hasPosSol_of_dvd_c_six hn (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq⟩)))) hm23

/-- Master Kronecker-Divisor Mordell Reduction for Erdős Problem 242:
Extends `hasStrictSol_of_divisor_free_mordell_primes` with the multiplier-shift divisor theorems
for `k ∈ {11, 15, 23}` (`hasPosSol_of_dvd_eleven`, `hasPosSol_of_dvd_fifteen`,
`hasPosSol_of_dvd_twenty_three`) and the `c ∈ {2, 5, 6}` Kronecker/cofactor divisor theorems
(`hasPosSol_of_dvd_c_two_kronecker`, `hasPosSol_of_dvd_c_five`,
`hasPosSol_of_dvd_five_half_of_mod_40_eq_1`, `hasPosSol_of_dvd_five_half_of_mod_40_eq_9`,
`hasPosSol_of_dvd_c_six_cofactor`). -/
theorem hasStrictSol_of_kronecker_mordell_primes
    (h_km : ∀ p : ℕ, Nat.Prime p →
      (p % 120 = 1 ∨ p % 120 = 49) →
      (p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
      (p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 9) →
      (p % 120 = 49 → ¬(p % 11 = 2 ∨ p % 11 = 6)) →
      ¬((p % 9 = 7 ∧ p % 11 = 2) ∨ (p % 9 = 4 ∧ p % 11 = 6)) →
      ¬(p % 36 = 25 ∧ (p % 11 = 2 ∨ p % 11 = 6)) →
      ¬(p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 8 ∨ p % 13 = 11) →
      ¬((p % 7 = 1 ∧ (p % 17 = 3 ∨ p % 17 = 6 ∨ p % 17 = 11 ∨ p % 17 = 14)) ∨
        (p % 7 = 2 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 11 ∨ p % 17 = 12)) ∨
        (p % 7 = 4 ∧ (p % 17 = 5 ∨ p % 17 = 7 ∨ p % 17 = 10 ∨ p % 17 = 14))) →
      ¬(p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18) →
      (p % 120 = 1 → ¬(p % 19 = 8 ∨ p % 19 = 12)) →
      (p % 120 = 49 → ¬(p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 10 ∨ p % 19 = 13)) →
      (p % 28 = 9 → ¬(p % 19 = 8 ∨ p % 19 = 10 ∨ p % 19 = 12 ∨ p % 19 = 13)) →
      (p % 140 = 121 → ¬(p % 19 = 2 ∨ p % 19 = 3)) →
      (p % 23 = 1 ∨ p % 23 = 2 ∨ p % 23 = 3 ∨ p % 23 = 4 ∨ p % 23 = 5 ∨ p % 23 = 6 ∨
       p % 23 = 8 ∨ p % 23 = 9 ∨ p % 23 = 12 ∨ p % 23 = 13 ∨ p % 23 = 14 ∨ p % 23 = 16 ∨ p % 23 = 18) →
      ¬(p % 16 = 9 ∧ (p % 23 = 5 ∨ p % 23 = 14)) →
      ¬(p % 72 = 49 ∧ (p % 23 = 5 ∨ p % 23 = 14)) →
      ¬(p % 31 = 15 ∨ p % 31 = 23 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30) →
      (p % 120 = 49 → ¬(p % 31 = 3 ∨ p % 31 = 6 ∨ p % 31 = 11 ∨ p % 31 = 12 ∨ p % 31 = 13 ∨
                        p % 31 = 15 ∨ p % 31 = 17 ∨ p % 31 = 21 ∨ p % 31 = 22 ∨ p % 31 = 23 ∨
                        p % 31 = 24 ∨ p % 31 = 26 ∨ p % 31 = 27 ∨ p % 31 = 29 ∨ p % 31 = 30)) →
      (∀ d : ℕ, (d ∣ p + 1 ∨ d ∣ p + 4 ∨ d ∣ 4 * p + 1) → d % 4 ≠ 3) →
      (∀ d : ℕ, (d ∣ (p + 3) / 4 ∨ d ∣ (3 * p + 1) / 4) → d % 3 ≠ 2) →
      (∀ d : ℕ, (d ∣ (p + 7) / 8 ∨ d ∣ (7 * p + 1) / 8) → ¬(d % 7 = 3 ∨ d % 7 = 5 ∨ d % 7 = 6)) →
      (∀ d : ℕ, (d ∣ (p + 11) / 12 ∨ d ∣ (11 * p + 1) / 12) → ¬(d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10)) →
      (∀ d : ℕ, (d ∣ (p + 15) / 8 ∨ d ∣ (15 * p + 1) / 8) → ¬(d % 15 = 7 ∨ d % 15 = 13 ∨ d % 15 = 14)) →
      (∀ d : ℕ, (d ∣ (p + 23) / 24 ∨ d ∣ (23 * p + 1) / 24) →
        ¬(d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 15 ∨ d % 23 = 17 ∨
          d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)) →
      (∀ d : ℕ, (d ∣ p + 2 ∨ d ∣ 2 * p + 1) → ¬(d % 8 = 5 ∨ d % 8 = 7)) →
      (∀ d : ℕ, (d ∣ p + 2 ∨ d ∣ 2 * p + 1 ∨ d ∣ p + 8 ∨ d ∣ 8 * p + 1 ∨
                 d ∣ p + 16 ∨ d ∣ 16 * p + 1) → d % 8 ≠ 7) →
      (∀ d : ℕ, (d ∣ p + 3 ∨ d ∣ 3 * p + 1 ∨ d ∣ p + 12 ∨ d ∣ 12 * p + 1 ∨
                 d ∣ p + 36 ∨ d ∣ 36 * p + 1) → d % 12 ≠ 11) →
      (∀ d : ℕ, (d ∣ p + 32 ∨ d ∣ 32 * p + 1 ∨ d ∣ p + 64 ∨ d ∣ 64 * p + 1) → d % 16 ≠ 15) →
      (p % 16 = 9 → ∀ d : ℕ, (d ∣ p + 32 ∨ d ∣ p + 64) → d % 8 ≠ 7) →
      (∀ d : ℕ, (d ∣ p + 5 ∨ d ∣ 5 * p + 1 ∨ d ∣ p + 20 ∨ d ∣ 20 * p + 1 ∨
                 d ∣ p + 100 ∨ d ∣ 100 * p + 1) → d % 20 ≠ 19) →
      (∀ d : ℕ, (d ∣ (p + 5) / 2 ∨ d ∣ (5 * p + 1) / 2) → ¬(d % 20 = 17 ∨ d % 20 = 19)) →
      (p % 120 = 49 → ∀ d : ℕ, (d ∣ (p + 5) / 2 ∨ d ∣ (5 * p + 1) / 2) →
        ¬(d % 20 = 11 ∨ d % 20 = 13 ∨ d % 20 = 17 ∨ d % 20 = 19)) →
      (∀ d : ℕ, (d ∣ p + 6 ∨ d ∣ 6 * p + 1) → ¬(d % 24 = 17 ∨ d % 24 = 23)) →
      (∀ d : ℕ, (d ∣ 2 * p + 3 ∨ d ∣ 3 * p + 2) → ¬(d % 24 = 19 ∨ d % 24 = 23)) →
      (∀ d : ℕ, (d ∣ p + 6 ∨ d ∣ 6 * p + 1 ∨ d ∣ 2 * p + 3 ∨ d ∣ 3 * p + 2 ∨
                 d ∣ p + 24 ∨ d ∣ 24 * p + 1 ∨ d ∣ p + 48 ∨ d ∣ 48 * p + 1 ∨
                 d ∣ p + 72 ∨ d ∣ 72 * p + 1 ∨ d ∣ p + 144 ∨ d ∣ 144 * p + 1) → d % 24 ≠ 23) →
      HasPosSol p) :
    ∀ n : ℕ, 2 < n → HasStrictSol n := by
  apply hasStrictSol_of_divisor_free_mordell_primes
  intro p hp hm120 hm7 hm11 h11_49 h11_9 h11_36 h13 h17_7 h19_gen h19_1 h19_49 h19_28 h19_140
    hm23 h23_16 h23_72 h31_8 h31_40 hc1 hs3 hs7 hc2 hc3 hc4 hc4_9 hc6
  have hp_pos : 1 ≤ p := hp.pos
  have hp24 : p % 24 = 1 := by
    clear h_km hm7 hm11 h11_49 h11_9 h11_36 h13 h17_7 h19_gen h19_1 h19_49 h19_28 h19_140
      hm23 h23_16 h23_72 h31_8 h31_40 hc1 hs3 hs7 hc2 hc3 hc4 hc4_9 hc6
    omega
  have hp12 : p % 12 = 1 := by omega
  have hp8 : p % 8 = 1 := by omega
  by_cases hs11 : ∃ d : ℕ, (d ∣ (p + 11) / 12 ∨ d ∣ (11 * p + 1) / 12) ∧
      (d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10)
  · obtain ⟨d, hd, hmod⟩ := hs11
    exact hasPosSol_of_dvd_eleven hp12 hmod hd
  by_cases hs15 : ∃ d : ℕ, (d ∣ (p + 15) / 8 ∨ d ∣ (15 * p + 1) / 8) ∧
      (d % 15 = 7 ∨ d % 15 = 13 ∨ d % 15 = 14)
  · obtain ⟨d, hd, hmod⟩ := hs15
    exact hasPosSol_of_dvd_fifteen hp8 hmod hd
  by_cases hs23 : ∃ d : ℕ, (d ∣ (p + 23) / 24 ∨ d ∣ (23 * p + 1) / 24) ∧
      (d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 15 ∨ d % 23 = 17 ∨
       d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22)
  · obtain ⟨d, hd, hmod⟩ := hs23
    exact hasPosSol_of_dvd_twenty_three hp24 hmod hd
  by_cases hc2_k : ∃ d : ℕ, (d ∣ p + 2 ∨ d ∣ 2 * p + 1) ∧ (d % 8 = 5 ∨ d % 8 = 7)
  · obtain ⟨d, hd, hmod⟩ := hc2_k
    exact hasPosSol_of_dvd_c_two_kronecker hp8 hd hmod
  by_cases hc5 : ∃ d : ℕ, (d ∣ p + 5 ∨ d ∣ 5 * p + 1 ∨ d ∣ p + 20 ∨ d ∣ 20 * p + 1 ∨
                            d ∣ p + 100 ∨ d ∣ 100 * p + 1) ∧ d % 20 = 19
  · obtain ⟨d, hd, hmod⟩ := hc5
    exact hasPosSol_of_dvd_c_five hp_pos hd hmod
  by_cases hc5_half : ∃ d : ℕ, (d ∣ (p + 5) / 2 ∨ d ∣ (5 * p + 1) / 2) ∧ (d % 20 = 17 ∨ d % 20 = 19)
  · obtain ⟨d, hd, hmod⟩ := hc5_half
    rcases hm120 with hp120_1 | hp120_49
    · have hp40_1 : p % 40 = 1 := by omega
      exact hasPosSol_of_dvd_five_half_of_mod_40_eq_1 hp40_1 hd hmod
    · have hp40_9 : p % 40 = 9 := by omega
      exact hasPosSol_of_dvd_five_half_of_mod_40_eq_9 hp40_9 hd (Or.inr (Or.inr hmod))
  by_cases hc5_49 : p % 120 = 49 ∧ ∃ d : ℕ, (d ∣ (p + 5) / 2 ∨ d ∣ (5 * p + 1) / 2) ∧
      (d % 20 = 11 ∨ d % 20 = 13 ∨ d % 20 = 17 ∨ d % 20 = 19)
  · obtain ⟨hp120_49, d, hd, hmod⟩ := hc5_49
    have hp40_9 : p % 40 = 9 := by omega
    exact hasPosSol_of_dvd_five_half_of_mod_40_eq_9 hp40_9 hd hmod
  by_cases hc6_1 : ∃ d : ℕ, (d ∣ p + 6 ∨ d ∣ 6 * p + 1) ∧ (d % 24 = 17 ∨ d % 24 = 23)
  · obtain ⟨d, hd, hmod⟩ := hc6_1
    exact hasPosSol_of_dvd_c_six_cofactor hp24 (Or.inl ⟨hd, hmod⟩)
  by_cases hc6_2 : ∃ d : ℕ, (d ∣ 2 * p + 3 ∨ d ∣ 3 * p + 2) ∧ (d % 24 = 19 ∨ d % 24 = 23)
  · obtain ⟨d, hd, hmod⟩ := hc6_2
    exact hasPosSol_of_dvd_c_six_cofactor hp24 (Or.inr ⟨hd, hmod⟩)
  exact h_km p hp hm120 hm7 hm11 h11_49 h11_9 h11_36 h13 h17_7 h19_gen h19_1 h19_49 h19_28 h19_140
    hm23 h23_16 h23_72 h31_8 h31_40 hc1 hs3 hs7
    (fun d hd hmod => hs11 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hs15 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hs23 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hc2_k ⟨d, hd, hmod⟩)
    hc2 hc3 hc4 hc4_9
    (fun d hd hmod => hc5 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hc5_half ⟨d, hd, hmod⟩)
    (fun hp49 d hd hmod => hc5_49 ⟨hp49, d, hd, hmod⟩)
    (fun d hd hmod => hc6_1 ⟨d, hd, hmod⟩)
    (fun d hd hmod => hc6_2 ⟨d, hd, hmod⟩)
    hc6

/-- Master Type II multiplier-shift divisor theorem for `X_k = (n + k) / (4 * m₀)`:
For any `1 ≤ n`, `u ∣ m₀`, `v ∣ m₀` (not even needing `u * v ∣ m₀`), and `d ∣ (n + k) / (4 * m₀)`,
if `k` divides `u * d + v`, `u * d * n + v`, or `v * n + u * d`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_div_four_m₀_X_master {n m₀ k u v d : ℕ} (hn : 1 ≤ n)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hd : 1 ≤ d)
    (hu_dvd : u ∣ m₀) (hv_dvd : v ∣ m₀)
    (hdiv : 4 * m₀ ∣ n + k ∧ d ∣ (n + k) / (4 * m₀))
    (hk_dvd : k ∣ u * d + v ∨ k ∣ u * d * n + v ∨ k ∣ v * n + u * d) :
    HasPosSol n := by
  obtain ⟨u', hu'⟩ := hu_dvd
  obtain ⟨v', hv'⟩ := hv_dvd
  obtain ⟨h4m₀, ⟨q, hq⟩⟩ := hdiv
  have hnk : n + k = 4 * m₀ * (d * q) := by
    have hdiv_eq : 4 * m₀ * ((n + k) / (4 * m₀)) = n + k := Nat.mul_div_cancel' h4m₀
    rw [hq] at hdiv_eq
    exact hdiv_eq.symm
  set c := m₀ * (d * q)
  have hca : c = (u * d) * (u' * q) := by
    dsimp [c]; rw [hu']; ring
  have hcb : c = v * (v' * (d * q)) := by
    dsimp [c]; rw [hv']; ring
  have hd_mod : 4 * c ∣ n + k := ⟨1, by dsimp [c]; linarith⟩
  rcases hk_dvd with h1 | h2 | h3
  · exact hasPosSol_of_dvd_ab_master hn (Nat.mul_pos hu hd) hv hca hcb hd_mod
      (Or.inr (Or.inr (Or.inr h1)))
  · exact hasPosSol_of_dvd_ab_master hn (Nat.mul_pos hu hd) hv hca hcb hd_mod
      (Or.inl h2)
  · exact hasPosSol_of_dvd_ab_master hn (Nat.mul_pos hu hd) hv hca hcb hd_mod
      (Or.inr (Or.inl h3))

/-- Complete Kronecker-symbol `(-15 / d) = -1` divisor theorem for `k = 15`:
For any `n % 120 ∈ {1, 49}` and any divisor `d` of `(n + 15) / 8` or `(15 * n + 1) / 8`,
if `d % 15 ∈ {7, 11, 13, 14}` (all 4 classes with Jacobi symbol `(d / 15) = -1`),
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_fifteen_kronecker {n d : ℕ} (hn120 : n % 120 = 1 ∨ n % 120 = 49)
    (hd : d ∣ (n + 15) / 8 ∨ d ∣ (15 * n + 1) / 8)
    (hmod : d % 15 = 7 ∨ d % 15 = 11 ∨ d % 15 = 13 ∨ d % 15 = 14) :
    HasPosSol n := by
  have hn8 : n % 8 = 1 := by omega
  rcases hmod with hm7 | hm11 | hm13 | hm14
  · exact hasPosSol_of_dvd_fifteen hn8 (Or.inl hm7) hd
  · rcases hd with ⟨q, hq1⟩ | ⟨q, hq2⟩
    · have h8 : 8 * ((n + 15) / 8) = n + 15 := by omega
      have hq_dvd : q ∣ (n + 15) / 8 := ⟨d, by linarith⟩
      have hdq_eq : 8 * (d * q) = n + 15 := by linarith
      have hdq_mul : (d * q) % 15 = ((d % 15) * (q % 15)) % 15 := Nat.mul_mod d q 15
      have h8_mod : (8 * (d * q)) % 15 = (n + 15) % 15 := by rw [hdq_eq]
      rw [hm11] at hdq_mul
      rcases hn120 with h1 | h49
      · exact hasPosSol_of_dvd_fifteen hn8 (Or.inl (by omega)) (Or.inl hq_dvd)
      · exact hasPosSol_of_dvd_fifteen hn8 (Or.inr (Or.inl (by omega))) (Or.inl hq_dvd)
    · have h8 : 8 * ((15 * n + 1) / 8) = 15 * n + 1 := by omega
      have hq_dvd : q ∣ (15 * n + 1) / 8 := ⟨d, by linarith⟩
      have hdq_eq : 8 * (d * q) = 15 * n + 1 := by linarith
      have hdq_mul : (d * q) % 15 = ((d % 15) * (q % 15)) % 15 := Nat.mul_mod d q 15
      have h8_mod : (8 * (d * q)) % 15 = (15 * n + 1) % 15 := by rw [hdq_eq]
      rw [hm11] at hdq_mul
      exact hasPosSol_of_dvd_fifteen hn8 (Or.inl (by omega)) (Or.inr hq_dvd)
  · exact hasPosSol_of_dvd_fifteen hn8 (Or.inr (Or.inl hm13)) hd
  · exact hasPosSol_of_dvd_fifteen hn8 (Or.inr (Or.inr hm14)) hd

/-- Complete `k = 11` QNR divisor theorem for `n % 12 = 1` when `n % 11 ∈ {3, 4, 5, 9}`:
If `d ∣ (n + 11) / 12` and `d % 11 ∈ {2, 6, 7, 8, 10}` (any of the 5 QNRs mod 11),
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_eleven_of_qr {n d : ℕ} (hn12 : n % 12 = 1)
    (hn11 : n % 11 = 3 ∨ n % 11 = 4 ∨ n % 11 = 5 ∨ n % 11 = 9)
    (hd : d ∣ (n + 11) / 12)
    (hmod : d % 11 = 2 ∨ d % 11 = 6 ∨ d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 10) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h12 : 4 * 3 ∣ n + 11 := by omega
  rcases hmod with hm2 | hm6 | hm7 | hm8 | hm10
  · obtain ⟨q, hq⟩ := hd
    have hq_dvd : q ∣ (n + 11) / 12 := ⟨d, by linarith⟩
    have hdq_eq : 12 * (d * q) = n + 11 := by omega
    have hdq_mod : ((d % 11) * (q % 11)) % 11 = n % 11 := by
      rw [← Nat.mul_mod]
      have : (12 * (d * q)) % 11 = (n + 11) % 11 := by rw [hdq_eq]
      omega
    rw [hm2] at hdq_mod
    rcases hn11 with h3 | h4 | h5 | h9
    · rw [h3] at hdq_mod
      exact hasPosSol_of_dvd_eleven hn12 (Or.inl (by omega)) (Or.inl hq_dvd)
    · have hdn : (1 * d * n + 3) % 11 = 0 := by
        have : (1 * d * n) % 11 = 8 := by
          rw [ one_mul, Nat.mul_mod, hm2, h4 ]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 1) (v := 3)
        le_rfl (by decide) hd_pos ⟨3, by ring⟩ ⟨1, by ring⟩ ⟨h12, ⟨q, hq⟩⟩
        (Or.inr (Or.inl ⟨(1 * d * n + 3) / 11, by omega⟩))
    · rw [h5] at hdq_mod
      exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl (by omega))) (Or.inl hq_dvd)
    · rw [h9] at hdq_mod
      exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr (by omega))) (Or.inl hq_dvd)
  · obtain ⟨q, hq⟩ := hd
    have hq_dvd : q ∣ (n + 11) / 12 := ⟨d, by linarith⟩
    have hdq_eq : 12 * (d * q) = n + 11 := by omega
    have hdq_mod : ((d % 11) * (q % 11)) % 11 = n % 11 := by
      rw [← Nat.mul_mod]
      have : (12 * (d * q)) % 11 = (n + 11) % 11 := by rw [hdq_eq]
      omega
    rw [hm6] at hdq_mod
    rcases hn11 with h3 | h4 | h5 | h9
    · have hdn : (3 * d * n + 1) % 11 = 0 := by
        have : (3 * d * n) % 11 = 10 := by
          rw [Nat.mul_assoc, Nat.mul_mod 3 (d * n), Nat.mul_mod d n, hm6, h3]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 3) (v := 1)
        (by decide) le_rfl hd_pos ⟨1, by ring⟩ ⟨3, by ring⟩ ⟨h12, ⟨q, hq⟩⟩
        (Or.inr (Or.inl ⟨(3 * d * n + 1) / 11, by omega⟩))
    · rw [h4] at hdq_mod
      exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl (by omega))) (Or.inl hq_dvd)
    · rw [h5] at hdq_mod
      exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr (by omega))) (Or.inl hq_dvd)
    · rw [h9] at hdq_mod
      exact hasPosSol_of_dvd_eleven hn12 (Or.inl (by omega)) (Or.inl hq_dvd)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inl hm7) (Or.inl hd)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl hm8)) (Or.inl hd)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr hm10)) (Or.inl hd)

/-- Complete `k = 11` divisor theorem for `n % 12 = 1` when `n % 11 ∈ {2, 6}`:
If `d ∣ (n + 11) / 12` and `(n % 11 = 2 ∧ d % 11 ∈ {3, 4, 5, 6, 7, 8, 9, 10})` or
`(n % 11 = 6 ∧ d % 11 ∈ {2, 3, 4, 5, 7, 8, 9, 10})`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_eleven_of_mod_2_or_6 {n d : ℕ} (hn12 : n % 12 = 1)
    (hd : d ∣ (n + 11) / 12)
    (hmod : (n % 11 = 2 ∧ (d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨ d % 11 = 6 ∨
                           d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 9 ∨ d % 11 = 10)) ∨
            (n % 11 = 6 ∧ (d % 11 = 2 ∨ d % 11 = 3 ∨ d % 11 = 4 ∨ d % 11 = 5 ∨
                           d % 11 = 7 ∨ d % 11 = 8 ∨ d % 11 = 9 ∨ d % 11 = 10))) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h12 : 4 * 3 ∣ n + 11 := by omega
  obtain ⟨q, hq⟩ := hd
  have hq_dvd : q ∣ (n + 11) / 12 := ⟨d, by linarith⟩
  have hq_pos : 1 ≤ q := by
    rcases q with _ | q
    · omega
    · omega
  have hdq_eq : 12 * (d * q) = n + 11 := by omega
  have hdq_mod : ((d % 11) * (q % 11)) % 11 = n % 11 := by
    rw [← Nat.mul_mod]
    have : (12 * (d * q)) % 11 = (n + 11) % 11 := by rw [hdq_eq]
    omega
  rcases hmod with ⟨hn2, hm3 | hm4 | hm5 | hm6 | hm7 | hm8 | hm9 | hm10⟩ |
                  ⟨hn6, hm2 | hm3 | hm4 | hm5 | hm7 | hm8 | hm9 | hm10⟩
  · rw [hn2, hm3] at hdq_mod
    exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl (by omega))) (Or.inl hq_dvd)
  · have hdn : (1 * d * n + 3) % 11 = 0 := by
      have : (1 * d * n) % 11 = 8 := by
        rw [one_mul, Nat.mul_mod, hm4, hn2]
      omega
    exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 1) (v := 3)
      le_rfl (by decide) hd_pos ⟨3, by ring⟩ ⟨1, by ring⟩ ⟨h12, ⟨q, hq⟩⟩
      (Or.inr (Or.inl ⟨(1 * d * n + 3) / 11, by omega⟩))
  · rw [hn2, hm5] at hdq_mod
    exact hasPosSol_of_dvd_eleven hn12 (Or.inl (by omega)) (Or.inl hq_dvd)
  · rw [hn2, hm6] at hdq_mod
    have hq4 : q % 11 = 4 := by omega
    have hqn : (1 * q * n + 3) % 11 = 0 := by
      have : (1 * q * n) % 11 = 8 := by
        rw [one_mul, Nat.mul_mod, hq4, hn2]
      omega
    exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 1) (v := 3)
      le_rfl (by decide) hq_pos ⟨3, by ring⟩ ⟨1, by ring⟩ ⟨h12, hq_dvd⟩
      (Or.inr (Or.inl ⟨(1 * q * n + 3) / 11, by omega⟩))
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inl hm7) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl hm8)) (Or.inl ⟨q, hq⟩)
  · rw [hn2, hm9] at hdq_mod
    exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr (by omega))) (Or.inl hq_dvd)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr hm10)) (Or.inl ⟨q, hq⟩)
  · rw [hn6, hm2] at hdq_mod
    have hq3 : q % 11 = 3 := by omega
    have hqn : (3 * q * n + 1) % 11 = 0 := by
      have : (3 * q * n) % 11 = 10 := by
        rw [Nat.mul_assoc, Nat.mul_mod 3 (q * n), Nat.mul_mod q n, hq3, hn6]
      omega
    exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 3) (v := 1)
      (by decide) le_rfl hq_pos ⟨1, by ring⟩ ⟨3, by ring⟩ ⟨h12, hq_dvd⟩
      (Or.inr (Or.inl ⟨(3 * q * n + 1) / 11, by omega⟩))
  · have hdn : (3 * d * n + 1) % 11 = 0 := by
      have : (3 * d * n) % 11 = 10 := by
        rw [Nat.mul_assoc, Nat.mul_mod 3 (d * n), Nat.mul_mod d n, hm3, hn6]
      omega
    exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 3) (v := 1)
      (by decide) le_rfl hd_pos ⟨1, by ring⟩ ⟨3, by ring⟩ ⟨h12, ⟨q, hq⟩⟩
      (Or.inr (Or.inl ⟨(3 * d * n + 1) / 11, by omega⟩))
  · rw [hn6, hm4] at hdq_mod
    exact hasPosSol_of_dvd_eleven hn12 (Or.inl (by omega)) (Or.inl hq_dvd)
  · rw [hn6, hm5] at hdq_mod
    exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr (by omega))) (Or.inl hq_dvd)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inl hm7) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl hm8)) (Or.inl ⟨q, hq⟩)
  · rw [hn6, hm9] at hdq_mod
    exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inl (by omega))) (Or.inl hq_dvd)
  · exact hasPosSol_of_dvd_eleven hn12 (Or.inr (Or.inr hm10)) (Or.inl ⟨q, hq⟩)

/-- Universal Type II quadratic cofactor Bezout lemma:
For `4 * D * (q * r) = n + s`, if `D = a * a' = b * b'` and `s ∣ 4 * a * b * q * q + 1`,
then `HasPosSol n` (with zero coprimality hypotheses, via `a' * r + b * q * n = s * (k * a' * r - b * q)`). -/
theorem hasPosSol_of_dvd_X_quad_cofactor {n s D q r a a' b b' : ℕ} (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b)
    (hDa : D = a * a') (hDb : D = b * b')
    (hX : 4 * (D * (q * r)) = n + s) (hdvd : s ∣ 4 * a * b * q * q + 1) :
    HasPosSol n := by
  obtain ⟨k, hk⟩ := hdvd
  have hD : 1 ≤ D := by rw [hDa]; nlinarith
  have hqr : 1 ≤ q * r := by nlinarith
  have hx : 1 ≤ D * (q * r) := by nlinarith
  have hXa : 4 * (a * a' * (q * r)) = n + s := by rwa [← hDa]
  have hbez : a' * r + b * q * n + s * (b * q) = s * (k * a' * r) := by
    calc a' * r + b * q * n + s * (b * q)
        = a' * r + b * q * (n + s) := by ring
      _ = a' * r + b * q * (4 * (a * a' * (q * r))) := by rw [← hXa]
      _ = (4 * a * b * q * q + 1) * (a' * r) := by ring
      _ = (s * k) * (a' * r) := by rw [hk]
      _ = s * (k * a' * r) := by ring
  have hle : b * q ≤ k * a' * r := by
    have hs_pos : 1 ≤ s := by
      rcases s with _ | s
      · simp at hk
      · omega
    have hle_s : s * (b * q) ≤ s * (k * a' * r) := by omega
    nlinarith
  have hsub : s * (k * a' * r - b * q) + s * (b * q) = s * (k * a' * r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  exact hasPosSol_of_dvd_nx_add (x := D * (q * r)) (s := s) (d₁ := a' * r) (d₂ := b * q * n)
    hn hx (by nlinarith) (Nat.mul_pos (Nat.mul_pos hb hq) hn) hX
    ⟨n * a * q, by rw [hDa]; ring⟩
    ⟨b' * r, by rw [hDb]; ring⟩
    ⟨k * a' * r - b * q, by linarith⟩

/-- Universal Type I quadratic cofactor Bezout lemma:
For `4 * D * (q * r) = s * n + 1`, if `D = a * a' = b * b'` and `s ∣ 4 * a * b * q * q + 1`,
then `HasPosSol n` (with zero coprimality hypotheses, via `a' * r + b * q = s * (k * a' * r - b * q * n)`). -/
theorem hasPosSol_of_dvd_Y_quad_cofactor {n s D q r a a' b b' : ℕ} (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b)
    (hDa : D = a * a') (hDb : D = b * b')
    (hY : 4 * (D * (q * r)) = s * n + 1) (hdvd : s ∣ 4 * a * b * q * q + 1) :
    HasPosSol n := by
  obtain ⟨k, hk⟩ := hdvd
  have hD : 1 ≤ D := by rw [hDa]; nlinarith
  have hqr : 1 ≤ q * r := by nlinarith
  have hN : 1 ≤ D * (q * r) := by nlinarith
  have hYa : 4 * (a * a' * (q * r)) = s * n + 1 := by rwa [← hDa]
  have hbez : a' * r + b * q + s * (b * q * n) = s * (k * a' * r) := by
    calc a' * r + b * q + s * (b * q * n)
        = a' * r + b * q * (s * n + 1) := by ring
      _ = a' * r + b * q * (4 * (a * a' * (q * r))) := by rw [← hYa]
      _ = (4 * a * b * q * q + 1) * (a' * r) := by ring
      _ = (s * k) * (a' * r) := by rw [hk]
      _ = s * (k * a' * r) := by ring
  have hle : b * q * n ≤ k * a' * r := by
    have hs_pos : 1 ≤ s := by
      rcases s with _ | s
      · simp at hk
      · omega
    have hle_s : s * (b * q * n) ≤ s * (k * a' * r) := by omega
    nlinarith
  have hsub : s * (k * a' * r - b * q * n) + s * (b * q * n) = s * (k * a' * r) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  exact hasPosSol_of_dvd_N_add (N := D * (q * r)) (s := s) (d₁ := a' * r) (d₂ := b * q)
    hn hN (by nlinarith) (Nat.mul_pos hb hq) hY
    ⟨a * q, by rw [hDa]; ring⟩
    ⟨b' * r, by rw [hDb]; ring⟩
    ⟨k * a' * r - b * q * n, by linarith⟩

/-- Complete `k = 23` QNR divisor theorem for `n % 48 = 25` (i.e. `n % 24 = 1 ∧ n % 16 = 9`):
If `d ∣ (n + 23) / 48` or `d ∣ (23 * n + 1) / 48` and `d` is any of the 11 QNRs mod 23
(`d % 23 ∈ {5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22}`), then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_twenty_three_of_mod_48 {n d : ℕ} (hn48 : n % 48 = 25)
    (hd : d ∣ (n + 23) / 48 ∨ d ∣ (23 * n + 1) / 48)
    (hmod : d % 23 = 5 ∨ d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 14 ∨ d % 23 = 15 ∨
            d % 23 = 17 ∨ d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hn24 : n % 24 = 1 := by omega
  have hd_pos : 1 ≤ d := by omega
  have h48_1 : 4 * 12 ∣ n + 23 := ⟨(n + 23) / 48, by omega⟩
  have h48_2 : 4 * 12 ∣ 23 * n + 1 := ⟨(23 * n + 1) / 48, by omega⟩
  have hdiv48 : (4 * 12 ∣ n + 23 ∧ d ∣ (n + 23) / (4 * 12)) ∨
                (4 * 12 ∣ 23 * n + 1 ∧ d ∣ (23 * n + 1) / (4 * 12)) := by
    rcases hd with h1 | h2
    · exact Or.inl ⟨h48_1, h1⟩
    · exact Or.inr ⟨h48_2, h2⟩
  have hd24 : d ∣ (n + 23) / 24 ∨ d ∣ (23 * n + 1) / 24 := by
    rcases hd with ⟨q, hq1⟩ | ⟨q, hq2⟩
    · refine Or.inl ⟨2 * q, ?_⟩
      have : d * (2 * q) = 2 * (d * q) := by ring
      omega
    · refine Or.inr ⟨2 * q, ?_⟩
      have : d * (2 * q) = 2 * (d * q) := by ring
      omega
  rcases hmod with hm5 | hm7 | hm10 | hm11 | hm14 | hm15 | hm17 | hm19 | hm20 | hm21 | hm22
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 4) (v := 3) ⟨1, by ring⟩ ⟨(4 * d + 3) / 23, by omega⟩ hdiv48
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inl hm7) hd24
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inl hm10)) hd24
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inl hm11))) hd24
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 3) (v := 4) ⟨1, by ring⟩ ⟨(3 * d + 4) / 23, by omega⟩ hdiv48
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inl hm15)))) hd24
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm17))))) hd24
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm19)))))) hd24
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm20))))))) hd24
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm21)))))))) hd24
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm22)))))))) hd24

/-- Complete `k = 23` QNR divisor theorem for `n % 24 = 1` when `n` is any non-1 QR mod 23:
If `d ∣ (n + 23) / 24` and `d` is any of the 11 QNRs mod 23
(`d % 23 ∈ {5, 7, 10, 11, 14, 15, 17, 19, 20, 21, 22}`), then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_twenty_three_of_qr {n d : ℕ} (hn24 : n % 24 = 1)
    (hn23 : n % 23 = 2 ∨ n % 23 = 3 ∨ n % 23 = 4 ∨ n % 23 = 6 ∨ n % 23 = 8 ∨
            n % 23 = 9 ∨ n % 23 = 12 ∨ n % 23 = 13 ∨ n % 23 = 16 ∨ n % 23 = 18)
    (hd : d ∣ (n + 23) / 24)
    (hmod : d % 23 = 5 ∨ d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 14 ∨ d % 23 = 15 ∨
            d % 23 = 17 ∨ d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h24 : 4 * 6 ∣ n + 23 := ⟨(n + 23) / 24, by omega⟩
  obtain ⟨q, hq⟩ := hd
  have hq_dvd : q ∣ (n + 23) / 24 := ⟨d, by linarith⟩
  have hdq_mod : ((d % 23) * (q % 23)) % 23 = n % 23 := by
    rw [← Nat.mul_mod]
    have hdq_eq : 24 * (d * q) = n + 23 := by omega
    have : (24 * (d * q)) % 23 = (n + 23) % 23 := by rw [hdq_eq]
    omega
  rcases hmod with hm5 | hm7 | hm10 | hm11 | hm14 | hm15 | hm17 | hm19 | hm20 | hm21 | hm22
  · rw [hm5] at hdq_mod
    rcases hn23 with h2 | h3 | h4 | h6 | h8 | h9 | h12 | h13 | h16 | h18
    · have hdn : (2 * d * n + 3) % 23 = 0 := by
        have : (2 * d * n) % 23 = 20 := by
          rw [Nat.mul_assoc, Nat.mul_mod 2 (d * n), Nat.mul_mod d n, hm5, h2]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 2) (v := 3)
        (by decide) (by decide) hd_pos ⟨3, by ring⟩ ⟨2, by ring⟩ ⟨h24, ⟨q, hq⟩⟩
        (Or.inr (Or.inl ⟨(2 * d * n + 3) / 23, by omega⟩))
    all_goals
      refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm5
      omega
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inl hm7) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inl hm10)) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inl hm11))) (Or.inl ⟨q, hq⟩)
  · rw [hm14] at hdq_mod
    rcases hn23 with h2 | h3 | h4 | h6 | h8 | h9 | h12 | h13 | h16 | h18
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · have hdn : (3 * d * n + 2) % 23 = 0 := by
        have : (3 * d * n) % 23 = 21 := by
          rw [Nat.mul_assoc, Nat.mul_mod 3 (d * n), Nat.mul_mod d n, hm14, h12]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 3) (v := 2)
        (by decide) (by decide) hd_pos ⟨2, by ring⟩ ⟨3, by ring⟩ ⟨h24, ⟨q, hq⟩⟩
        (Or.inr (Or.inl ⟨(3 * d * n + 2) / 23, by omega⟩))
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
    · refine hasPosSol_of_dvd_twenty_three hn24 ?_ (Or.inl hq_dvd)
      clear hq hq_dvd h24 hn hd_pos hm14; omega
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inl hm15)))) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm17))))) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm19)))))) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm20))))))) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm21)))))))) (Or.inl ⟨q, hq⟩)
  · exact hasPosSol_of_dvd_twenty_three hn24 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm22)))))))) (Or.inl ⟨q, hq⟩)

/-- `k = 19` divisor theorem for `n % 20 = 1` (which holds for all `n % 120 = 1`):
If `d ∣ (n + 19) / 20` or `d ∣ (19 * n + 1) / 20` with `d % 19 ∈ {14, 15, 18}`,
then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_nineteen_of_mod_20 {n d : ℕ} (hn20 : n % 20 = 1)
    (hd : d ∣ (n + 19) / 20 ∨ d ∣ (19 * n + 1) / 20)
    (hmod : d % 19 = 14 ∨ d % 19 = 15 ∨ d % 19 = 18) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h20_1 : 4 * 5 ∣ n + 19 := by omega
  have h20_2 : 4 * 5 ∣ 19 * n + 1 := by omega
  have hdiv : (4 * 5 ∣ n + 19 ∧ d ∣ (n + 19) / (4 * 5)) ∨
              (4 * 5 ∣ 19 * n + 1 ∧ d ∣ (19 * n + 1) / (4 * 5)) := by
    rcases hd with h1 | h2
    · exact Or.inl ⟨h20_1, h1⟩
    · exact Or.inr ⟨h20_2, h2⟩
  rcases hmod with hm14 | hm15 | hm18
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 5) ⟨1, by ring⟩ ⟨(1 * d + 5) / 19, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 5) (v := 1) ⟨1, by ring⟩ ⟨(5 * d + 1) / 19, by omega⟩ hdiv
  · exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 1) ⟨5, by ring⟩ ⟨(1 * d + 1) / 19, by omega⟩ hdiv

/-- `k = 31` divisor theorem for `n % 8 = 1`:
If `d ∣ (n + 31) / 8` or `d ∣ (31 * n + 1) / 8` with `d % 31 ∈ {15, 29, 30}`,
or `d ∣ (31 * n + 1) / 8` with `d % 31 ∈ {15, 23, 27, 29, 30}`, then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_thirty_one_of_mod_8 {n d : ℕ} (hn8 : n % 8 = 1)
    (hd : ((d ∣ (n + 31) / 8 ∨ d ∣ (31 * n + 1) / 8) ∧ (d % 31 = 15 ∨ d % 31 = 29 ∨ d % 31 = 30)) ∨
          (d ∣ (31 * n + 1) / 8 ∧ (d % 31 = 23 ∨ d % 31 = 27))) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h8_1 : 4 * 2 ∣ n + 31 := by omega
  have h8_2 : 4 * 2 ∣ 31 * n + 1 := by omega
  rcases hd with ⟨hd1, hm15 | hm29 | hm30⟩ | ⟨⟨q, hq⟩, hm23 | hm27⟩
  · have hdiv : (4 * 2 ∣ n + 31 ∧ d ∣ (n + 31) / (4 * 2)) ∨
                (4 * 2 ∣ 31 * n + 1 ∧ d ∣ (31 * n + 1) / (4 * 2)) := by
      rcases hd1 with h1 | h2
      · exact Or.inl ⟨h8_1, h1⟩
      · exact Or.inr ⟨h8_2, h2⟩
    exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 2) (v := 1) ⟨1, by ring⟩ ⟨(2 * d + 1) / 31, by omega⟩ hdiv
  · have hdiv : (4 * 2 ∣ n + 31 ∧ d ∣ (n + 31) / (4 * 2)) ∨
                (4 * 2 ∣ 31 * n + 1 ∧ d ∣ (31 * n + 1) / (4 * 2)) := by
      rcases hd1 with h1 | h2
      · exact Or.inl ⟨h8_1, h1⟩
      · exact Or.inr ⟨h8_2, h2⟩
    exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 2) ⟨1, by ring⟩ ⟨(1 * d + 2) / 31, by omega⟩ hdiv
  · have hdiv : (4 * 2 ∣ n + 31 ∧ d ∣ (n + 31) / (4 * 2)) ∨
                (4 * 2 ∣ 31 * n + 1 ∧ d ∣ (31 * n + 1) / (4 * 2)) := by
      rcases hd1 with h1 | h2
      · exact Or.inl ⟨h8_1, h1⟩
      · exact Or.inr ⟨h8_2, h2⟩
    exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hd_pos
      (u := 1) (v := 1) ⟨2, by ring⟩ ⟨(1 * d + 1) / 31, by omega⟩ hdiv
  · have hq_pos : 1 ≤ q := by
      rcases q with _ | q <;> omega
    have hq_dvd : q ∣ (31 * n + 1) / (4 * 2) := ⟨d, by simpa using (by linarith : (31 * n + 1) / 8 = q * d)⟩
    have hdq_eq : 8 * (d * q) = 31 * n + 1 := by omega
    have hdq_mul : (d * q) % 31 = ((d % 31) * (q % 31)) % 31 := Nat.mul_mod d q 31
    have h8_mod : (8 * (d * q)) % 31 = (31 * n + 1) % 31 := by rw [hdq_eq]
    rw [hm23] at hdq_mul
    exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hq_pos
      (u := 2) (v := 1) ⟨1, by ring⟩ ⟨(2 * q + 1) / 31, by omega⟩ (Or.inr ⟨h8_2, hq_dvd⟩)
  · have hq_pos : 1 ≤ q := by
      rcases q with _ | q <;> omega
    have hq_dvd : q ∣ (31 * n + 1) / (4 * 2) := ⟨d, by simpa using (by linarith : (31 * n + 1) / 8 = q * d)⟩
    have hdq_eq : 8 * (d * q) = 31 * n + 1 := by omega
    have hdq_mul : (d * q) % 31 = ((d % 31) * (q % 31)) % 31 := Nat.mul_mod d q 31
    have h8_mod : (8 * (d * q)) % 31 = (31 * n + 1) % 31 := by rw [hdq_eq]
    rw [hm27] at hdq_mul
    exact hasPosSol_of_dvd_div_four_m₀ hn (by decide) (by decide) hq_pos
      (u := 1) (v := 1) ⟨2, by ring⟩ ⟨(1 * q + 1) / 31, by omega⟩ (Or.inr ⟨h8_2, hq_dvd⟩)

/-- Master Type II quadratic cofactor triple theorem:
For `n % 4 = 1` and `4 * D * (q * r) = n + s` with `D = a * a' = b * b'`,
if `s ∣ 4 * a * b * q * q + 1 ∨ s ∣ n + 4 * a * b * q * q ∨ s ∣ n * n + 4 * a * b * q * q`,
then `HasPosSol n` (with zero coprimality hypotheses). -/
theorem hasPosSol_of_dvd_X_quad_triple {n s D q r a a' b b' : ℕ} (hn4 : n % 4 = 1)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (ha : 1 ≤ a) (ha' : 1 ≤ a') (hb : 1 ≤ b)
    (hDa : D = a * a') (hDb : D = b * b')
    (hX : 4 * (D * (q * r)) = n + s)
    (hdvd : s ∣ 4 * a * b * q * q + 1 ∨ s ∣ n + 4 * a * b * q * q ∨ s ∣ n * n + 4 * a * b * q * q) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  rcases hdvd with h1 | h2 | h3
  · exact hasPosSol_of_dvd_X_quad_cofactor hn hq hr ha ha' hb hDa hDb hX h1
  · have hu : 1 ≤ a * b * q * q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hq) hq
    have huv : (a * b * q * q) * (a' * b') = (D * q) * (D * q) := by
      calc (a * b * q * q) * (a' * b') = (a * a') * (b * b') * q * q := by ring
        _ = D * D * q * q := by rw [← hDa, ← hDb]
        _ = (D * q) * (D * q) := by ring
    have h2' : s ∣ n + 4 * (a * b * q * q) := by convert h2 using 2; ring
    exact hasPosSol_of_dvd_add_four_u_add_n hn4 hu huv h2' ⟨r, by linarith⟩
  · have hu : 1 ≤ a * b * q * q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hq) hq
    have huv : (a * b * q * q) * (a' * b') = (D * q) * (D * q) := by
      calc (a * b * q * q) * (a' * b') = (a * a') * (b * b') * q * q := by ring
        _ = D * D * q * q := by rw [← hDa, ← hDb]
        _ = (D * q) * (D * q) := by ring
    have h3' : s ∣ n * n + 4 * (a * b * q * q) := by convert h3 using 2; ring
    exact hasPosSol_of_dvd_sq_add_four_u_add_n hn4 hu huv h3' ⟨r, by linarith⟩

/-- Complete `k = 23` divisor theorem for `n % 24 = 1` when `n % 23 ∈ {5, 14}`:
If `d ∣ (n + 23) / 24` and `d % 23 ∉ {0, 1, n % 23}` (covering 20 out of 22 non-zero residue
classes mod 23), then `HasPosSol n`. -/
theorem hasPosSol_of_dvd_twenty_three_of_mod_5_or_14 {n d : ℕ} (hn24 : n % 24 = 1)
    (hd : d ∣ (n + 23) / 24) (hd0 : d % 23 ≠ 0) (hd1 : d % 23 ≠ 1)
    (hn23 : (n % 23 = 5 ∧ d % 23 ≠ 5) ∨ (n % 23 = 14 ∧ d % 23 ≠ 14)) :
    HasPosSol n := by
  have hn : 1 ≤ n := by omega
  have hd_pos : 1 ≤ d := by omega
  have h24 : 4 * 6 ∣ n + 23 := ⟨(n + 23) / 24, by omega⟩
  obtain ⟨q, hq⟩ := hd
  have hq_pos : 1 ≤ q := by
    rcases q with _ | q <;> omega
  have hq_dvd : q ∣ (n + 23) / 24 := ⟨d, by linarith⟩
  have hdq_mod : ((d % 23) * (q % 23)) % 23 = n % 23 := by
    rw [← Nat.mul_mod]
    have hdq_eq : 24 * (d * q) = n + 23 := by omega
    have : (24 * (d * q)) % 23 = (n + 23) % 23 := by rw [hdq_eq]
    omega
  rcases hn23 with ⟨hn5, hd5⟩ | ⟨hn14, hd14⟩
  · rw [hn5] at hdq_mod
    have hcases : (d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 15 ∨ d % 23 = 17 ∨
                   d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22) ∨
                  (d % 23 = 3 ∨ d % 23 = 4 ∨ d % 23 = 6 ∨ d % 23 = 8 ∨ d % 23 = 9 ∨
                   d % 23 = 12 ∨ d % 23 = 13 ∨ d % 23 = 16 ∨ d % 23 = 18) ∨
                  d % 23 = 2 ∨ d % 23 = 14 := by
      clear hq hq_dvd h24 hn hd_pos hq_pos hn24 hn5 hdq_mod
      omega
    rcases hcases with hd_s0 | hd_qr | hd2 | hd14
    · exact hasPosSol_of_dvd_twenty_three hn24 hd_s0 (Or.inl ⟨q, hq⟩)
    · have hq_s0 : q % 23 = 7 ∨ q % 23 = 10 ∨ q % 23 = 11 ∨ q % 23 = 15 ∨ q % 23 = 17 ∨
                   q % 23 = 19 ∨ q % 23 = 20 ∨ q % 23 = 21 ∨ q % 23 = 22 := by
        clear hq hq_dvd h24 hn hd_pos hq_pos hn24 hn5 hd0 hd1 hd5
        rcases hd_qr with h | h | h | h | h | h | h | h | h <;> { rw [h] at hdq_mod; omega }
      exact hasPosSol_of_dvd_twenty_three hn24 hq_s0 (Or.inl hq_dvd)
    · have hdn : (2 * d * n + 3) % 23 = 0 := by
        have : (2 * d * n) % 23 = 20 := by
          rw [Nat.mul_assoc, Nat.mul_mod 2 (d * n), Nat.mul_mod d n, hd2, hn5]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 2) (v := 3)
        (by decide) (by decide) hd_pos ⟨3, by ring⟩ ⟨2, by ring⟩ ⟨h24, ⟨q, hq⟩⟩
        (Or.inr (Or.inl ⟨(2 * d * n + 3) / 23, by omega⟩))
    · rw [hd14] at hdq_mod
      have hq2 : q % 23 = 2 := by
        clear hq hq_dvd h24 hn hd_pos hq_pos hn24 hn5 hd0 hd1 hd5 hd14
        omega
      have hqn : (2 * q * n + 3) % 23 = 0 := by
        have : (2 * q * n) % 23 = 20 := by
          rw [Nat.mul_assoc, Nat.mul_mod 2 (q * n), Nat.mul_mod q n, hq2, hn5]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 2) (v := 3)
        (by decide) (by decide) hq_pos ⟨3, by ring⟩ ⟨2, by ring⟩ ⟨h24, hq_dvd⟩
        (Or.inr (Or.inl ⟨(2 * q * n + 3) / 23, by omega⟩))
  · rw [hn14] at hdq_mod
    have hcases : (d % 23 = 7 ∨ d % 23 = 10 ∨ d % 23 = 11 ∨ d % 23 = 15 ∨ d % 23 = 17 ∨
                   d % 23 = 19 ∨ d % 23 = 20 ∨ d % 23 = 21 ∨ d % 23 = 22) ∨
                  (d % 23 = 2 ∨ d % 23 = 3 ∨ d % 23 = 4 ∨ d % 23 = 6 ∨ d % 23 = 8 ∨
                   d % 23 = 9 ∨ d % 23 = 13 ∨ d % 23 = 16 ∨ d % 23 = 18) ∨
                  d % 23 = 12 ∨ d % 23 = 5 := by
      clear hq hq_dvd h24 hn hd_pos hq_pos hn24 hn14 hdq_mod
      omega
    rcases hcases with hd_s0 | hd_qr | hd12 | hd5
    · exact hasPosSol_of_dvd_twenty_three hn24 hd_s0 (Or.inl ⟨q, hq⟩)
    · have hq_s0 : q % 23 = 7 ∨ q % 23 = 10 ∨ q % 23 = 11 ∨ q % 23 = 15 ∨ q % 23 = 17 ∨
                   q % 23 = 19 ∨ q % 23 = 20 ∨ q % 23 = 21 ∨ q % 23 = 22 := by
        clear hq hq_dvd h24 hn hd_pos hq_pos hn24 hn14 hd0 hd1 hd14
        rcases hd_qr with h | h | h | h | h | h | h | h | h <;> { rw [h] at hdq_mod; omega }
      exact hasPosSol_of_dvd_twenty_three hn24 hq_s0 (Or.inl hq_dvd)
    · have hdn : (3 * d * n + 2) % 23 = 0 := by
        have : (3 * d * n) % 23 = 21 := by
          rw [Nat.mul_assoc, Nat.mul_mod 3 (d * n), Nat.mul_mod d n, hd12, hn14]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 3) (v := 2)
        (by decide) (by decide) hd_pos ⟨2, by ring⟩ ⟨3, by ring⟩ ⟨h24, ⟨q, hq⟩⟩
        (Or.inr (Or.inl ⟨(3 * d * n + 2) / 23, by omega⟩))
    · rw [hd5] at hdq_mod
      have hq12 : q % 23 = 12 := by
        clear hq hq_dvd h24 hn hd_pos hq_pos hn24 hn14 hd0 hd1 hd14 hd5
        omega
      have hqn : (3 * q * n + 2) % 23 = 0 := by
        have : (3 * q * n) % 23 = 21 := by
          rw [Nat.mul_assoc, Nat.mul_mod 3 (q * n), Nat.mul_mod q n, hq12, hn14]
        omega
      exact hasPosSol_of_dvd_div_four_m₀_X_master hn (u := 3) (v := 2)
        (by decide) (by decide) hq_pos ⟨2, by ring⟩ ⟨3, by ring⟩ ⟨h24, hq_dvd⟩
        (Or.inr (Or.inl ⟨(3 * q * n + 2) / 23, by omega⟩))

end Erdos242
