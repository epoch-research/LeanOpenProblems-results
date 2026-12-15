import FormalConjecturesUtil

/-!
# Reductions and Sufficient Criteria for Erdős Problem 242

This module develops structural reductions and sufficient algebraic criteria for the
Erdős–Straus conjecture (`Erdos242.erdos_242`): for every integer $n > 2$, there exist
positive integers $1 \le x < y < z$ such that
$$\frac{4}{n} = \frac{1}{x} + \frac{1}{y} + \frac{1}{z}.$$

## Main results

1. **Even reduction** (`erdos_242_two_mul`, `erdos_242_even`): explicit witness
   $(m, m + 1, m(m + 1))$ for $n = 2m$ with $m \ge 2$.
2. **Scaling lemmas** (`erdos_242_scale`, `erdos_242_of_dvd`): multiplying a valid witness
   $(x, y, z)$ for $d$ by $m > 0$ yields a valid witness for $dm$.
3. **Prime congruences modulo $24$**:
   - `erdos_242_three`: explicit witness $(1, 4, 12)$ for $p = 3$.
   - `erdos_242_mod_four_eq_three`: witness for $p \equiv 3 \pmod 4$.
   - `erdos_242_mod_three_eq_two`: witness for $p > 2$ with $p \equiv 2 \pmod 3$.
   - `erdos_242_mod_eight_eq_five`: witness for $p \equiv 5 \pmod 8$.
4. **Automatic distinctness & sorting for primes $p \equiv 1 \pmod 4$**
   (`pairwise_ne_of_prime_mod_four_eq_one`, `strict_mono_of_prime_mod_four_eq_one`):
   any positive integer solution $(x, y, z)$ to $4/p = 1/x + 1/y + 1/z$ for a prime
   $p \equiv 1 \pmod 4$ automatically has pairwise distinct denominators and therefore sorts
   to a strictly increasing solution $1 \le x' < y' < z'$.
5. **Master reduction** (`erdos_242_of_prime_mod_24_eq_one`): reduces Erdős Problem 242 for
   all $n > 2$ to unsorted positive witnesses for primes $p \equiv 1 \pmod{24}$.
6. **Zero-GCD sufficient criteria** (`exists_pos_of_divisor_criterion`,
   `exists_pos_of_abcd_left`, `exists_pos_of_abcd_right`, `exists_pos_of_hyperbola`,
   `exists_pos_of_hyperbola_dvd`, `exists_pos_of_type_one`, `exists_pos_of_type_two`).
-/

namespace Erdos242

/- Section 0: Denominator-clearing equivalence in `ℚ` -/

/-- For positive natural numbers `n, x, y, z`, the Egyptian fraction equation
`(4 / n : ℚ) = 1 / x + 1 / y + 1 / z` is equivalent to the polynomial identity
`4 * x * y * z = n * (y * z + x * z + x * y)` in `ℕ`. -/
theorem four_div_eq_iff {n x y z : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (4 / n : ℚ) = 1 / x + 1 / y + 1 / z ↔
      4 * x * y * z = n * (y * z + x * z + x * y) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hy' : (y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  constructor
  · intro h
    have hq : (4 * (x : ℚ) * y * z) = n * (y * z + x * z + x * y) := by
      field_simp at h
      linarith
    exact_mod_cast hq
  · intro h
    have hq : (4 * (x : ℚ) * y * z) = n * (y * z + x * z + x * y) := by
      exact_mod_cast h
    field_simp
    linarith

/- Section 1: Even reduction -/

/-- For `m ≥ 2`, `4 / (2 * m) = 1 / m + 1 / (m + 1) + 1 / (m * (m + 1))` with
`1 ≤ m < m + 1 < m * (m + 1)`. -/
theorem erdos_242_two_mul (m : ℕ) (hm : 2 ≤ m) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / (2 * m : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z := by
  refine ⟨m, m + 1, m * (m + 1), by omega, by omega, by nlinarith, ?_⟩
  rw [four_div_eq_iff (by omega) (by omega) (by omega) (by positivity)]
  ring

/-- Even reduction: every even integer `n > 2` satisfies Erdős Problem 242. -/
theorem erdos_242_even (n : ℕ) (hn : 2 < n) (h2 : 2 ∣ n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨m, rfl⟩ := h2
  exact erdos_242_two_mul m (by omega)

/- Section 2: Scaling lemmas -/

/-- Scaling lemma: if `(x, y, z)` solves `4 / d = 1 / x + 1 / y + 1 / z` with
`1 ≤ x < y < z`, then `(x * m, y * m, z * m)` solves it for `d * m` whenever `0 < m`. -/
theorem erdos_242_scale {d x y z m : ℕ}
    (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (heq : (4 / d : ℚ) = 1 / x + 1 / y + 1 / z) (hm : 0 < m) :
    1 ≤ x * m ∧ x * m < y * m ∧ y * m < z * m ∧
      (4 / (d * m : ℕ) : ℚ) = 1 / (x * m : ℕ) + 1 / (y * m : ℕ) + 1 / (z * m : ℕ) := by
  refine ⟨Nat.mul_pos hx hm, Nat.mul_lt_mul_of_pos_right hxy hm,
    Nat.mul_lt_mul_of_pos_right hyz hm, ?_⟩
  push_cast
  calc
    (4 : ℚ) / ((d : ℚ) * m) = (4 / (d : ℚ)) * (m : ℚ)⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv, mul_assoc]
    _ = (1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) * (m : ℚ)⁻¹ := by rw [heq]
    _ = 1 / ((x : ℚ) * m) + 1 / ((y : ℚ) * m) + 1 / ((z : ℚ) * m) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- Divisibility reduction: if `d ∣ n` with `0 < n` and Erdős 242 holds for `d`, then
Erdős 242 holds for `n`. -/
theorem erdos_242_of_dvd {d n : ℕ} (hdvd : d ∣ n) (hn : 0 < n)
    (hd : ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / d : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)
  obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := hd
  exact ⟨x * m, y * m, z * m, erdos_242_scale hx hxy hyz heq hm⟩

/- Section 3: Prime congruences modulo 24 -/

/-- Explicit witness for `p = 3`: `4 / 3 = 1 / 1 + 1 / 4 + 1 / 12`. -/
theorem erdos_242_three :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / (3 : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z :=
  ⟨1, 4, 12, by norm_num⟩

/-- Witness for `p % 4 = 3`: with `k = (p + 1) / 4`, we have `4 * k = p + 1` and
`(x, y, z) = (k, k * p + 1, k * p * (k * p + 1))`. -/
theorem erdos_242_mod_four_eq_three (p : ℕ) (hp : p % 4 = 3) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  let k : ℕ := (p + 1) / 4
  have hk : 4 * k = p + 1 := by omega
  have hk_pos : 1 ≤ k := by omega
  have hp3 : 3 ≤ p := by omega
  have hkp : 3 ≤ k * p := by nlinarith
  refine ⟨k, k * p + 1, k * p * (k * p + 1), hk_pos, by nlinarith, by nlinarith, ?_⟩
  rw [four_div_eq_iff (by omega) (by omega) (by positivity) (by positivity)]
  calc
    4 * k * (k * p + 1) * (k * p * (k * p + 1))
      = (p + 1) * (k * p + 1) * (k * p * (k * p + 1)) := by rw [hk]
    _ = p * ((k * p + 1) * (k * p * (k * p + 1)) +
          k * (k * p * (k * p + 1)) + k * (k * p + 1)) := by ring

/-- Witness for `p > 2` with `p % 3 = 2` (hence `p ≥ 5`): with `k = (p + 1) / 3`,
we have `3 * k = p + 1` and `(x, y, z) = (k, p, k * p)`. -/
theorem erdos_242_mod_three_eq_two (p : ℕ) (hp_gt : 2 < p) (hp : p % 3 = 2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  let k : ℕ := (p + 1) / 3
  have hp5 : 5 ≤ p := by omega
  have hk : 3 * k = p + 1 := by omega
  have hk2 : 2 ≤ k := by omega
  refine ⟨k, p, k * p, by omega, by omega, by nlinarith, ?_⟩
  rw [four_div_eq_iff (by omega) (by omega) (by omega) (by positivity)]
  calc
    4 * k * p * (k * p) = (3 * k + k) * (k * p ^ 2) := by ring
    _ = (p + 1 + k) * (k * p ^ 2) := by rw [hk]
    _ = p * (p * (k * p) + k * (k * p) + k * p) := by ring

/-- Witness for `p % 8 = 5` (hence `p ≥ 5`): with `k = (p + 3) / 8`,
we have `8 * k = p + 3` and `(x, y, z) = (2 * k, k * p, 2 * k * p)`. -/
theorem erdos_242_mod_eight_eq_five (p : ℕ) (hp : p % 8 = 5) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  let k : ℕ := (p + 3) / 8
  have hp5 : 5 ≤ p := by omega
  have hk : 8 * k = p + 3 := by omega
  have hk1 : 1 ≤ k := by omega
  refine ⟨2 * k, k * p, 2 * k * p, by omega, by nlinarith, by nlinarith, ?_⟩
  rw [four_div_eq_iff (by omega) (by omega) (by positivity) (by positivity)]
  calc
    4 * (2 * k) * (k * p) * (2 * k * p) = (8 * k) * (2 * k ^ 2 * p ^ 2) := by ring
    _ = (p + 3) * (2 * k ^ 2 * p ^ 2) := by rw [hk]
    _ = p * (k * p * (2 * k * p) + 2 * k * (2 * k * p) + 2 * k * (k * p)) := by ring

/- Section 4: Automatic distinctness & sorting for primes `p % 4 = 1` -/

/-- No prime `p ≡ 1 (mod 4)` admits a representation `4 / p = 2 / x + 1 / z` with
positive integers `x, z`. -/
theorem not_two_div_add_one_div_of_prime_mod_four_eq_one
    {p x z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hx : 0 < x) (hz : 0 < z)
    (heq : (4 / p : ℚ) = 2 / x + 1 / z) : False := by
  have hp_pos : 0 < p := hp.pos
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hx' : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hz' : (z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  have hnat : 4 * x * z = 2 * p * z + p * x := by
    have hq : (4 * (x : ℚ) * z) = 2 * p * z + p * x := by
      field_simp at heq
      linarith
    exact_mod_cast hq
  have hx_bound : p < 2 * x := by nlinarith
  have hz_bound : p < 4 * z := by nlinarith
  let u : ℕ := 2 * x - p
  let v : ℕ := 4 * z - p
  have hu : 2 * x = p + u := by omega
  have hv : 4 * z = p + v := by omega
  have huv : u * v = p ^ 2 := by
    have hmul : (p + u) * (p + v) = p * (p + v) + p * (p + u) := by
      calc
        (p + u) * (p + v) = (2 * x) * (4 * z) := by rw [← hu, ← hv]
        _ = 2 * (4 * x * z) := by ring
        _ = 2 * (2 * p * z + p * x) := by rw [hnat]
        _ = p * (4 * z) + p * (2 * x) := by ring
        _ = p * (p + v) + p * (p + u) := by rw [hu, hv]
    nlinarith
  have hv_dvd : v ∣ p ^ 2 := ⟨u, by rw [← huv, mul_comm]⟩
  obtain ⟨i, hi, hv_eq⟩ := (Nat.dvd_prime_pow hp).mp hv_dvd
  interval_cases i
  · simp only [pow_zero] at hv_eq
    omega
  · simp only [pow_one] at hv_eq
    omega
  · have hp2_mod : (p ^ 2) % 4 = 1 := by
      rw [sq, Nat.mul_mod, hp4]
    omega

/-- If `p` is prime with `p % 4 = 1` and `(4 / p : ℚ) = 1 / x + 1 / y + 1 / z` for positive
natural numbers `x, y, z`, then `x, y, z` are automatically pairwise distinct. -/
theorem pairwise_ne_of_prime_mod_four_eq_one
    {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine not_two_div_add_one_div_of_prime_mod_four_eq_one hp hp4 hx hz ?_
    rw [heq]
    ring
  · rintro rfl
    refine not_two_div_add_one_div_of_prime_mod_four_eq_one hp hp4 hy hx ?_
    rw [heq]
    ring
  · rintro rfl
    refine not_two_div_add_one_div_of_prime_mod_four_eq_one hp hp4 hx hy ?_
    rw [heq]
    ring

/-- Sorting any pairwise distinct positive triple `(x, y, z)` preserves `1 / x + 1 / y + 1 / z`
and yields `1 ≤ x' < y' < z'`. -/
theorem sort_three_pos_distinct {x y z : ℕ} {q : ℚ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (heq : q = 1 / x + 1 / y + 1 / z) :
    ∃ x' y' z' : ℕ, 1 ≤ x' ∧ x' < y' ∧ y' < z' ∧
      q = 1 / x' + 1 / y' + 1 / z' := by
  rcases lt_trichotomy x y with hxy_lt | rfl | hyx_lt
  · rcases lt_trichotomy y z with hyz_lt | rfl | hzy_lt
    · exact ⟨x, y, z, hx, hxy_lt, hyz_lt, heq⟩
    · exact absurd rfl hyz
    · rcases lt_trichotomy x z with hxz_lt | rfl | hzx_lt
      · exact ⟨x, z, y, hx, hxz_lt, hzy_lt, by rw [heq]; ring⟩
      · exact absurd rfl hxz
      · exact ⟨z, x, y, hz, hzx_lt, hxy_lt, by rw [heq]; ring⟩
  · exact absurd rfl hxy
  · rcases lt_trichotomy x z with hxz_lt | rfl | hzx_lt
    · exact ⟨y, x, z, hy, hyx_lt, hxz_lt, by rw [heq]; ring⟩
    · exact absurd rfl hxz
    · rcases lt_trichotomy y z with hyz_lt | rfl | hzy_lt
      · exact ⟨y, z, x, hy, hyz_lt, hzx_lt, by rw [heq]; ring⟩
      · exact absurd rfl hyz
      · exact ⟨z, y, x, hz, hzy_lt, hyx_lt, by rw [heq]; ring⟩

/-- Automatic distinctness and sorting for primes `p % 4 = 1`: any positive witness
`(x, y, z)` to `4 / p = 1 / x + 1 / y + 1 / z` sorts to `1 ≤ x' < y' < z'`. -/
theorem strict_mono_of_prime_mod_four_eq_one
    {p x y z : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : (4 / p : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x' y' z' : ℕ, 1 ≤ x' ∧ x' < y' ∧ y' < z' ∧
      (4 / p : ℚ) = 1 / x' + 1 / y' + 1 / z' := by
  obtain ⟨hxy, hyz, hxz⟩ := pairwise_ne_of_prime_mod_four_eq_one hp hp4 hx hy hz heq
  exact sort_three_pos_distinct hx hy hz hxy hyz hxz heq

/- Section 5: Master Reduction Theorem -/

/-- Master reduction theorem for Erdős Problem 242: to prove Erdős–Straus for all `n > 2`,
it suffices to exhibit positive (not necessarily distinct or ordered) witnesses `(x, y, z)`
for primes `p ≡ 1 (mod 24)`. -/
theorem erdos_242_of_prime_mod_24_eq_one
    (hprime : ∀ p : ℕ, p.Prime → p % 24 = 1 →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        (4 / p : ℚ) = 1 / x + 1 / y + 1 / z)
    (n : ℕ) (hn : 2 < n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  by_cases h2 : 2 ∣ n
  · exact erdos_242_even n hn h2
  · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hp_ne_two : p ≠ 2 := fun h_eq => h2 (h_eq ▸ hp_dvd)
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne_two
    refine erdos_242_of_dvd hp_dvd (by omega) ?_
    by_cases hp3_eq : p = 3
    · subst hp3_eq
      exact erdos_242_three
    · have hp_not_dvd_3 : ¬ 3 ∣ p := fun h3 =>
        hp3_eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3).symm
      have hp_mod_3_ne : p % 3 ≠ 0 := fun h0 =>
        hp_not_dvd_3 (Nat.dvd_of_mod_eq_zero h0)
      have hp_gt_2 : 2 < p := by
        have := hp.two_le
        omega
      have hcases : p % 4 = 3 ∨ p % 3 = 2 ∨ p % 8 = 5 ∨ p % 24 = 1 := by omega
      rcases hcases with h4 | h3 | h8 | h24
      · exact erdos_242_mod_four_eq_three p h4
      · exact erdos_242_mod_three_eq_two p hp_gt_2 h3
      · exact erdos_242_mod_eight_eq_five p h8
      · obtain ⟨x, y, z, hx, hy, hz, heq⟩ := hprime p hp h24
        exact strict_mono_of_prime_mod_four_eq_one hp (by omega) hx hy hz heq

/- Section 6: Zero-GCD Sufficient Criteria -/

/-- Sufficient criterion from the `abcd` identity `4 * a * b * c * d = p * (a + b) + c`,
using witness `(b * c * d, a * c * d, a * b * d * p)`. -/
theorem exists_pos_of_abcd_left {p a b c d : ℕ} (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : 4 * a * b * c * d = p * (a + b) + c) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hx : 0 < b * c * d := by positivity
  have hy : 0 < a * c * d := by positivity
  have hz : 0 < a * b * d * p := by positivity
  refine ⟨b * c * d, a * c * d, a * b * d * p, hx, hy, hz, ?_⟩
  rw [four_div_eq_iff hp hx hy hz]
  calc
    4 * (b * c * d) * (a * c * d) * (a * b * d * p)
      = (4 * a * b * c * d) * (a * b * c * d ^ 2 * p) := by ring
    _ = (p * (a + b) + c) * (a * b * c * d ^ 2 * p) := by rw [h]
    _ = p * (a * c * d * (a * b * d * p) + b * c * d * (a * b * d * p) +
          b * c * d * (a * c * d)) := by ring

/-- Sufficient criterion from the `abcd` identity `4 * a * b * c * d = a + b + p * c`,
using witness `(b * c * d * p, a * c * d * p, a * b * d)`. -/
theorem exists_pos_of_abcd_right {p a b c d : ℕ} (hp : 0 < p)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : 4 * a * b * c * d = a + b + p * c) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hx : 0 < b * c * d * p := by positivity
  have hy : 0 < a * c * d * p := by positivity
  have hz : 0 < a * b * d := by positivity
  refine ⟨b * c * d * p, a * c * d * p, a * b * d, hx, hy, hz, ?_⟩
  rw [four_div_eq_iff hp hx hy hz]
  calc
    4 * (b * c * d * p) * (a * c * d * p) * (a * b * d)
      = (4 * a * b * c * d) * (a * b * c * d ^ 2 * p ^ 2) := by ring
    _ = (a + b + p * c) * (a * b * c * d ^ 2 * p ^ 2) := by rw [h]
    _ = p * (a * c * d * p * (a * b * d) + b * c * d * p * (a * b * d) +
          b * c * d * p * (a * c * d * p)) := by ring

/-- Hyperbola identity criterion: if `p < 4 * x` and `M = 4 * x - p` satisfies
`(M * y - p * x) * (M * z - p * x) = (p * x) ^ 2` in `ℤ` for positive `x, y, z`,
then `(4 / p : ℚ) = 1 / x + 1 / y + 1 / z`. -/
theorem exists_pos_of_hyperbola {p x y z : ℕ} (hp : 0 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hM : p < 4 * x)
    (h : ((4 * (x : ℤ) - p) * y - p * x) * ((4 * (x : ℤ) - p) * z - p * x) =
      ((p : ℤ) * x) ^ 2) :
    ∃ x' y' z' : ℕ, 0 < x' ∧ 0 < y' ∧ 0 < z' ∧
      (4 / p : ℚ) = 1 / x' + 1 / y' + 1 / z' := by
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [four_div_eq_iff hp hx hy hz]
  have hM_pos : (0 : ℤ) < 4 * (x : ℤ) - p := by omega
  have hmul : (4 * (x : ℤ) - p) *
      (4 * (x : ℤ) * y * z - (p : ℤ) * (y * z + x * z + x * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hmul with hM0 | hzero
  · omega
  · have h_int : 4 * (x : ℤ) * y * z = (p : ℤ) * (y * z + x * z + x * y) := by linarith
    exact_mod_cast h_int

/-- Divisor-of-square hyperbola criterion: if `p < 4 * x` and `u * v = (p * x) ^ 2` with
`4 * x - p ∣ p * x + u` and `4 * x - p ∣ p * x + v`, then `4 / p` is a sum of three unit
fractions. -/
theorem exists_pos_of_hyperbola_dvd {p x u v : ℕ} (hp : 0 < p) (hx : 0 < x)
    (hM : p < 4 * x) (huv : u * v = (p * x) ^ 2)
    (hu : 4 * x - p ∣ p * x + u) (hv : 4 * x - p ∣ p * x + v) :
    ∃ x' y' z' : ℕ, 0 < x' ∧ 0 < y' ∧ 0 < z' ∧
      (4 / p : ℚ) = 1 / x' + 1 / y' + 1 / z' := by
  obtain ⟨y, hy_eq⟩ := hu
  obtain ⟨z, hz_eq⟩ := hv
  have hpx : 0 < p * x := Nat.mul_pos hp hx
  have hy_pos : 0 < y := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hy_eq; omega)
  have hz_pos : 0 < z := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hz_eq; omega)
  refine exists_pos_of_hyperbola hp hx hy_pos hz_pos hM ?_
  have hy_z : (p : ℤ) * x + u = (4 * (x : ℤ) - p) * y := by
    zify [hM.le] at hy_eq
    linarith
  have hz_z : (p : ℤ) * x + v = (4 * (x : ℤ) - p) * z := by
    zify [hM.le] at hz_eq
    linarith
  have hy_int : (4 * (x : ℤ) - p) * y - p * x = u := by linarith
  have hz_int : (4 * (x : ℤ) - p) * z - p * x = v := by linarith
  rw [hy_int, hz_int]
  have huv_int : (u : ℤ) * v = ((p : ℤ) * x) ^ 2 := by exact_mod_cast huv
  exact huv_int

/-- **One-Line Divisor Criterion**: for `p % 4 = 1` and `j > 0`, if `d₁` and `d₂` divide
`p * ((p - 1) / 4 + j)` and `(4 * j - 1) ∣ (d₁ + d₂)`, then `4 / p` is a sum of three
positive unit fractions. -/
theorem exists_pos_of_divisor_criterion {p j d₁ d₂ : ℕ} (hp4 : p % 4 = 1) (hj : 0 < j)
    (hd₁ : d₁ ∣ p * ((p - 1) / 4 + j)) (hd₂ : d₂ ∣ p * ((p - 1) / 4 + j))
    (hm : 4 * j - 1 ∣ d₁ + d₂) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hp : 0 < p := by omega
  let x : ℕ := (p - 1) / 4 + j
  let M : ℕ := 4 * j - 1
  have hx : 0 < x := by omega
  have hM : 0 < M := by omega
  have h4x : 4 * x = p + M := by omega
  have hpx_pos : 0 < p * x := Nat.mul_pos hp hx
  obtain ⟨q₁, hq₁⟩ := hd₁
  obtain ⟨q₂, hq₂⟩ := hd₂
  obtain ⟨k, hk⟩ := hm
  have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq₁; omega)
  have hq₁_pos : 0 < q₁ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq₁; omega)
  have hq₂_pos : 0 < q₂ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq₂; omega)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hk; omega)
  have hy : 0 < q₁ * k := Nat.mul_pos hq₁_pos hk_pos
  have hz : 0 < q₂ * k := Nat.mul_pos hq₂_pos hk_pos
  refine ⟨x, q₁ * k, q₂ * k, hx, hy, hz, ?_⟩
  rw [four_div_eq_iff hp hx hy hz]
  calc
    4 * x * (q₁ * k) * (q₂ * k)
      = (p + M) * q₁ * q₂ * k ^ 2 := by rw [h4x]; ring
    _ = p * q₁ * q₂ * k ^ 2 + (M * k) * q₁ * q₂ * k := by ring
    _ = p * q₁ * q₂ * k ^ 2 + (d₁ + d₂) * q₁ * q₂ * k := by rw [← hk]
    _ = p * q₁ * q₂ * k ^ 2 + (d₁ * q₁) * q₂ * k + (d₂ * q₂) * q₁ * k := by ring
    _ = p * q₁ * q₂ * k ^ 2 + (p * x) * q₂ * k + (p * x) * q₁ * k := by rw [← hq₁, ← hq₂]
    _ = p * (q₁ * k * (q₂ * k) + x * (q₂ * k) + x * (q₁ * k)) := by ring

/-- **Type I (`a = 1`) Continuant Criterion**: if `0 < c`, `e % 4 = 3`, `f % 4 = 3`, and
`c * e * f = p + c + f`, then `4 / p` is a sum of three positive unit fractions. -/
theorem exists_pos_of_type_one {p c e f : ℕ} (hc : 0 < c) (he : e % 4 = 3) (hf : f % 4 = 3)
    (h : c * e * f = p + c + f) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have he3 : 3 ≤ e := by omega
  have hf3 : 3 ≤ f := by omega
  have hef_mod : (e * f) % 4 = 1 := by
    rw [Nat.mul_mod, he, hf]
  have hcef_mod : (c * (e * f)) % 4 = c % 4 := by
    rw [Nat.mul_mod, hef_mod, Nat.mul_one, Nat.mod_mod]
  have hp4 : p % 4 = 1 := by
    have h_assoc : c * (e * f) = p + c + f := by linarith
    omega
  let j : ℕ := (f + 1) / 4
  have hj : 0 < j := by omega
  have hM : 4 * j - 1 = f := by omega
  let k : ℕ := (e * f - 1) / 4
  have hef_ge : 1 ≤ e * f := by nlinarith
  have hk4 : 4 * k + 1 = e * f := by omega
  have hx_eq : (p - 1) / 4 + j = c * k := by
    have h4x : 4 * ((p - 1) / 4 + j) = p + f := by omega
    have h4ck_c : 4 * (c * k) + c = p + c + f := by
      calc
        4 * (c * k) + c = c * (4 * k + 1) := by ring
        _ = c * (e * f) := by rw [hk4]
        _ = c * e * f := by ring
        _ = p + c + f := h
    omega
  refine exists_pos_of_divisor_criterion (d₁ := p) (d₂ := c) hp4 hj ?_ ?_ ?_
  · exact dvd_mul_right p _
  · rw [hx_eq]
    exact ⟨p * k, by ring⟩
  · rw [hM]
    refine ⟨c * e - 1, ?_⟩
    have hce : 1 ≤ c * e := by nlinarith
    zify [hce]
    have h_int : (c : ℤ) * e * f = p + c + f := by exact_mod_cast h
    linarith

/-- **Type II (`Φ_II`) Criterion**: if `0 < p`, `0 < a`, `0 < c`, `0 < d`, `0 < e`, and
`(4 * a * c * d - 1) * e = p + 4 * a ^ 2 * d`, then `4 / p` is a sum of three positive
unit fractions. -/
theorem exists_pos_of_type_two {p a c d e : ℕ} (hp : 0 < p)
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h : (4 * a * c * d - 1) * e = p + 4 * a ^ 2 * d) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 / p : ℚ) = 1 / x + 1 / y + 1 / z := by
  have hacd_pos : 0 < 4 * a * c * d := by positivity
  have hacd_sub : (4 * a * c * d - 1) + 1 = 4 * a * c * d := by omega
  have hexp : 4 * a * c * d * e = p + 4 * a ^ 2 * d + e := by
    calc
      4 * a * c * d * e = ((4 * a * c * d - 1) + 1) * e := by rw [hacd_sub]
      _ = (4 * a * c * d - 1) * e + e := by ring
      _ = p + 4 * a ^ 2 * d + e := by rw [h]
  have ha_lt_ce : a < c * e := by
    by_contra hle
    have hle' : c * e ≤ a := Nat.le_of_not_lt hle
    have h1 : 4 * a * d * (c * e) ≤ 4 * a * d * a :=
      Nat.mul_le_mul_left (4 * a * d) hle'
    nlinarith
  let b : ℕ := c * e - a
  have hb : 0 < b := by omega
  have hab : a + b = c * e := by omega
  have h4abd : 4 * a * b * d = p + e := by
    have : 4 * a * d * (a + b) = 4 * a * c * d * e := by
      rw [hab]
      ring
    nlinarith
  refine exists_pos_of_abcd_right hp ha hb hc hd ?_
  calc
    4 * a * b * c * d = (4 * a * b * d) * c := by ring
    _ = (p + e) * c := by rw [h4abd]
    _ = c * e + p * c := by ring
    _ = a + b + p * c := by rw [hab]

end Erdos242
