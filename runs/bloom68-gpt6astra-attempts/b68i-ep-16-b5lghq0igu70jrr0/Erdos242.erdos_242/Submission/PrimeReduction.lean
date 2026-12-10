import Submission.ExactCriterion

/-!
# Complete reduction to primes congruent to 1 modulo 24

Independent of `Submission.Spec`. We reuse `Erdos242Exact.D`, definitionally
`∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
  (4 / n : ℚ) = 1 / x + 1 / y + 1 / z`.

Every other residue class (for `n > 2`) has an explicit positive, strictly
ordered construction. Positive multiples inherit solutions. Taking a prime
divisor of an odd integer therefore leaves exactly primes `p % 24 = 1`.
Even integers are handled separately: the reduction never assumes `D 2`,
which is false.

Main interfaces in namespace `Erdos242PrimeReduction`:
* `all_D_iff_prime_one_mod_twenty_four`: the exact reduction using `D`;
* `all_D_iff_prime_divisorCriterion`: the exact reduction using the full
  necessary-and-sufficient criterion from `ExactCriterion`;
* `strictES_of_prime_divisorCriterion`: a direct, definitionally matching
  constructor for the original universally quantified statement.

No existence assertion for the remaining primes is assumed or proved here.
-/

namespace Erdos242PrimeReduction

open Erdos242Exact

/-- Scaling all three denominators preserves positivity and strict order. -/
theorem D_mul {n : ℕ} (h : D n) (m : ℕ) (hm : 0 < m) : D (m * n) := by
  obtain ⟨x, y, z, hx, hxy, hyz, he⟩ := h
  refine ⟨m * x, m * y, m * z, by nlinarith,
    Nat.mul_lt_mul_of_pos_left hxy hm, Nat.mul_lt_mul_of_pos_left hyz hm, ?_⟩
  push_cast
  calc
    4 / ((m : ℚ) * n) = (4 / n) / m := by ring
    _ = (1 / (x : ℚ) + 1 / y + 1 / z) / m := by rw [he]
    _ = 1 / ((m : ℚ) * x) + 1 / ((m : ℚ) * y) +
        1 / ((m : ℚ) * z) := by ring

/-- Inheritance from any divisor, provided the target integer is positive. -/
theorem D_of_dvd {d n : ℕ} (hn : 0 < n) (hdn : d ∣ n) (hd : D d) : D n := by
  obtain ⟨m, rfl⟩ := hdn
  have hm : 0 < m := by
    by_contra h
    have : m = 0 := by omega
    simp [this] at hn
  simpa only [Nat.mul_comm] using D_mul hd m hm

/-- For `n = 2*m > 2`, use `(m, m+1, m*(m+1))`. -/
theorem D_even (m : ℕ) (hm : 1 < m) : D (2 * m) := by
  refine ⟨m, m + 1, m * (m + 1), by omega, by omega, ?_, ?_⟩
  · nlinarith
  · have hm0 : (m : ℚ) ≠ 0 := by positivity
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- Every even integer greater than two is handled without using `D 2`. -/
theorem D_of_even {n : ℕ} (hn : 2 < n) (h : 2 ∣ n) : D n := by
  obtain ⟨m, rfl⟩ := h
  exact D_even m (by omega)

/-- For `n = 3*m > 0`, use `(m, 4*m, 12*m)`. -/
theorem D_three_mul (m : ℕ) (hm : 0 < m) : D (3 * m) := by
  have h3 : D 3 :=
    ⟨1, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
  simpa only [Nat.mul_comm] using D_mul h3 m hm

/-- Positive multiples of three, including three itself. -/
theorem D_of_three_dvd {n : ℕ} (hn : 0 < n) (h : 3 ∣ n) : D n := by
  obtain ⟨m, rfl⟩ := h
  exact D_three_mul m (by omega)

/-- For `n = 4*k+3`, put `a=k+1`, `b=n*a` and use `(a, b+1, b*(b+1))`. -/
theorem D_three_mod_four (k : ℕ) : D (4 * k + 3) := by
  let a := k + 1
  let b := (4 * k + 3) * a
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hb : 2 ≤ b := by dsimp [a, b]; nlinarith
  refine ⟨a, b + 1, b * (b + 1), ha, by omega, ?_, ?_⟩
  · nlinarith
  · dsimp [a, b]
    push_cast
    field_simp
    ring

/-- For `n = 3*k+2`, `k ≥ 1`, use `(k+1, n, n*(k+1))`.
The excluded value `k=0` is precisely the exceptional integer two. -/
theorem D_two_mod_three (k : ℕ) (hk : 1 ≤ k) : D (3 * k + 2) := by
  refine ⟨k + 1, 3 * k + 2, (3 * k + 2) * (k + 1), by omega,
    by omega, ?_, ?_⟩
  · nlinarith
  · push_cast
    field_simp
    ring

/-- For `n = 8*k+5`, use `(2*(k+1), n*(k+1), 2*n*(k+1))`. -/
theorem D_five_mod_eight (k : ℕ) : D (8 * k + 5) := by
  refine ⟨2 * (k + 1), (8 * k + 5) * (k + 1),
    2 * ((8 * k + 5) * (k + 1)), by omega, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · push_cast
    field_simp
    ring

/-- The explicit constructions cover every residue class other than `1 mod 24`.
This result is valid for composite integers as well as primes. -/
theorem D_of_not_one_mod_twenty_four {n : ℕ} (hn : 2 < n)
    (hmod : n % 24 ≠ 1) : D n := by
  by_cases h2 : n % 2 = 0
  · exact D_of_even hn (Nat.dvd_of_mod_eq_zero h2)
  by_cases h3 : n % 3 = 0
  · exact D_of_three_dvd (by omega) (Nat.dvd_of_mod_eq_zero h3)
  by_cases h32 : n % 3 = 2
  · have hrep : n = 3 * (n / 3) + 2 := by omega
    have hk : 1 ≤ n / 3 := by omega
    rw [hrep]
    exact D_two_mod_three (n / 3) hk
  by_cases h43 : n % 4 = 3
  · have hrep : n = 4 * (n / 4) + 3 := by omega
    rw [hrep]
    exact D_three_mod_four (n / 4)
  by_cases h85 : n % 8 = 5
  · have hrep : n = 8 * (n / 8) + 5 := by omega
    rw [hrep]
    exact D_five_mod_eight (n / 8)
  exfalso
  apply hmod
  omega

/-- The prime-factor reduction in a local form: only remaining prime divisors
of this particular integer need certificates. -/
theorem D_of_prime_divisors {n : ℕ} (hn : 2 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p % 24 = 1 → D p) : D n := by
  by_cases heven : 2 ∣ n
  · exact D_of_even hn heven
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact heven hpn
  have hplt : 2 < p := by have := hp.two_le; omega
  apply D_of_dvd (by omega) hpn
  by_cases hpm : p % 24 = 1
  · exact h p hp hpn hpm
  · exact D_of_not_one_mod_twenty_four hplt hpm

/-- Exact universal reduction to strict solutions at primes `1 mod 24`. -/
theorem all_D_iff_prime_one_mod_twenty_four :
    (∀ n : ℕ, 2 < n → D n) ↔
      (∀ p : ℕ, p.Prime → p % 24 = 1 → D p) := by
  constructor
  · intro h p hp hpm
    exact h p (by have := hp.two_le; omega)
  · intro h n hn
    exact D_of_prime_divisors hn (fun p hp _ hpm => h p hp hpm)

/-- Exact universal reduction to the full positive divisor criterion.
In particular this is an equivalence, not just a sufficient subfamily. -/
theorem all_D_iff_prime_divisorCriterion :
    (∀ n : ℕ, 2 < n → D n) ↔
      (∀ p : ℕ, p.Prime → p % 24 = 1 → DivisorCriterion p) := by
  rw [all_D_iff_prime_one_mod_twenty_four]
  constructor
  · intro h p hp hpm
    exact (D_iff_divisorCriterion hp (by omega)).mp (h p hp hpm)
  · intro h p hp hpm
    exact (D_iff_divisorCriterion hp (by omega)).mpr (h p hp hpm)

/-- A future proof of just the remaining prime-existence assertion completes
the original strict statement with no change to its predicate. -/
theorem strictES_of_prime_divisorCriterion
    (h : ∀ p : ℕ, p.Prime → p % 24 = 1 → DivisorCriterion p)
    (n : ℕ) (hn : 2 < n) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z :=
  (all_D_iff_prime_divisorCriterion.mpr h) n hn

/-- Two really must be excluded from the universal strict statement. -/
theorem not_D_two : ¬ D 2 := by
  rintro ⟨x, y, z, hx, hxy, hyz, he⟩
  have hxq : (1 : ℚ) ≤ x := by exact_mod_cast hx
  have hyq : (2 : ℚ) ≤ y := by exact_mod_cast (show 2 ≤ y by omega)
  have hzq : (3 : ℚ) ≤ z := by exact_mod_cast (show 3 ≤ z by omega)
  have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1) hxq
  have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hyq
  have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3) hzq
  norm_num at he h1 h2 h3
  linarith

end Erdos242PrimeReduction
