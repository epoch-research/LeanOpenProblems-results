import Mathlib

/-!
# Digit parameters and their budgets

For fixed `C ≥ 1`, the factor `4 * plen n + 1` in the radix enforces the
required divisibility. Its contribution to the counting bounds is controlled
by comparing a fixed power of `n` (depending on `C`) with `2 ^ n`.
-/

namespace E138

open Filter

/-- Length of the progressions. -/
def plen (n : ℕ) : ℕ := n ^ 20

/-- Number of digit positions. -/
def places (C n : ℕ) : ℕ := C * n ^ 10

/-- Digit base, a multiple of the row modulus. -/
def radix (n : ℕ) : ℕ := (4 * plen n + 1) * 2 ^ (n ^ 10)

/-- Number of integers represented by the digits. -/
def size (C n : ℕ) : ℕ := radix n ^ places C n

/-- Upper bound on the sum of squared digits. -/
def cap (C n : ℕ) : ℕ := places C n * radix n ^ 2

private theorem eventually_pow_le_two_pow (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, n ^ e ≤ 2 ^ n := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) e (by norm_num : 1 < (2 : ℝ))
  filter_upwards [h.eventuallyLE] with n hn
  have hreal : (n : ℝ) ^ e ≤ (2 : ℝ) ^ n := by simpa using hn
  exact_mod_cast hreal

/-- Raising the radix sandwich to the number of places gives the size bounds. -/
private theorem size_bounds {C k r b d : ℕ} (hk : 0 < k) (hdr : d * r = C * k)
    (hlo : 2 ^ d ≤ b) (hhi : b ≤ 2 ^ (2 * d)) :
    2 ^ (C * k) ≤ b ^ r ∧ 2 * (b ^ r) ^ 2 ≤ 2 ^ ((8 * C + 8) * k) := by
  constructor
  · rw [← hdr, pow_mul]
    exact Nat.pow_le_pow_left hlo r
  · have hs : b ^ r ≤ 2 ^ (2 * (C * k)) := by
      rw [← hdr, ← mul_assoc, pow_mul]
      exact Nat.pow_le_pow_left hhi r
    calc
      2 * (b ^ r) ^ 2 ≤ 2 ^ 1 * (2 ^ (2 * (C * k))) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hs 2)
      _ = 2 ^ (1 + 2 * (C * k) * 2) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul, mul_assoc 8 C k]; omega)

/-- Bound the radius at the finer scale `2 ^ (5*d)` before taking the fourth
power. Merely using the target bound `2 ^ (n*d)` here would lose too much. -/
private theorem cap_bounds {r b d n : ℕ} (hn : 64 ≤ n) (hd : 0 < d)
    (hr : r ≤ 2 ^ d) (hb : b ≤ 2 ^ (2 * d)) :
    r * b ^ 2 ≤ 2 ^ (n * d) ∧ (10 * (r * b ^ 2) + 10) ^ 4 ≤ 2 ^ (n * d) := by
  have hR : r * b ^ 2 ≤ 2 ^ (5 * d) := calc
    _ ≤ 2 ^ d * (2 ^ (2 * d)) ^ 2 := Nat.mul_le_mul hr (Nat.pow_le_pow_left hb 2)
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hlin : 10 * (r * b ^ 2) + 10 ≤ 2 ^ (10 * d) := calc
    _ ≤ 32 * 2 ^ (5 * d) := by have := Nat.two_pow_pos (5 * d); omega
    _ = 2 ^ (5 + 5 * d) := (pow_add 2 5 (5 * d)).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · exact hR.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d (by omega)))
  · calc
      _ ≤ (2 ^ (10 * d)) ^ 4 := Nat.pow_le_pow_left hlin 4
      _ = 2 ^ (40 * d) := by rw [← pow_mul]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d (by omega))

/-- For every fixed positive `C`, the digit parameters eventually satisfy the
basic constraints, the two size bounds, and the three counting budgets. -/
theorem eventually_params (C : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let k := plen n
      let r := places C n
      let b := radix n
      let R := cap C n
      64 ≤ n ∧ 0 < r ∧ 2 ≤ b ∧ (4 * k + 1) ∣ b ∧
        2 ^ (C * k) ≤ b ^ r ∧ 2 * (b ^ r) ^ 2 ≤ 2 ^ ((8 * C + 8) * k) ∧
        (k + 2) ^ (9 * r) ≤ 2 ^ (n ^ 11) ∧ R ≤ 2 ^ (n ^ 11) ∧
        (4 * k + 1) ^ r * (10 * R + 10) ^ 4 ≤ 2 ^ (3 * n ^ 11) := by
  filter_upwards [eventually_ge_atTop (64 : ℕ), eventually_ge_atTop C,
    eventually_pow_le_two_pow (21 * (9 * C))] with n hn hCn hpoly
  let d := n ^ 10
  let k := plen n
  let r := places C n
  let b := radix n
  let q := 4 * k + 1
  have hnpos : 0 < n := by omega
  have hd : 0 < d := pow_pos hnpos 10
  have hk : 0 < k := pow_pos hnpos 20
  have hqpos : 0 < q := Nat.succ_pos _
  have hnd : n * d = n ^ 11 := (pow_succ' n 10).symm
  -- Both the modulus and the number of places fit under `n*k = n^21`.
  have hq : q ≤ n * k := calc
    _ ≤ 5 * k := by dsimp only [q]; omega
    _ ≤ _ := Nat.mul_le_mul_right k (by omega)
  have hr : r ≤ n * k := Nat.mul_le_mul hCn (Nat.pow_le_pow_right hnpos (by decide : 10 ≤ 20))
  have hpoly' : (n * k) ^ (9 * C) ≤ 2 ^ n := by
    rwa [show n * k = n ^ 21 from (pow_succ' n 20).symm, ← pow_mul]
  have hsmall : n * k ≤ 2 ^ d := (Nat.le_self_pow (by omega : 9 * C ≠ 0) _).trans
    (hpoly'.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 10 ≠ 0) n)))
  -- Sandwich the base between two dyadic powers on the `d` scale.
  have hb₁ : 2 ^ d ≤ b := Nat.le_mul_of_pos_left _ hqpos
  have hb₂ : b ≤ 2 ^ (2 * d) := calc
    _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ (hq.trans hsmall)
    _ = _ := by rw [← pow_add, two_mul]
  have hdr : d * r = C * k := by dsimp only [d, r, places, k, plen]; ring
  obtain ⟨hlo, hhi⟩ := size_bounds hk hdr hb₁ hb₂
  obtain ⟨hcap, hfour⟩ := cap_bounds hn hd (hr.trans hsmall) hb₂
  rw [hnd] at hcap hfour
  -- Pay `9*C` powers of the modulus with `2^n`, then raise to `d`.
  have hwords : q ^ (9 * r) ≤ 2 ^ (n ^ 11) := calc
    _ = (q ^ (9 * C)) ^ d := by simp only [r, places, d, ← pow_mul, mul_assoc]
    _ ≤ (2 ^ n) ^ d := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hq _).trans hpoly') d
    _ = _ := by rw [← pow_mul, hnd]
  refine ⟨hn, Nat.mul_pos hC hd, (Nat.le_self_pow hd.ne' 2).trans hb₁,
    ⟨2 ^ d, rfl⟩, hlo, hhi, ?_, hcap, ?_⟩
  · exact (Nat.pow_le_pow_left (show k + 2 ≤ q by dsimp only [q]; omega) _).trans hwords
  · have hrows : q ^ r ≤ 2 ^ (n ^ 11) :=
      (Nat.pow_le_pow_right hqpos (by omega : r ≤ 9 * r)).trans hwords
    calc
      _ ≤ 2 ^ (n ^ 11) * 2 ^ (n ^ 11) := Nat.mul_le_mul hrows hfour
      _ = 2 ^ (n ^ 11 + n ^ 11) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end E138
