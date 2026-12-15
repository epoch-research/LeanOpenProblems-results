import Mathlib

/-!
Finite prime-exponent and correction identities used in the subpower-kernel
truncation.  This module proves no analytic sieve or asymptotic and does not
import the admitted specification.
-/

open Finset

namespace Erdos975SubpowerTruncation975

/-- An exponent occurring in a `k`-full number is controlled by its floored
`k`th-power exponent. -/
theorem kfull_exponent_bound (e k : ℕ) (hk : 0 < k) (he : k ≤ e) :
    e ≤ (2 * k - 1) * (e / k) := by
  have hq : 1 ≤ e / k := Nat.div_pos he hk
  have hrem : e % k ≤ k - 1 := by
    have h := Nat.mod_lt e hk
    omega
  have hmul : k - 1 ≤ (k - 1) * (e / k) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (k - 1) hq
  have hsplit : e % k + k * (e / k) = e := Nat.mod_add_div e k
  have hcoef : 2 * k - 1 = k + (k - 1) := by omega
  rw [hcoef, add_mul]
  omega

/-- Every nonzero prime exponent of `t` is at least `k`. -/
def KFull (k t : ℕ) : Prop :=
  ∀ p : ℕ, 0 < t.factorization p → k ≤ t.factorization p

/-- A `k`-full divisor divides the `(2k-1)`st power of the maximal `k`th
power base.  This remains valid when it shares primes with its cofactor. -/
theorem kfull_dvd_power_kernel (k t m : ℕ) (hk : 0 < k)
    (ht : t ≠ 0) (hm : m ≠ 0) (hfull : KFull k t) (hdiv : t ∣ m) :
    t ∣ (Nat.floorRoot k m) ^ (2 * k - 1) := by
  have hb : Nat.floorRoot k m ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by omega, hm⟩
  apply (Nat.factorization_le_iff_dvd ht (pow_ne_zero _ hb)).mp
  intro p
  have hle : t.factorization p ≤ m.factorization p :=
    (Nat.factorization_le_iff_dvd ht hm).mpr hdiv p
  have heq : ((Nat.floorRoot k m) ^ (2 * k - 1)).factorization p =
      (2 * k - 1) * (m.factorization p / k) := by
    simp only [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
      Nat.factorization_floorRoot, Finsupp.floorDiv_apply]
    rfl
  rw [heq]
  by_cases hp : t.factorization p = 0
  · simp [hp]
  · have hk' : k ≤ t.factorization p := hfull p (by omega)
    exact (kfull_exponent_bound _ k hk hk').trans
      (Nat.mul_le_mul_left _ (Nat.div_le_div_right hle))

/-- The numerical version of the previous divisibility statement. -/
theorem kfull_le_power_kernel (k t m : ℕ) (hk : 0 < k)
    (ht : t ≠ 0) (hm : m ≠ 0) (hfull : KFull k t) (hdiv : t ∣ m) :
    t ≤ (Nat.floorRoot k m) ^ (2 * k - 1) := by
  have hb : Nat.floorRoot k m ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by omega, hm⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (pow_ne_zero _ hb))
    (kfull_dvd_power_kernel k t m hk ht hm hfull hdiv)

/-- The local correction factor at a prime exponent. -/
def localCorrection (k j : ℕ) : ℚ :=
  if j = 0 then 1 else if k ≤ j then (1 : ℚ) / k else 0

/-- Exact sum of the local corrections from exponent zero through `e`. -/
theorem sum_localCorrection (k e : ℕ) (hk : 0 < k) :
    ∑ j ∈ range (e + 1), localCorrection k j =
      1 + ((e + 1 - k : ℕ) : ℚ) / k := by
  induction e with
  | zero =>
      have hh : 1 - k = 0 := by omega
      simp [localCorrection, hh]
  | succ e ih =>
      rw [show Nat.succ e + 1 = (e + 1) + 1 by omega, sum_range_succ, ih]
      by_cases h : k ≤ e + 1
      · have hsub : e + 1 + 1 - k = (e + 1 - k) + 1 := by omega
        have hne : e + 1 ≠ 0 := by omega
        simp only [localCorrection, hne, if_false, h, if_true, hsub,
          Nat.cast_add, Nat.cast_one]
        ring
      · have hsub1 : e + 1 - k = 0 := by omega
        have hsub2 : e + 1 + 1 - k = 0 := by omega
        simp [localCorrection, h, hsub1, hsub2]

/-- Exact local prime-power divisor correction, with rational coefficients. -/
theorem prime_power_correction (k e : ℕ) (hk : 0 < k) :
    ((e + 1 : ℕ) : ℚ) =
      ((min (e + 1) k : ℕ) : ℚ) *
        (∑ j ∈ range (e + 1), localCorrection k j) := by
  rw [sum_localCorrection k e hk]
  by_cases h : e + 1 ≤ k
  · rw [min_eq_left h]
    have hsub : e + 1 - k = 0 := by omega
    simp [hsub]
  · have h' : k ≤ e + 1 := by omega
    rw [min_eq_right h', Nat.cast_sub h']
    have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp
    ring

/-- A block of quotient--remainder exponents contributes exactly the
original divisor count.  The first summand is the residual exponent and
all following blocks have size `k`. -/
theorem capped_residue_sum (k q r : ℕ) (hk : 0 < k) (hr : r < k) :
    ∑ j ∈ range (q + 1), min (k * j + r + 1) k = k * q + r + 1 := by
  induction q with
  | zero =>
      have h : r + 1 ≤ k := by omega
      simp [min_eq_left h]
  | succ q ih =>
      rw [show Nat.succ q + 1 = (q + 1) + 1 by omega, sum_range_succ, ih]
      have h : k ≤ k * (q + 1) + r + 1 := by nlinarith
      rw [min_eq_right h]
      nlinarith

#print axioms capped_residue_sum
#print axioms kfull_exponent_bound
#print axioms kfull_dvd_power_kernel
#print axioms kfull_le_power_kernel
#print axioms sum_localCorrection
#print axioms prime_power_correction

end Erdos975SubpowerTruncation975
