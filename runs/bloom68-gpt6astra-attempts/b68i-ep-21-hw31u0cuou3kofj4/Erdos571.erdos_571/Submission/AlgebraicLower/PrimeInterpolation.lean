import Mathlib

/-! Bertrand interpolation for the host sizes 2p^b. -/
namespace Erdos571Lower

/-- All sufficiently large integers lie within a fixed multiplicative factor
of a prime-field host size, with an arbitrary prescribed lower prime cutoff. -/
theorem exists_prime_host_scale (b Q : ℕ) (hb : 0 < b) (n : ℕ)
    (hn : 2 * (2 * (Q + 1)) ^ b ≤ n) :
    ∃ p, Nat.Prime p ∧ Q ≤ p ∧ 2 * p ^ b ≤ n ∧ n ≤ (2 * 4 ^ b) * p ^ b := by
  let R := Nat.nthRoot b (n / 2)
  have hR : 2 * (Q + 1) ≤ R := by
    apply (Nat.le_nthRoot_iff (by omega)).mpr
    omega
  let k := R / 2
  have hk : Q + 1 ≤ k := by omega
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have hpR : p ≤ R := by omega
    have hpw := (Nat.pow_le_pow_left hpR b).trans
      (Nat.pow_nthRoot_le (Or.inl (by omega : b ≠ 0)) : R ^ b ≤ n / 2)
    omega
  · have hnR := Nat.lt_pow_nthRoot_add_one (by omega : b ≠ 0) (n / 2)
    change n / 2 < (R + 1) ^ b at hnR
    have hRp : R + 1 ≤ 4 * p := by omega
    have hpow := Nat.pow_le_pow_left hRp b
    have hn' : n ≤ 2 * (4 * p) ^ b := by omega
    simpa only [mul_pow, mul_assoc] using hn'

end Erdos571Lower
