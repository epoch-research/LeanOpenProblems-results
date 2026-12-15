import Mathlib

/-!
Finite arithmetic for excluding high prime powers from a rough core.
No polynomial estimate or asymptotic is asserted here, and the specification
is not imported.
-/

namespace Erdos975RoughPower975

open scoped ArithmeticFunction.Omega
open ArithmeticFunction

/-- Divisibility by a prime `k`th power forces at least `k` prime factors,
counted with multiplicity. -/
theorem prime_pow_dvd_omega_lower (p k r : ℕ) (hp : p.Prime) (hr : r ≠ 0)
    (hdiv : p ^ k ∣ r) : k ≤ Ω r := by
  obtain ⟨a, rfl⟩ := hdiv
  have ha : a ≠ 0 := by
    intro h
    apply hr
    simp [h]
  rw [cardFactors_mul (pow_ne_zero k hp.ne_zero) ha,
    cardFactors_apply_prime_pow hp]
  omega

/-- If the total number of prime factors is at most `k`, the presence of a
prime `k`th power forces the whole integer to be that prime power. -/
theorem eq_prime_pow_of_omega_le (p k r : ℕ) (hp : p.Prime) (hr : r ≠ 0)
    (hdiv : p ^ k ∣ r) (hcount : Ω r ≤ k) : r = p ^ k := by
  obtain ⟨a, rfl⟩ := hdiv
  have ha : a ≠ 0 := by
    intro h
    apply hr
    simp [h]
  have hzero : Ω a = 0 := by
    rw [cardFactors_mul (pow_ne_zero k hp.ne_zero) ha,
      cardFactors_apply_prime_pow hp] at hcount
    omega
  have haone : a = 1 := (cardFactors_eq_zero_iff_eq_zero_or_one.mp hzero).resolve_left ha
  simp [haone]

/-- On a nonzero integer with at most `k` prime factors, the `k`th-power
condition is equivalent to being the pure `k`th power. -/
theorem prime_pow_dvd_iff_eq_of_omega_le (p k r : ℕ) (hp : p.Prime)
    (hr : r ≠ 0) (hcount : Ω r ≤ k) : p ^ k ∣ r ↔ r = p ^ k := by
  constructor
  · intro hdiv
    exact eq_prime_pow_of_omega_le p k r hp hr hdiv hcount
  · rintro rfl
    exact dvd_refl _

/-- If a prime `k`th power does not divide a nonzero integer, the prime's
exponent in its factorization is strictly below `k`. -/
theorem exponent_lt_of_not_prime_pow_dvd (p k r : ℕ) (hp : p.Prime)
    (hr : r ≠ 0) (hnot : ¬ p ^ k ∣ r) : r.factorization p < k := by
  by_contra h
  exact hnot ((hp.pow_dvd_iff_le_factorization hr).2 (Nat.le_of_not_gt h))

/-- Once a high prime-power event is excluded, every relevant prime exponent
is below the selected threshold. -/
theorem all_exponents_lt_of_no_high_power (r k : ℕ) (hr : r ≠ 0)
    (hnot : ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ r) :
    ∀ p : ℕ, p.Prime → r.factorization p < k := by
  intro p hp
  exact exponent_lt_of_not_prime_pow_dvd p k r hp hr (hnot p hp)

#print axioms prime_pow_dvd_omega_lower
#print axioms eq_prime_pow_of_omega_le
#print axioms prime_pow_dvd_iff_eq_of_omega_le
#print axioms exponent_lt_of_not_prime_pow_dvd
#print axioms all_exponents_lt_of_no_high_power

end Erdos975RoughPower975
