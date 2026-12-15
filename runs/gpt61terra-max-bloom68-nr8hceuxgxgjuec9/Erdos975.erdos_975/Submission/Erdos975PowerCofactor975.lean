import Mathlib

/-!
Finite bookkeeping for a small-cofactor perfect-power count.  This module
contains no curve estimate, root-mean estimate, or polynomial asymptotic and
imports no declaration from the specification.
-/

namespace Erdos975PowerCofactor975

/-- A large power factor in a bounded polynomial-size integer forces a
corresponding upper bound on the cofactor.  The result is stated without a
primality assumption and with an arbitrary integer power threshold. -/
theorem cofactor_power_bound (a b n C d k t : ℕ)
    (hn : 0 < n) (hb : n ^ t ≤ b) (ht : t * k ≤ d)
    (hsize : a * b ^ k ≤ C * n ^ d) :
    a ≤ C * n ^ (d - t * k) := by
  have hpow : n ^ (t * k) ≤ b ^ k := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hb k
  have hcross : a * n ^ (t * k) ≤
      (C * n ^ (d - t * k)) * n ^ (t * k) := by
    calc
      a * n ^ (t * k) ≤ a * b ^ k := Nat.mul_le_mul_left a hpow
      _ ≤ C * n ^ d := hsize
      _ = (C * n ^ (d - t * k)) * n ^ (t * k) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel ht]
  exact Nat.le_of_mul_le_mul_right hcross (pow_pos hn _)

/-- Counting an input once when it admits a cofactor/power representation is
bounded by counting every representation.  The bound allows an arbitrary
nonnegative natural weight on the input and arbitrary finite ranges. -/
theorem weighted_event_le_representations (s t u : Finset ℕ)
    (F w : ℕ → ℕ) (k : ℕ) :
    (∑ n ∈ s, if ∃ q ∈ t, ∃ b ∈ u, F n = q * b ^ k then w n else 0) ≤
      ∑ q ∈ t, ∑ b ∈ u, ∑ n ∈ s,
        if F n = q * b ^ k then w n else 0 := by
  classical
  calc
    (∑ n ∈ s, if ∃ q ∈ t, ∃ b ∈ u, F n = q * b ^ k then w n else 0) ≤
        ∑ n ∈ s, ∑ q ∈ t, ∑ b ∈ u,
          if F n = q * b ^ k then w n else 0 := by
            apply Finset.sum_le_sum
            intro n hn
            by_cases h : ∃ q ∈ t, ∃ b ∈ u, F n = q * b ^ k
            · simp only [if_pos h]
              obtain ⟨q, hq, b, hb, heq⟩ := h
              calc
                w n = (if F n = q * b ^ k then w n else 0) := by simp [heq]
                _ ≤ ∑ b ∈ u, if F n = q * b ^ k then w n else 0 := by
                  apply Finset.single_le_sum
                    (f := fun b => if F n = q * b ^ k then w n else 0)
                  · intro x hx
                    exact Nat.zero_le _
                  · exact hb
                _ ≤ ∑ q ∈ t, ∑ b ∈ u,
                    if F n = q * b ^ k then w n else 0 := by
                  apply Finset.single_le_sum
                    (f := fun q => ∑ b ∈ u, if F n = q * b ^ k then w n else 0)
                  · intro x hx
                    exact Nat.zero_le _
                  · exact hq
            · simp only [if_neg h]
              exact Nat.zero_le _
    _ = ∑ q ∈ t, ∑ b ∈ u, ∑ n ∈ s,
          if F n = q * b ^ k then w n else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro q hq
            rw [Finset.sum_comm]

/-- Exact balancing of the conservative near and far cubic exponents. -/
theorem cubic_exponent_balance :
    (10 : ℚ) / 11 + 1 / 22 = 21 / 22 ∧
      (1 : ℚ) - 1 / 22 = 21 / 22 := by
  constructor <;> norm_num

#print axioms cofactor_power_bound
#print axioms weighted_event_le_representations
#print axioms cubic_exponent_balance

end Erdos975PowerCofactor975
