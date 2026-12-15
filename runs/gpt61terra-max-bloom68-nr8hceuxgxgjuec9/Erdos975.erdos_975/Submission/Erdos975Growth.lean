import Submission.Erdos975Rigidity
import Mathlib.Data.Nat.Choose.Sum

/-! Elementary growth bound for the Newton coefficients of an integer
sequence.  The PNT/primorial asymptotic remains an external input. -/

open Finset Function Nat Polynomial
open fwdDiff

namespace Erdos975Growth

theorem newton_coefficient_growth (F : ℕ → ℤ) (C d k : ℕ)
    (hF : ∀ n, (F n).natAbs ≤ C * (1+n)^d) :
    (((fwdDiff (1 : ℕ))^[k] F) 0).natAbs ≤ C * 2^k * (1+k)^d := by
  have hexp : ((fwdDiff (1 : ℕ))^[k] F) 0 =
      ∑ j ∈ range (k+1), ((-1 : ℤ)^(k-j) * (k.choose j : ℤ)) * F j := by
    simpa [zsmul_eq_mul] using fwdDiff_iter_eq_sum_shift (1 : ℕ) F k 0
  have hpoint : ∀ j ∈ range (k+1),
      |F j| ≤ (C * (1+k)^d : ℕ) := by
    intro j hj
    have hjk : j ≤ k := by simpa using hj
    have hn : (F j).natAbs ≤ C * (1+k)^d := by
      calc
        (F j).natAbs ≤ C * (1+j)^d := hF j
        _ ≤ C * (1+k)^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) d)
    have hc : ((F j).natAbs : ℤ) ≤ (C * (1+k)^d : ℕ) := by exact_mod_cast hn
    simpa [Int.natCast_natAbs] using hc
  have hchoose : (∑ j ∈ range (k+1), (k.choose j : ℤ)) = (2 : ℤ)^k := by
    exact_mod_cast Nat.sum_range_choose k
  have hbound : |((fwdDiff (1 : ℕ))^[k] F) 0| ≤
      (C * 2^k * (1+k)^d : ℕ) := by
    rw [hexp]
    calc
      |∑ j ∈ range (k+1), ((-1 : ℤ)^(k-j) * (k.choose j : ℤ)) * F j| ≤
          ∑ j ∈ range (k+1), |((-1 : ℤ)^(k-j) * (k.choose j : ℤ)) * F j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (k+1), (k.choose j : ℤ) * (C * (1+k)^d : ℕ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := hpoint j hj
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Int.natCast_nonneg _)]
        exact mul_le_mul_of_nonneg_left hj' (Int.natCast_nonneg _)
      _ = (C * 2^k * (1+k)^d : ℕ) := by
        rw [← Finset.sum_mul, hchoose]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
  have hc : (((fwdDiff (1 : ℕ))^[k] F) 0).natAbs ≤
      (C * 2^k * (1+k)^d : ℕ) := by
    have hcast : (((((fwdDiff (1 : ℕ))^[k] F) 0).natAbs : ℕ) : ℤ) ≤
        (C * 2^k * (1+k)^d : ℕ) := by
      simpa [Int.natCast_natAbs] using hbound
    exact_mod_cast hcast
  exact hc

/-- Growth and prime value-congruences imply a polynomial as soon as the
explicit primorial comparison is supplied. -/
theorem polynomial_from_growth_and_primorial
    (F : ℕ → ℤ) (C d N : ℕ)
    (hF : ∀ n, (F n).natAbs ≤ C * (1+n)^d)
    (hcong : ∀ p : ℕ, p.Prime → ∀ n, (p : ℤ) ∣ F (n+p) - F n)
    (hprim : ∀ k, N ≤ k → C * 2^k * (1+k)^d < primorial k) :
    ∃ P : ℚ[X], P.natDegree ≤ N - 1 ∧ ∀ n : ℕ, P.eval (n : ℚ) = F n := by
  apply Erdos975Rigidity.polynomial_of_eventual_primorial_bound F hcong N
  intro k hk
  exact lt_of_le_of_lt (newton_coefficient_growth F C d k hF) (hprim k hk)


#print axioms newton_coefficient_growth
#print axioms polynomial_from_growth_and_primorial

end Erdos975Growth
