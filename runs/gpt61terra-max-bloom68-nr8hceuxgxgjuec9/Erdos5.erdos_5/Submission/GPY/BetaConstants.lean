import Submission.GPY.LocalConstants
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# GPY leading constants from the beta kernel

The elementary beta integral gives the binomial/factorial coefficients
appearing in GPY's mass, outside-shift, and inside-shift leading terms.
The `d = 0` boundary case handles singleton inside shifts.  The connection
from these kernels to the actual truncated divisor sums, including uniform
error control for growing tuples, remains a separate analytic step.
-/

open Complex Real Finset
open scoped Topology BigOperators
namespace GPY.BetaConstants

/-- Polynomial beta integral on an arbitrary positive interval. -/
theorem polynomial_beta (m n : ℕ) (L : ℝ) (hL : 0 < L) :
    (∫ x : ℝ in 0..L, x ^ m * (L - x) ^ n) =
      L ^ (m + n + 1) * ((m.factorial : ℝ) * (n.factorial : ℝ) /
        ((m + n + 1).factorial : ℝ)) := by
  have hm : 0 < (((m : ℂ) + 1).re) := by simp; positivity
  have hn : 0 < (((n : ℂ) + 1).re) := by simp; positivity
  have hb := Complex.betaIntegral_scaled ((m : ℂ) + 1) ((n : ℂ) + 1) hL
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div ((m : ℂ) + 1) ((n : ℂ) + 1) hm hn
  have hsum : (m : ℂ) + 1 + ((n : ℂ) + 1) = ((m + n + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial, hsum,
    Complex.Gamma_nat_eq_factorial] at hbeta
  rw [hbeta] at hb
  have hsum' : (m : ℂ) + 1 + ((n : ℂ) + 1) - 1 = ((m + n + 1 : ℕ) : ℂ) := by
    push_cast
    ring
  rw [hsum'] at hb
  simp only [add_sub_cancel_right, Complex.cpow_natCast] at hb
  have hb' : (∫ x : ℝ in 0..L, (((x ^ m * (L - x) ^ n : ℝ) : ℂ))) =
      ((L ^ (m + n + 1) * ((m.factorial : ℝ) * (n.factorial : ℝ) /
        ((m + n + 1).factorial : ℝ)) : ℝ) : ℂ) := by
    convert hb using 1 <;> push_cast <;> rfl
  rw [intervalIntegral.integral_ofReal] at hb'
  exact Complex.ofReal_injective hb'

/-- The general GPY leading coefficient, obtained from the beta kernel. -/
theorem beta_gpy_constant (d u v : ℕ) (hd : 0 < d) (L : ℝ) (hL : 0 < L) :
    (∫ x : ℝ in 0..L,
      x ^ (d - 1) * (L - x) ^ (u + v) /
        (((d - 1).factorial : ℝ) * (u.factorial : ℝ) * (v.factorial : ℝ))) =
      (Nat.choose (u + v) u : ℝ) * L ^ (u + v + d) / ((u + v + d).factorial : ℝ) := by
  have hchooseNat : Nat.choose (u + v) u * u.factorial * v.factorial = (u + v).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show u ≤ u + v by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  have hchoose : (Nat.choose (u + v) u : ℝ) * (u.factorial : ℝ) * (v.factorial : ℝ) =
      ((u + v).factorial : ℝ) := by exact_mod_cast hchooseNat
  have hf1 : (((d - 1).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : ((u.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf3 : ((v.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf4 : (((u + v + d).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hexp : d - 1 + (u + v) + 1 = u + v + d := by omega
  rw [intervalIntegral.integral_div, polynomial_beta _ _ _ hL, hexp]
  field_simp
  nlinarith [hchoose]

/-- The degenerate `d = 0` kernel is the corresponding point mass. -/
theorem beta_gpy_constant_zero (u v : ℕ) (L : ℝ) :
    (L ^ u / (u.factorial : ℝ)) * (L ^ v / (v.factorial : ℝ)) =
      (Nat.choose (u + v) u : ℝ) * L ^ (u + v) / ((u + v).factorial : ℝ) := by
  have hchooseNat : Nat.choose (u + v) u * u.factorial * v.factorial = (u + v).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show u ≤ u + v by omega)
    simpa only [Nat.add_sub_cancel_left] using h
  have hchoose : (Nat.choose (u + v) u : ℝ) * (u.factorial : ℝ) * (v.factorial : ℝ) =
      ((u + v).factorial : ℝ) := by exact_mod_cast hchooseNat
  have hf1 : ((u.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf2 : ((v.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hf3 : (((u + v).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [pow_add]
  field_simp
  rw [← hchoose]
  ring

/-- The mass and outside-shift kernel has precisely the GPY mass constant. -/
theorem mass_kernel (k ell : ℕ) (hk : 0 < k) (L : ℝ) (hL : 0 < L) :
    (∫ x : ℝ in 0..L,
      x ^ (k - 1) * (L - x) ^ (ell + ell) /
        (((k - 1).factorial : ℝ) * (ell.factorial : ℝ) * (ell.factorial : ℝ))) =
      GPY.LocalScaling.pointMassConstant k ell * L ^ (k + 2 * ell) := by
  have he : ell + ell = 2 * ell := by omega
  calc
    _ = (Nat.choose (2 * ell) ell : ℝ) * L ^ (k + 2 * ell) /
        ((k + 2 * ell).factorial : ℝ) := by
      simpa only [he, show 2 * ell + k = k + 2 * ell by omega] using
        beta_gpy_constant k ell ell hk L hL
    _ = _ := by unfold GPY.LocalScaling.pointMassConstant; ring

/-- With an inside shift and `k ≥ 2`, the beta kernel produces the
GPY inside constant, including its extra power of `L`. -/
theorem inside_kernel (k ell : ℕ) (hk : 2 ≤ k) (L : ℝ) (hL : 0 < L) :
    (∫ x : ℝ in 0..L,
      x ^ ((k - 1) - 1) * (L - x) ^ ((ell + 1) + (ell + 1)) /
        ((((k - 1) - 1).factorial : ℝ) * ((ell + 1).factorial : ℝ) *
          ((ell + 1).factorial : ℝ))) =
      GPY.LocalScaling.pointInsideConstant k ell * L ^ (k + 2 * ell + 1) := by
  have hk' : 0 < k - 1 := by omega
  have he : (ell + 1) + (ell + 1) = 2 * ell + 2 := by omega
  calc
    _ = (Nat.choose (2 * ell + 2) (ell + 1) : ℝ) * L ^ (k + 2 * ell + 1) /
        ((k + 2 * ell + 1).factorial : ℝ) := by
      simpa only [he, show 2 * ell + 2 + (k - 1) = k + 2 * ell + 1 by omega] using
        beta_gpy_constant (k - 1) (ell + 1) (ell + 1) hk' L hL
    _ = _ := by rw [GPY.LocalConstants.pointInsideConstant_eq_binomial]; ring

/-- The singleton inside-shift case is the degenerate `d = 0` kernel. -/
theorem singleton_inside_kernel (ell : ℕ) (L : ℝ) :
    (L ^ (ell + 1) / ((ell + 1).factorial : ℝ)) ^ 2 =
      GPY.LocalScaling.pointInsideConstant 1 ell * L ^ (1 + 2 * ell + 1) := by
  have he : (ell + 1) + (ell + 1) = 2 * ell + 2 := by omega
  have hx : 1 + 2 * ell + 1 = 2 * ell + 2 := by omega
  have h := beta_gpy_constant_zero (ell + 1) (ell + 1) L
  rw [he] at h
  rw [GPY.LocalConstants.pointInsideConstant_eq_binomial, hx]
  rw [pow_two]
  exact h.trans (by ring)

#print axioms polynomial_beta
#print axioms beta_gpy_constant
#print axioms beta_gpy_constant_zero
#print axioms mass_kernel
#print axioms inside_kernel
#print axioms singleton_inside_kernel
end GPY.BetaConstants
