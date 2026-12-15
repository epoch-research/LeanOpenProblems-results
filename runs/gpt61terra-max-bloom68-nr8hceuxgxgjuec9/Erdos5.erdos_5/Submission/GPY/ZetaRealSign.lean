import Submission.GPY.ZetaEulerApprox

/-!
# The sign of zeta on the upper half of the critical interval

The explicit Euler-summation estimate at cutoff one gives
`Re ζ(σ) < 0` for real `1/2 < σ < 1`.  This is independent of any zero-free
region and is a useful elementary ingredient in a real-character argument.
-/

open Complex Real Set Finset
open scoped BigOperators
set_option maxHeartbeats 4000000
namespace GPY.ZetaRealSign
open GPY.ZetaEulerApprox

/-- On the real interval `(1/2,1)`, the real part of the zeta function is
strictly negative. -/
theorem zeta_re_neg_of_half_lt_of_lt_one (σ : ℝ) (hσhalf : 1 / 2 < σ) (hσone : σ < 1) :
    (riemannZeta (σ : ℂ)).re < 0 := by
  have hσ : 0 < σ := by linarith
  have hσ' : 0 < ((σ : ℂ)).re := by simpa using hσ
  have hσne : (σ : ℂ) ≠ 1 := by
    intro h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.one_re] at h'
    linarith
  have herr := norm_zeta_sub_partial_le (σ : ℂ) hσ' hσne 1 (by norm_num)
  have heq : (∑ n ∈ Finset.range 1, ((n + 1 : ℕ) : ℂ) ^ (-(σ : ℂ))) +
      ((1 + 1 : ℕ) : ℂ) ^ (1 - (σ : ℂ)) / ((σ : ℂ) - 1) =
      ((1 + (2 : ℝ) ^ (1 - σ) / (σ - 1) : ℝ) : ℂ) := by
    have hpow : (2 : ℂ) ^ (1 - (σ : ℂ)) = (((2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Finset.sum_range_one, Nat.zero_add, Nat.cast_one, Complex.one_cpow,
      show (1 + 1 : ℕ) = 2 by norm_num, Nat.cast_ofNat, hpow]
    push_cast
    ring
  rw [heq] at herr
  have herr' : ‖riemannZeta (σ : ℂ) -
      ((1 + (2 : ℝ) ^ (1 - σ) / (σ - 1) : ℝ) : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ, hσ.ne'] using herr
  have hre := Complex.abs_re_le_norm (riemannZeta (σ : ℂ) -
      ((1 + (2 : ℝ) ^ (1 - σ) / (σ - 1) : ℝ) : ℂ))
  have hupper : (riemannZeta (σ : ℂ)).re ≤
      2 + (2 : ℝ) ^ (1 - σ) / (σ - 1) := by
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have h := (abs_le.mp (hre.trans herr')).2
    linarith
  have hbase : 1 ≤ (2 : ℝ) ^ (1 - σ) := Real.one_le_rpow (by norm_num) (by linarith)
  have hden : 0 < 1 - σ := by linarith
  have hfrac : 2 < 1 / (1 - σ) := by
    apply (lt_div_iff₀ hden).2
    linarith
  have hpowdiv : 1 / (1 - σ) ≤ (2 : ℝ) ^ (1 - σ) / (1 - σ) :=
    div_le_div_of_nonneg_right hbase hden.le
  have heqdiv : (2 : ℝ) ^ (1 - σ) / (σ - 1) =
      -((2 : ℝ) ^ (1 - σ) / (1 - σ)) := by
    have hneg : σ - 1 = -(1 - σ) := by ring
    rw [hneg, div_neg]
  rw [heqdiv] at hupper
  linarith

#print axioms zeta_re_neg_of_half_lt_of_lt_one
end GPY.ZetaRealSign
