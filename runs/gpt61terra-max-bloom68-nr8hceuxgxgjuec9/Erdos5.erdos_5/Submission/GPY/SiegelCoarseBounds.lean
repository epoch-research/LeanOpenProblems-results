import Submission.GPY.CharacterLVerticalBound
import Submission.GPY.ZetaLogDerivative

/-!
# Elementary polynomial bounds for character products

The complete-period continuation and the Euler-summation formula at cutoff
one give coarse bounds in the fixed strip `3/4 ≤ Re s ≤ 2`.  These bounds are
uniform in the conductor and do not use any zero-free region.
-/

open Complex Real Filter Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelCoarseBounds
open GPY.CharacterBlockIdentity GPY.CharacterLVerticalBound GPY.ZetaVerticalBound
open GPY.ZetaEulerApprox GPY.ZetaLogDerivative GPY.PrincipalContour

/-- In a fixed strip, the norm of `s` grows at most linearly with its height. -/
theorem norm_le_two_add_abs_im (s : ℂ) (hslo : 0 ≤ s.re) (hshi : s.re ≤ 2) :
    ‖s‖ ≤ 2 + |s.im| := by
  have h := norm_le_re_im s
  have habs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hshi⟩
  linarith

/-- A coarse unconditional bound for all nonprincipal characters. -/
theorem norm_LFunction_le_conductor_sq (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ)
    (hslo : 3 / 4 ≤ s.re) (hshi : s.re ≤ 2) :
    ‖χ.LFunction s‖ ≤ 6 * (q : ℝ) ^ 2 * (1 + |s.im|) := by
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hq2 : 1 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hspos : 0 < s.re := by linarith
  have hσ : (s.re)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hspos).2
    linarith
  have hs := norm_le_two_add_abs_im s (by linarith) hshi
  have herr := norm_LFunction_sub_partial_le 1 (by norm_num) χ hχ s hspos
  have hpartial : ‖characterPartial q 1 χ s‖ ≤ 1 := by
    simpa [characterPartial] using χ.norm_le_one (1 : ZMod q)
  have herr' : ‖χ.LFunction s - characterPartial q 1 χ s‖ ≤
      2 * (q : ℝ) ^ 2 * (2 + |s.im|) := by
    simp only [Nat.cast_one, one_rpow, mul_one, div_eq_mul_inv] at herr
    calc
      _ ≤ ((q : ℝ) ^ 2 * ‖s‖) * (s.re)⁻¹ := herr
      _ ≤ ((q : ℝ) ^ 2 * (2 + |s.im|)) * 2 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg _)) hσ
          (inv_nonneg.mpr hspos.le) (by positivity)
      _ = _ := by ring
  have htriangle := norm_add_le (χ.LFunction s - characterPartial q 1 χ s)
    (characterPartial q 1 χ s)
  simp only [sub_add_cancel] at htriangle
  have ht : 0 ≤ |s.im| := abs_nonneg _
  have hqprod : 0 ≤ ((q : ℝ) ^ 2 - 1) * (1 + |s.im|) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Zeta is bounded linearly in height, uniformly in the fixed strip provided
we stay a fixed distance from its pole. -/
theorem norm_zeta_le_linear (s : ℂ) (hslo : 3 / 4 ≤ s.re)
    (hshi : s.re ≤ 2) (hpole : (1 / 4 : ℝ) ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 16 * (1 + |s.im|) := by
  have hspos : 0 < s.re := by linarith
  have hsne : s ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hpole
    norm_num at hpole
  have hσ : (s.re)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hspos).2
    linarith
  have hs := norm_le_two_add_abs_im s (by linarith) hshi
  have herr := norm_zeta_sub_partial_le s hspos hsne 1 (by norm_num)
  have hpow : ‖(2 : ℂ) ^ (1 - s)‖ ≤ 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [sub_re, one_re]
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one _
  have hp : ‖(2 : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 8 := by
    rw [norm_div]
    calc
      _ ≤ 2 / ‖s - 1‖ := div_le_div_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ 2 / (1 / 4 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpole
      _ = 8 := by norm_num
  have herr' : ‖riemannZeta s - (1 + (2 : ℂ) ^ (1 - s) / (s - 1))‖ ≤
      2 * (2 + |s.im|) := by
    simp [div_eq_mul_inv] at herr
    calc
      _ ≤ ‖s‖ * (s.re)⁻¹ := herr
      _ ≤ (2 + |s.im|) * 2 :=
        mul_le_mul hs hσ (inv_nonneg.mpr hspos.le) (by positivity)
      _ = _ := by ring
  have htriangle := norm_add_le
    (riemannZeta s - (1 + (2 : ℂ) ^ (1 - s) / (s - 1)))
    (1 + (2 : ℂ) ^ (1 - s) / (s - 1))
  simp only [sub_add_cancel] at htriangle
  have hmain : ‖1 + (2 : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 9 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(2 : ℂ) ^ (1 - s) / (s - 1)‖ := norm_add_le _ _
      _ ≤ 1 + 8 := by simp only [norm_one]; linarith
      _ = 9 := by norm_num
  have ht : 0 ≤ |s.im| := abs_nonneg _
  linarith

#print axioms norm_le_two_add_abs_im
#print axioms norm_LFunction_le_conductor_sq
#print axioms norm_zeta_le_linear
end GPY.SiegelCoarseBounds
