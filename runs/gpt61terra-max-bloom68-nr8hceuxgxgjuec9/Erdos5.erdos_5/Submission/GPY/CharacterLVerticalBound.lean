import Submission.GPY.CharacterBlockIdentity
import Submission.GPY.ZetaVerticalBound

/-!
# Uniform elementary bounds for nonprincipal Dirichlet L-functions

Complete-block cancellation gives a finite Dirichlet-polynomial
approximation on `Re s > 0`.  Choosing the cutoff at least `q²(2+|t|)` gives
an `O(log M)` bound near the 1-line, uniformly in the nonprincipal character
and its modulus.  This is unconditional and includes small imaginary heights.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.CharacterLVerticalBound
open GPY.CharacterBlockIdentity GPY.ZetaVerticalBound GPY.ScaleBounds

/-- The finite character Dirichlet polynomial is bounded by `e H_M` in the
logarithmic strip, uniformly in the character. -/
theorem norm_characterPartial_le_harmonic (q M : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ)
    (hs : 1 - (logScale (M + 1))⁻¹ ≤ s.re) :
    ‖characterPartial q M χ s‖ ≤ Real.exp 1 * (harmonic M : ℝ) := by
  unfold characterPartial
  calc
    _ ≤ ∑ n ∈ Finset.range M,
        ‖χ (((n + 1 : ℕ)) : ZMod q) * (((n + 1 : ℕ)) : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range M, Real.exp 1 / (((n + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, neg_re]
      calc
        _ ≤ 1 * (((n + 1 : ℕ) : ℝ) ^ (-s.re)) :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) (Real.rpow_nonneg hn0.le _)
        _ ≤ Real.exp 1 / (((n + 1 : ℕ) : ℝ)) := by
          simpa using neg_power_le_exp_div M (n + 1) (by omega)
            (by have := Finset.mem_range.mp hn; omega) s.re hs
    _ = _ := by rw [harmonic_eq_shifted_range, Finset.mul_sum]; congr 1

/-- Uniform logarithmic bound for nonprincipal L-functions in a thin strip.
The cutoff hypothesis is deliberately stronger than optimal but makes the
constant independent of `q`, `χ`, and the height. -/
theorem norm_LFunction_le_logScale {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - 1 / (2 * logScale (M + 1)) ≤ s.re) (hshi : s.re ≤ 2)
    (hcut : (q : ℝ) ^ 2 * (2 + |s.im|) ≤ (M : ℝ)) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 4 * Real.exp 1 * logScale (M + 1) := by
  let L := logScale (M + 1)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hinv : L⁻¹ ≤ 1 := (inv_le_one₀ hLp).2 hL
  have hinv0 : 0 ≤ L⁻¹ := inv_nonneg.mpr hLp.le
  have hdiv : 1 / (2 * L) = L⁻¹ / 2 := by ring
  change 1 - 1 / (2 * L) ≤ s.re at hslo
  have hslo' : 1 - L⁻¹ / 2 ≤ s.re := by simpa only [hdiv] using hslo
  have hσhalf : 1 / 2 ≤ s.re := by linarith
  have hσpos : 0 < s.re := by linarith
  have hσstrip : 1 - L⁻¹ ≤ s.re := by linarith
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hsbound : ‖s‖ ≤ 2 + |s.im| := by
    have h := norm_le_re_im s
    have habs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hshi⟩
    linarith
  have hnum : (q : ℝ) ^ 2 * ‖s‖ ≤ (M : ℝ) :=
    (mul_le_mul_of_nonneg_left hsbound (sq_nonneg _)).trans hcut
  have hpartial := norm_characterPartial_le_harmonic q M χ s hσstrip
  have hharm : (harmonic M : ℝ) ≤ L := by
    have hh := harmonic_le_one_add_log M
    have hlog := Real.log_le_log hMp (show (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) by push_cast; linarith)
    dsimp [L, logScale]
    linarith
  have hnegpow := neg_power_le_exp_div M M hM (by omega) s.re hσstrip
  have herr := norm_LFunction_sub_partial_le M hM χ hχ s hσpos
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hratio : (s.re)⁻¹ ≤ 2 := by
    apply (inv_le_iff_one_le_mul₀ hσpos).2
    linarith
  have herr' : (q : ℝ) ^ 2 * ‖s‖ * (M : ℝ) ^ (-s.re) / s.re ≤ 2 * Real.exp 1 := by
    have hpow0 : 0 ≤ (M : ℝ) ^ (-s.re) := Real.rpow_nonneg hMp.le _
    have hproduct : ((q : ℝ) ^ 2 * ‖s‖) * (M : ℝ) ^ (-s.re) ≤ Real.exp 1 := by
      calc
        _ ≤ (M : ℝ) * (Real.exp 1 / (M : ℝ)) :=
          mul_le_mul hnum hnegpow hpow0 hMp.le
        _ = Real.exp 1 := by field_simp
    calc
      _ ≤ Real.exp 1 / s.re := div_le_div_of_nonneg_right hproduct hσpos.le
      _ ≤ 2 * Real.exp 1 := by
        rw [div_eq_mul_inv]
        have h := mul_le_mul_of_nonneg_left hratio he.le
        nlinarith
  have hmain : ‖characterPartial q M χ s‖ ≤ Real.exp 1 * L :=
    hpartial.trans (mul_le_mul_of_nonneg_left hharm he.le)
  have hsum : ‖DirichletCharacter.LFunction χ s‖ ≤ Real.exp 1 * L + 2 * Real.exp 1 := by
    have h := norm_add_le (DirichletCharacter.LFunction χ s - characterPartial q M χ s)
      (characterPartial q M χ s)
    simp only [sub_add_cancel] at h
    linarith [herr.trans herr', hmain]
  have hmore := mul_le_mul_of_nonneg_left hL (show 0 ≤ 3 * Real.exp 1 by positivity)
  dsimp [L] at *
  nlinarith

#print axioms norm_characterPartial_le_harmonic
#print axioms norm_LFunction_le_logScale
end GPY.CharacterLVerticalBound
