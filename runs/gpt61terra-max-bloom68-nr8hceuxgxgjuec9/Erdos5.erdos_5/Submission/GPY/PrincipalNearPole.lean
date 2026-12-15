import Submission.GPY.PrincipalVerticalBound

/-!
# A principal-character bound near the pole

Euler summation bounds zeta by a logarithm plus the inverse distance to its
pole.  The finite Euler factor then gives a uniform bound for a principal
Dirichlet L-function at any nonzero height.  The estimate is explicit and
does not exclude exceptional zeros of other characters.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.PrincipalNearPole
open GPY.ZetaVerticalBound GPY.ZetaEulerApprox GPY.ZetaZeroFreeConstants
open GPY.ScaleBounds GPY.PrincipalVerticalBound

/-- The pole term in Euler summation is at most `e / |Im s|`. -/
theorem norm_pole_term_le_exp_div_im (M : ℕ) (s : ℂ)
    (hs : 1 - (logScale (M + 1))⁻¹ ≤ s.re) (ht : 0 < |s.im|) :
    ‖((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.exp 1 / |s.im| := by
  have hM0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hden : |s.im| ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    simpa using h
  have hpow := near_one_power_le_exp M (M + 1) (by omega) (by omega) s.re hs
  rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0]
  simp only [sub_re, one_re]
  exact (div_le_div_of_nonneg_right hpow (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (Real.exp_pos _).le ht hden)

/-- Zeta is bounded by a logarithm plus the inverse imaginary height in the
right half of the critical strip. -/
theorem norm_zeta_le_logScale_add_inv_im (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 ≤ s.re) (hshi : s.re ≤ 2)
    (htlo : 0 < |s.im|) (hthi : |s.im| ≤ (M : ℝ)) :
    ‖riemannZeta s‖ ≤ zetaB * (logScale (M + 1) + |s.im|⁻¹) := by
  let L := logScale (M + 1)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hσpos : 0 < s.re := by linarith
  have hσstrip : 1 - L⁻¹ ≤ s.re := by
    have hn : 0 ≤ L⁻¹ := inv_nonneg.mpr hLp.le
    linarith
  have hs1 : s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    rw [hi, abs_zero] at htlo
    linarith
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hsbound : ‖s‖ ≤ (M : ℝ) + 2 := by
    have h := norm_le_re_im s
    have habs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hshi⟩
    linarith
  have hpartial := norm_partial_le_harmonic M s hσstrip
  have hpole := norm_pole_term_le_exp_div_im M s hσstrip htlo
  have hharm : (harmonic M : ℝ) ≤ L := by
    have hh := harmonic_le_one_add_log M
    have hlog := Real.log_le_log hMp (show (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) by push_cast; linarith)
    dsimp [L, logScale]
    linarith
  have hnegpow := neg_power_le_exp_div M M hM (by omega) s.re hσstrip
  have herr := norm_zeta_sub_partial_le s hσpos hs1 M hM
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have herr' : ‖s‖ * (M : ℝ) ^ (-s.re) / s.re ≤ 6 * Real.exp 1 := by
    have hr : (M : ℝ) ^ (-s.re) ≤ Real.exp 1 / (M : ℝ) := hnegpow
    have hR : 0 ≤ (M : ℝ) ^ (-s.re) := Real.rpow_nonneg hMp.le _
    have hnum : ‖s‖ * (M : ℝ) ^ (-s.re) ≤ ((M : ℝ) + 2) * (Real.exp 1 / (M : ℝ)) :=
      mul_le_mul hsbound hr hR (by linarith)
    have hsigma : (s.re)⁻¹ ≤ 2 := by
      apply (inv_le_iff_one_le_mul₀ hσpos).2
      linarith
    calc
      _ ≤ (((M : ℝ) + 2) * (Real.exp 1 / (M : ℝ))) / s.re :=
        div_le_div_of_nonneg_right hnum hσpos.le
      _ ≤ (((M : ℝ) + 2) * (Real.exp 1 / (M : ℝ))) * 2 := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hsigma (by positivity)
      _ ≤ 6 * Real.exp 1 := by
        have hfrac : ((M : ℝ) + 2) / (M : ℝ) ≤ 3 := by
          apply (div_le_iff₀ hMp).2
          linarith
        have h := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ 2 * Real.exp 1 by positivity)
        calc
          _ = (((M : ℝ) + 2) / (M : ℝ)) * (2 * Real.exp 1) := by ring
          _ ≤ 3 * (2 * Real.exp 1) := h
          _ = _ := by ring
  have hmain : ‖(∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
      ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤
        Real.exp 1 * L + Real.exp 1 / |s.im| := by
    exact (norm_add_le _ _).trans (add_le_add
      (hpartial.trans (mul_le_mul_of_nonneg_left hharm he.le)) hpole)
  have hsum : ‖riemannZeta s‖ ≤ Real.exp 1 * L + Real.exp 1 / |s.im| + 6 * Real.exp 1 := by
    have h := norm_add_le (riemannZeta s -
      ((∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)))
      ((∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1))
    simp only [sub_add_cancel] at h
    linarith [herr.trans herr', hmain]
  have hmore := mul_le_mul_of_nonneg_left hL (show 0 ≤ 6 * Real.exp 1 by positivity)
  have hinv : 0 ≤ |s.im|⁻¹ := inv_nonneg.mpr htlo.le
  dsimp [L, zetaB] at *
  rw [div_eq_mul_inv] at hsum
  nlinarith [mul_nonneg he.le hinv]

/-- A principal-character L-function at height at least `τ > 0` has size
`O(log(M)^2 (1 + 1/τ))`, uniformly in its modulus up to `M + 1`. -/
theorem norm_principal_LFunction_le_logScale_sq_mul_inv (q M : ℕ) [NeZero q]
    (hM : 1 ≤ M) (hqM : q ≤ M + 1) (s : ℂ)
    (hslo : 1 ≤ s.re) (hshi : s.re ≤ 2)
    (τ : ℝ) (hτ : 0 < τ) (htlo : τ ≤ |s.im|) (hthi : |s.im| ≤ (M : ℝ)) :
    ‖DirichletCharacter.LFunctionTrivChar q s‖ ≤
      zetaB * logScale (M + 1) ^ 2 * (1 + τ⁻¹) := by
  let L := logScale (M + 1)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have htpos : 0 < |s.im| := hτ.trans_le htlo
  have hs1 : s ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [one_im] at hi
    rw [hi, abs_zero] at htpos
    linarith
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hz := norm_zeta_le_logScale_add_inv_im M hM s hslo hshi htpos hthi
  have hp := norm_principal_euler_factor_le q M hq hqM s hslo
  have hinv : |s.im|⁻¹ ≤ τ⁻¹ := (inv_le_inv₀ htpos hτ).2 htlo
  have hti : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  have hmain : L * (L + |s.im|⁻¹) ≤ L ^ 2 * (1 + τ⁻¹) := by
    have h1 : L * |s.im|⁻¹ ≤ L * τ⁻¹ := mul_le_mul_of_nonneg_left hinv hLp.le
    have h2 : L * τ⁻¹ ≤ L ^ 2 * τ⁻¹ :=
      mul_le_mul_of_nonneg_right (by nlinarith : L ≤ L ^ 2) hti
    nlinarith
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hs1, norm_mul]
  calc
    _ ≤ L * (zetaB * (L + |s.im|⁻¹)) := by
      apply mul_le_mul hp hz (norm_nonneg _) hLp.le
    _ = zetaB * (L * (L + |s.im|⁻¹)) := by ring
    _ ≤ zetaB * (L ^ 2 * (1 + τ⁻¹)) := mul_le_mul_of_nonneg_left hmain zetaB_pos.le
    _ = _ := by ring

#print axioms norm_pole_term_le_exp_div_im
#print axioms norm_zeta_le_logScale_add_inv_im
#print axioms norm_principal_LFunction_le_logScale_sq_mul_inv
end GPY.PrincipalNearPole
