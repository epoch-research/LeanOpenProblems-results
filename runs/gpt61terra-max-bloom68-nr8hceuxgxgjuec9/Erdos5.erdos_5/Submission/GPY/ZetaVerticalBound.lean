import Submission.GPY.ZetaEulerApprox
import Submission.GPY.PerronUniform

/-!
# Elementary vertical zeta bounds near the 1-line

A truncated Euler-summation formula gives a logarithmic bound for zeta in a
thin strip around `Re s = 1` at nonzero heights.  The bound is unconditional;
no zero-free region or prime number theorem is used.
-/

open Complex Real Set Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.ZetaVerticalBound
open GPY.ZetaEulerApprox GPY.ScaleBounds

/-- Harmonic numbers as a sum indexed from zero. -/
theorem harmonic_eq_shifted_range (M : ℕ) :
    (harmonic M : ℝ) = ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ))⁻¹ := by
  induction M with
  | zero => simp
  | succ M hM =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Finset.sum_range_succ, ← hM]

/-- Powers differing from one by at most the reciprocal logarithmic scale
cost at most `e` uniformly up to the cutoff. -/
theorem near_one_power_le_exp (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M + 1)
    (σ : ℝ) (hσ : 1 - (logScale (M + 1))⁻¹ ≤ σ) :
    (n : ℝ) ^ (1 - σ) ≤ Real.exp 1 := by
  let L := logScale (M + 1)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hlogM : Real.log (n : ℝ) ≤ Real.log (((M + 1 : ℕ) : ℝ)) :=
    Real.log_le_log hnp (by exact_mod_cast hnM)
  have hlog : Real.log (n : ℝ) ≤ L := by dsimp [L, logScale]; linarith
  have hmul : Real.log (n : ℝ) * (1 - σ) ≤ Real.log (n : ℝ) * L⁻¹ :=
    mul_le_mul_of_nonneg_left (by linarith) hnlog
  have hmul' : Real.log (n : ℝ) * L⁻¹ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hlog (inv_nonneg.mpr hLp.le)
    rw [mul_inv_cancel₀ hLp.ne'] at h
    exact h
  rw [Real.rpow_def_of_pos hnp]
  exact Real.exp_le_exp.mpr (hmul.trans hmul')

/-- A reciprocal-power bound in the same strip. -/
theorem neg_power_le_exp_div (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M + 1)
    (σ : ℝ) (hσ : 1 - (logScale (M + 1))⁻¹ ≤ σ) :
    (n : ℝ) ^ (-σ) ≤ Real.exp 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h := near_one_power_le_exp M n hn hnM σ hσ
  have hp : (n : ℝ) ^ (-σ) = (n : ℝ) ^ (1 - σ) / (n : ℝ) := by
    calc
      _ = (n : ℝ) ^ ((1 - σ) - 1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_sub hn0, Real.rpow_one]
  rw [hp]
  exact div_le_div_of_nonneg_right h hn0.le

/-- The Dirichlet polynomial in Euler summation has size at most `e H_M`
in the thin strip. -/
theorem norm_partial_le_harmonic (M : ℕ) (s : ℂ)
    (hs : 1 - (logScale (M + 1))⁻¹ ≤ s.re) :
    ‖∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      Real.exp 1 * (harmonic M : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.range M, ‖((n + 1 : ℕ) : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range M, Real.exp 1 / (((n + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, neg_re]
      exact neg_power_le_exp_div M (n + 1) (by omega) (by have := Finset.mem_range.mp hn; omega) s.re hs
    _ = _ := by rw [harmonic_eq_shifted_range, Finset.mul_sum]; congr 1

/-- The pole term in Euler summation is uniformly bounded by `e` at
imaginary height at least one. -/
theorem norm_pole_term_le_exp (M : ℕ) (s : ℂ)
    (hs : 1 - (logScale (M + 1))⁻¹ ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.exp 1 := by
  have hM0 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hden : 1 ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    have h' : |s.im| ≤ ‖s - 1‖ := by simpa using h
    exact ht.trans h'
  have hpow := near_one_power_le_exp M (M + 1) (by omega) (by omega) s.re hs
  rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0]
  simp only [sub_re, one_re]
  calc
    _ ≤ Real.exp 1 / ‖s - 1‖ := div_le_div_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ Real.exp 1 := div_le_self (Real.exp_pos _).le hden

/-- A convenient bound for a complex number by its real and imaginary parts. -/
theorem norm_le_re_im (s : ℂ) : ‖s‖ ≤ |s.re| + |s.im| := by
  have he : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [he]
  simpa using norm_add_le ((s.re : ℂ)) ((s.im : ℂ) * Complex.I)

/-- Explicit unconditional vertical zeta bound.  The `M`-dependent strip
has half-width `1/(2 logScale(M+1))`; the height may range from 1 to `M`. -/
theorem norm_zeta_le_logScale (M : ℕ) (hM : 1 ≤ M) (s : ℂ)
    (hslo : 1 - 1 / (2 * logScale (M + 1)) ≤ s.re) (hshi : s.re ≤ 2)
    (htlo : 1 ≤ |s.im|) (hthi : |s.im| ≤ (M : ℝ)) :
    ‖riemannZeta s‖ ≤ 8 * Real.exp 1 * logScale (M + 1) := by
  let L := logScale (M + 1)
  have hL : 1 ≤ L := logScale_ge_one (M + 1)
  have hLp : 0 < L := by linarith
  have hLinv : L⁻¹ ≤ 1 := (inv_le_one₀ hLp).2 hL
  have hdiv : 1 / (2 * L) = L⁻¹ / 2 := by ring
  change 1 - 1 / (2 * L) ≤ s.re at hslo
  have hσlo' : 1 - L⁻¹ / 2 ≤ s.re := by simpa only [hdiv] using hslo
  have hinv0 : 0 ≤ L⁻¹ := inv_nonneg.mpr hLp.le
  have hσhalf : 1 / 2 ≤ s.re := by linarith
  have hσpos : 0 < s.re := by linarith
  have hσstrip : 1 - L⁻¹ ≤ s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp at hi
    rw [hi, abs_zero] at htlo
    norm_num at htlo
  have hMreal : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  have hsbound : ‖s‖ ≤ (M : ℝ) + 2 := by
    have h := norm_le_re_im s
    have habs : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hshi⟩
    linarith
  have hpartial := norm_partial_le_harmonic M s hσstrip
  have hpole := norm_pole_term_le_exp M s hσstrip htlo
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
      ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)‖ ≤ Real.exp 1 * L + Real.exp 1 := by
    exact (norm_add_le _ _).trans (add_le_add
      (hpartial.trans (mul_le_mul_of_nonneg_left hharm he.le)) hpole)
  have hsum : ‖riemannZeta s‖ ≤ Real.exp 1 * L + Real.exp 1 + 6 * Real.exp 1 := by
    have h := norm_add_le (riemannZeta s -
      ((∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1)))
      ((∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℂ) ^ (-s)) +
        ((M + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1))
    simp only [sub_add_cancel] at h
    linarith [herr.trans herr', hmain]
  have hmore := mul_le_mul_of_nonneg_left hL (show 0 ≤ 7 * Real.exp 1 by positivity)
  dsimp [L] at *
  nlinarith

#print axioms harmonic_eq_shifted_range
#print axioms near_one_power_le_exp
#print axioms neg_power_le_exp_div
#print axioms norm_partial_le_harmonic
#print axioms norm_pole_term_le_exp
#print axioms norm_le_re_im
#print axioms norm_zeta_le_logScale
end GPY.ZetaVerticalBound
