import Submission.Proof.Work7.SmoothWindow

/-! # Bounded coarse error for the fixed physical interval weight

Abel summation compares the actual row's prefix counts to `t / d`, with an
absolute discrepancy of less than two even at nonintegral real endpoints.
Integration by parts bounds the resulting smooth discrepancy uniformly in all
three parameters, including very short rows. No Fourier estimate is needed.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Finset
open scoped ContDiff SchwartzMap
namespace Smooth7

private def coef (A : ℤ) (d k : ℕ) : ℝ := if 0 < k ∧ (d : ℤ) ∣ A+k then 1 else 0

private theorem filter_hit (A : ℤ) (d Y : ℕ) :
    ((Icc 0 Y).filter (fun k : ℕ => 0 < k ∧ (d : ℤ) ∣ A+k)) = Cof13.row A Y d := by
  ext k
  simp only [mem_filter, mem_Icc, Nat.zero_le, true_and, Cof13.mem_row]
  tauto

private theorem sum_coef (A : ℤ) (d Y : ℕ) (hd : 0 < d) :
    (∑ k ∈ Icc 0 Y, coef A d k) = Cof13.len A Y d := by
  simp only [coef, sum_boole, filter_hit, Cof13.card_row hd]

private theorem prefix_error (A : ℤ) (d : ℕ) (hd : 0 < d) (t : ℝ) (ht : 0 ≤ t) :
    |(∑ k ∈ Icc 0 ⌊t⌋₊, coef A d k) - t / d| ≤ 2 := by
  rw [sum_coef _ _ _ hd]
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h₁ := Cof13.len_error (X := ⌊t⌋₊) (A := A) hd
  have h₂ : |(⌊t⌋₊ : ℝ) / d - t / d| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hdR, abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le ht)),
      div_le_one hdR]
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [Nat.lt_floor_add_one t, hd']
  exact (abs_sub_le ..).trans (by linarith)

private theorem weightAbel (A : ℤ) (d X : ℕ) (g : ℝ → ℝ) :
    (∑ k ∈ Icc 0 X, g k * coef A d k) = ∑ n ∈ Cof13.row A X d, g n := by
  rw [← filter_hit, sum_filter]
  simp only [coef, mul_ite, mul_one, mul_zero]

/-- A fixed seminorm of the one weight, independent of origin, length and modulus. -/
def coarseConst : ℝ := 2 * SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ rw)

theorem coarseConst_nonneg : 0 ≤ coarseConst := mul_nonneg (by norm_num) (apply_nonneg ..)

/-- The exact absolute coarse error, with a constant depending only on the single
fixed weight. The modulus does not have to divide any chosen sieve product. -/
theorem rowMass_error (A : ℤ) {X d : ℕ} (hX : 0 < X) (hd : 0 < d) :
    |rowMass A X d - mass * (X / (d : ℝ))| ≤ coarseConst := by
  set g : ℝ → ℝ := fun t => rw (t/X) with hg
  have hxR : 0 < (X : ℝ) := by exact_mod_cast hX
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hgd : ContDiff ℝ ∞ g := rw.smooth ⊤ |>.comp (contDiff_id.div_const _)
  have hD : Continuous (deriv g) := hgd.continuous_deriv (by simp)
  have hDi : IntegrableOn (deriv g) (Set.Icc 0 X) := hD.integrableOn_Icc
  have hbound (t : ℝ) : |deriv g t| ≤ (coarseConst/2)/X := by
    have heq : deriv g t = deriv rw (t/X) * (1/(X:ℝ)) :=
      ((rw.differentiableAt (x := t/X)).hasDerivAt.comp t ((hasDerivAt_id t).div_const (X:ℝ))).deriv
    rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hxR), mul_one_div]
    gcongr
    have hp := SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ rw) (t/X)
    simpa only [SchwartzMap.derivCLM_apply, Real.norm_eq_abs, coarseConst, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hp
  have hgX : g X = 0 := by simp only [hg, div_self hxR.ne']; exact rw_vanish 1 (by simp)
  let C := fun t : ℝ => ∑ k ∈ Icc 0 ⌊t⌋₊, coef A d k
  have hsum : rowMass A X d = -(∫ t in Set.Ioc (0:ℝ) X, deriv g t * C t) := by
    have h := sum_mul_eq_sub_integral_mul' (coef A d) (f := g) X
      (fun t _ => hgd.differentiable (by simp) t) hDi
    rw [weightAbel, hgX, zero_mul, zero_sub] at h; exact h
  have hmain : mass * (X / (d : ℝ)) = -(∫ t in Set.Ioc (0:ℝ) X, deriv g t * (t/d)) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=(X:ℝ))
      (u := g) (u' := deriv g) (v := fun t : ℝ => t / d) (v' := fun _ => 1 / (d:ℝ))
      (fun t _ => (hgd.differentiable (by simp) t).hasDerivAt)
      (fun t _ => (hasDerivAt_id t).div_const (d:ℝ)) (hD.intervalIntegrable ..)
      (intervalIntegrable_const)
    have hS : Function.support (rw : ℝ → ℝ) ⊆ Set.Ioc (0:ℝ) 1 := by
      intro t ht
      have hmem : t ∈ Set.Ioo (0:ℝ) 1 := by
        by_contra hno; exact ht (rw_vanish t hno)
      exact ⟨hmem.1,hmem.2.le⟩
    rw [intervalIntegral.integral_mul_const, hgX, zero_mul, zero_div, mul_zero,
      sub_zero, zero_sub, intervalIntegral.integral_of_le hxR.le] at h1
    have h2 : ∫ t in (0:ℝ)..X, g t = X * mass := by
      rw [hg, intervalIntegral.integral_comp_div _ hxR.ne', zero_div, div_self hxR.ne',
        intervalIntegral.integral_eq_integral_of_support_subset hS, smul_eq_mul, mass]
    rw [← intervalIntegral.integral_of_le hxR.le, h2] at h1
    rw [← intervalIntegral.integral_of_le hxR.le, ← h1]; ring
  have hCI : IntegrableOn (fun t => deriv g t * C t) (Set.Ioc (0:ℝ) X) :=
    (integrableOn_mul_sum_Icc (m := 0) (coef A d) le_rfl hDi).mono_set Set.Ioc_subset_Icc_self
  have hLI : IntegrableOn (fun t : ℝ => deriv g t * (t / d)) (Set.Ioc (0:ℝ) X) :=
    ((hD.mul (continuous_id.div_const _)).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [hsum, hmain, neg_sub_neg, ← integral_sub hLI hCI, ← Real.norm_eq_abs]
  have he := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (μ := volume) (C := coarseConst / X) (s := Set.Ioc (0:ℝ) X)
    (f := fun t : ℝ => deriv g t * (t / d) - deriv g t * C t)
    (by simp [Real.volume_Ioc]) (fun t ht => ?_)
  · simpa only [Real.volume_real_Ioc_of_le hxR.le, sub_zero, div_mul_cancel₀ _ hxR.ne'] using he
  · rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_sub_comm]
    have h₁ := hbound t
    have h₂ := prefix_error A d hd t ht.1.le
    calc
      _ ≤ ((coarseConst / 2) / X) * 2 := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity [coarseConst_nonneg])
      _ = _ := by ring

end Smooth7
