import Submission.E138.FineCommon

/-! # Uniform Taylor polynomials on unit-speed segments

All constants in `uniform_taylor` are fixed before the base point and the
normalized velocity are selected. Periodicity is not needed for this part.
-/

namespace E138.TaylorCover
noncomputable section
open scoped ContDiff
open Set

/-- A scalar polynomial parametrized by its list of coefficients. -/
def eval {L : ℕ} (a : Fin L → ℝ) (t : ℝ) : ℝ := ∑ r, a r * t ^ r.val

private theorem line_iteratedDeriv {m : ℕ} {F : Vect m → ℝ} (hF : ContDiff ℝ ∞ F)
    (x w : Vect m) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => F (x + t • w)) =
      fun t => (iteratedFDeriv ℝ r F (x + t • w)) (fun _ => w) := by
  induction r with
  | zero => ext t; simp
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact ((hF.of_le (m := (r : ℕ∞ω) + 1) (by exact_mod_cast le_top)).contDiffAt).deriv_fderiv_add_smul

/-- Bound all needed Fréchet derivatives on the radius-two ball in the sup norm. -/
private theorem uniform_derivs {m : ℕ} {F : Vect m → ℝ} (hF : ContDiff ℝ ∞ F) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ≤ N, ∀ y : Vect m, ‖y‖ ≤ 2 → ‖iteratedFDeriv ℝ r F y‖ ≤ B := by
  let H (y : Vect m) := ∑ r ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ r F y‖
  have hc : Continuous H := continuous_finsetSum _ fun r _ =>
    (hF.continuous_iteratedFDeriv (m := r) (by exact_mod_cast le_top)).norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Vect m) 2).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|B|, abs_nonneg _, fun r hr y hy => ?_⟩
  calc
    _ ≤ H y := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : r < N+1))
    _ ≤ ‖H y‖ := le_abs_self _
    _ ≤ B := hB y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
    _ ≤ |B| := le_abs_self _

/-- The order `J` polynomial of the line restriction has uniformly bounded
coefficients and error at most `B*t^(J+1)` for *all* normalized times in `[0,1]`. -/
theorem uniform_taylor {m : ℕ} {F : Vect m → ℝ} (hF : ContDiff ℝ ∞ F) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x w : Vect m), ‖x‖ ≤ 1 → ‖w‖ ≤ 1 →
      ∃ a : Fin (J+1) → ℝ, (∀ r, |a r| ≤ B) ∧
        ∀ t ∈ Icc (0:ℝ) 1, |F (x + t • w) - eval a t| ≤ B * t^(J+1) := by
  obtain ⟨B, hB, hder⟩ := uniform_derivs hF (J+1)
  refine ⟨B, hB, fun x w hx hw => ?_⟩
  let g := fun t : ℝ => F (x + t • w)
  have hg : ContDiff ℝ ∞ g := hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have bound (r : ℕ) (hr : r ≤ J+1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin r g (Icc (0:ℝ) 1) t‖ ≤ B := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hg.of_le (by exact_mod_cast le_top)).contDiffAt) ht, show iteratedDeriv r g = _ from line_iteratedDeriv hF x w r]
    apply le_trans ((iteratedFDeriv ℝ r F (x + t • w)).unit_le_opNorm
      (m := fun _ => w) ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => hw))
    apply hder _ hr
    calc
      ‖x + t • w‖ ≤ ‖x‖ + ‖t • w‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact add_le_add hx (mul_le_one₀ ht.2 (norm_nonneg w) hw)
      _ = 2 := by norm_num
  let coeff (r : ℕ) := iteratedDerivWithin r g (Icc (0:ℝ) 1) 0 / (r.factorial : ℝ)
  refine ⟨fun r => coeff r.val, fun r => ?_, fun t ht => ?_⟩
  · have hf : (1:ℝ) ≤ r.val.factorial := by exact_mod_cast Nat.factorial_pos r.val
    dsimp [coeff]
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < r.val.factorial)]
    exact (div_le_self (abs_nonneg _) hf).trans (bound _ r.isLt.le _ ⟨le_rfl, zero_le_one⟩)
  · have he : taylorWithinEval g J (Icc (0:ℝ) 1) 0 t = eval (fun r : Fin (J+1) => coeff r.val) t := by
      rw [taylor_within_apply, eval, Fin.sum_univ_eq_sum_range (fun r => coeff r * t^r)]
      apply Finset.sum_congr rfl; intro r _
      simp only [coeff, sub_zero, smul_eq_mul, div_eq_mul_inv]; ring
    have h := taylor_mean_remainder_bound (n := J) zero_le_one ((hg.of_le (by exact_mod_cast le_top)).contDiffOn) ht (bound (J+1) le_rfl)
    rw [he, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (div_le_self (mul_nonneg hB (pow_nonneg ht.1 _)) (by exact_mod_cast Nat.factorial_pos J))

end
end E138.TaylorCover
