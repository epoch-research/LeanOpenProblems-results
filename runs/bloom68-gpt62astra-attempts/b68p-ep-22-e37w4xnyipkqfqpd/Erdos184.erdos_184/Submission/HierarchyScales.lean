import Submission.HierarchyBudgets

/-! # A choice of separated scales

Use the ceiling base-400 logarithm of `⌈L⌉`. Thus `400^J` is between `L`
and `800L`. Its square root `20^J` grows slowly enough to exponentiate the
initial scale, whereas `η^J = (400^J)⁻¹⁰` already kills the dense mass.
-/
namespace EG.Hierarchy
noncomputable section

def levels (L : ℝ) := Nat.clog 400 ⌈L⌉₊

theorem levels_estimates {L : ℝ} (hL : 2 ≤ L) :
    (levels L:ℝ)+1 ≤ 2*L ∧ ((20:ℝ)^levels L)^2 ≤ 800*L ∧ eta^(levels L) ≤ 1/L^10 := by
  have hM : 1 < ⌈L⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
  have hJ : 0 < levels L := Nat.clog_pos (by decide) hM
  have hsize : levels L ≤ ⌈L⌉₊ := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 400)).le
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
  have hu : (400:ℕ)^levels L ≤ 400*⌈L⌉₊ := by
    calc (400:ℕ)^levels L = 400 * 400^(levels L).pred := by rw [← pow_succ']; exact congrArg (fun k => 400^k) (Nat.succ_pred_eq_of_pos hJ).symm
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide : 1 < 400) hM).le
  have hu' : (400:ℝ)^levels L ≤ 400*(⌈L⌉₊:ℝ) := by exact_mod_cast hu
  have hlo : L ≤ (400:ℝ)^levels L := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 400) ⌈L⌉₊)
  refine ⟨?_,?_,?_⟩
  · have hc : (levels L:ℝ) ≤ ⌈L⌉₊ := Nat.cast_le.mpr hsize; linarith
  · calc ((20:ℝ)^levels L)^2 = ((20:ℝ)^2)^levels L := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
         _ = (400:ℝ)^levels L := by norm_num
         _ ≤ _ := by linarith
  · calc eta^levels L = 1 / ((400:ℝ)^levels L)^10 := by
            unfold eta; rw [div_pow, one_pow, show (20:ℝ)^20 = 400^10 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
         _ ≤ 1 / L^10 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hlo _)

theorem scale_formula (L : ℝ) (j : ℕ) : scale L j = (scale L 0)^(20^j) := by
  induction j with
  | zero => simp
  | succ j ih => change (scale L j)^20 = (scale L 0)^(20^(j+1)); rw [ih,←pow_mul,pow_succ]

/-- Room for a fixed coefficient between different positive powers of `L`. -/
theorem coeff_pow_le {L c : ℝ} (hL : 1 ≤ L) (hc : c ≤ L) {i j : ℕ} (hij : i < j) : c*L^i ≤ L^j :=
  (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hL) _)).trans
    ((pow_succ' L i).symm.le.trans (pow_le_pow_right₀ hL hij))

/-- The largest scale used is at most `n^(1/10)`. Squaring the log inequality
separates the two estimates `400^J ≤ 800 L` and `(log L)^2 = o(L)`. -/
theorem scale_top {n : ℕ} (hn : 2 ≤ n) {L : ℝ} (hL : 2 ≤ L) (hLn : L = logOrder n)
    (hsmall : (10:ℝ)^14 * (Real.log L)^2 ≤ L) : (scale L (levels L):ℝ) ≤ (n:ℝ)^(1/10:ℝ) := by
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ : 0 < L := by linarith
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs₀ (j : ℕ) : (0:ℝ) < scale L j := zero_lt_one.trans_le (scale_one hL₁ j)
  have hbase : (scale L 0:ℝ) ≤ L^3001 := by
    calc (⌈L^3000⌉₊:ℝ) ≤ L^3000+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ 2*L^3000 := by linarith only [one_le_pow₀ (n := 3000) hL₁]
         _ ≤ _ := coeff_pow_le hL₁ hL (by decide)
  have hlogb := Real.log_le_log (hs₀ 0) hbase; rw [Real.log_pow] at hlogb
  have hln : L ≤ 2*Real.log n := by
    rw [hLn,logOrder,Real.log_mul (by norm_num) hn₀.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ n by exact_mod_cast hn)]
  have h₂ : ((20:ℝ)^levels L * Real.log L)^2 ≤ (800*L)*(L/10^14) := by
    rw [mul_pow]; exact mul_le_mul (levels_estimates hL).2.1
      (by linarith only [hsmall]) (sq_nonneg _) (by positivity)
  have hprod : (20*3001)*((20:ℝ)^levels L * Real.log L) ≤ L := by
    have hs : ((20*3001)*((20:ℝ)^levels L * Real.log L))^2 ≤ L^2 := by
      linarith only [h₂,sq_nonneg L]
    exact (sq_le_sq₀ (by have := Real.log_nonneg hL₁; positivity) hL₀.le).mp hs
  apply (Real.log_le_log_iff (hs₀ _) (Real.rpow_pos_of_pos hn₀ _)).mp
  rw [Real.log_rpow hn₀,scale_formula,Nat.cast_pow,Real.log_pow]
  norm_num only [Nat.cast_pow,Nat.cast_ofNat] at *
  linarith only [hprod,hln,mul_le_mul_of_nonneg_left hlogb (show 0 ≤ (20:ℝ)^levels L by positivity)]

end
end EG.Hierarchy
