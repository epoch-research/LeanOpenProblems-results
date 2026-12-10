import Submission.AssemblyTypes

/-! # Scalar overhead bounds for assembly -/

namespace EG.Route

open Filter

/-- A fixed multiple of the ceiling logarithm fits in any positive power. -/
private theorem eventually_mul_clog_le_rpow {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, c * (Nat.clog 2 (2*n) : ℝ) ≤ (n : ℝ)^a := by
  have h := (Real.isBigO_logb_const_mul_log_atTop (b := 2) 2).add
    (Real.isLittleO_const_log_atTop (c := 1)).isBigO
  have hpow := ((h.trans_isLittleO (isLittleO_log_rpow_atTop ha)).const_mul_left c).eventuallyLE
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hpow] with n hn hb
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 ≤ Real.logb 2 (2*(n : ℝ)) := Real.logb_nonneg (by norm_num) (by linarith)
  rw [← Real.natCeil_logb_natCast]
  push_cast
  calc
    _ ≤ c * (Real.logb 2 (2*(n : ℝ)) + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one hpos).le hc
    _ ≤ _ := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a)] using hb)

/-- A single threshold suffices for all assembly budgets, independently of `q` and `r`. -/
theorem eventually_assemblyRoom : ∀ᶠ n : ℕ in atTop, AssemblyRoom n := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_mul_clog_le_rpow (show (0 : ℝ) ≤ 20 by norm_num) (show (0 : ℝ) < 0.01 by norm_num),
    Classes.eventually_mul_rpow_le 2 (show (1.545 : ℝ) < 1.56 by norm_num)] with n hn hlog herr
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have mono {a b : ℝ} (hab : a ≤ b) := Real.rpow_le_rpow_of_exponent_le hn1 hab
  let L := Nat.clog 2 (2*n)
  -- The same width estimate also pays the factor of four in the edge budget.
  have width {q : ℕ} (hq : (q : ℝ) ≤ (n : ℝ)^(0.02 : ℝ)) :
      4 * ((L * (3*q+2) : ℕ) : ℝ) ≤ (n : ℝ)^(0.03 : ℝ) := by
    have hq' : 3*(q : ℝ)+2 ≤ 5*(n : ℝ)^(0.02 : ℝ) := by
      linarith only [hq, Real.one_le_rpow hn1 (show (0 : ℝ) ≤ 0.02 by norm_num)]
    push_cast
    calc
      _ ≤ 4 * ((L : ℝ) * (5*(n : ℝ)^(0.02 : ℝ))) := by gcongr
      _ = (20*(L : ℝ)) * (n : ℝ)^(0.02 : ℝ) := by ring
      _ ≤ (n : ℝ)^(0.01 : ℝ) * (n : ℝ)^(0.02 : ℝ) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ = (4 * ((L * (3*q+2) : ℕ) : ℝ)) * n := by dsimp only [L]; push_cast; ring
      _ ≤ (n : ℝ)^(0.03 : ℝ) * n := mul_le_mul_of_nonneg_right (width hq) hp.le
      _ = (n : ℝ)^((0.03 : ℝ) + 1) := (Real.rpow_add_one hp.ne' _).symm
      _ ≤ (n : ℝ)^(1.031 : ℝ) := mono (by norm_num)
      _ ≤ _ := Nat.le_ceil _
  · intro q hq
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ 4 * ((L * (3*q+2) : ℕ) : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)
      _ ≤ (n : ℝ)^(0.03 : ℝ) := width hq
      _ ≤ (n : ℝ)^(0.04 : ℝ) := mono (by norm_num)
      _ ≤ _ := Nat.le_ceil _
  · linarith only [mono (show (1.51 : ℝ) ≤ 1.545 by norm_num), herr]
  · intro r hr
    have hrn : r ≤ n := by
      exact_mod_cast hr.trans (Real.rpow_le_self_of_one_le hn1 (by norm_num))
    have hlen : r.log2 + 1 ≤ L := by
      apply le_trans _ (Nat.log_le_clog 2 (2*n))
      rw [Nat.log2_eq_log_two, Nat.mul_comm 2 n, Nat.log_mul_base Nat.one_lt_two (by omega)]
      exact Nat.add_le_add_right (Nat.log_mono_right hrn) 1
    have hcost : 2 * ((r.log2 + 1 : ℕ) : ℝ) ≤ (n : ℝ)^(0.01 : ℝ) := by
      apply le_trans _ hlog
      exact_mod_cast (show 2 * (r.log2 + 1) ≤ 20 * L by omega)
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ = (r : ℝ) * (2 * ((r.log2 + 1 : ℕ) : ℝ)) := by push_cast; ring
      _ ≤ (n : ℝ)^(0.99 : ℝ) * (n : ℝ)^(0.01 : ℝ) := mul_le_mul hr hcost (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num

end EG.Route
