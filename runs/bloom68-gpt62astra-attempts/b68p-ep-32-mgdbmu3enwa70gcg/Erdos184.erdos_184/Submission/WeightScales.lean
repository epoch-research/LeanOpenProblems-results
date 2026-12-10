import Submission.WeightedReduction

/-! Concrete logarithmic weights and a local-only specialization for every
fixed real exponent `p>1`. Cauchy condensation pays the precise log power. -/
open SimpleGraph Real Filter
open scoped Classical
namespace Weighted184
universe u

/-- At zero this real-valued reciprocal is zero by convention. -/
noncomputable def logWeight (p : ℝ) (d : ℕ) : ℝ := 1/((d:ℝ)*(Real.log ((d:ℝ)+2))^p)

theorem logarg_pos (d : ℕ) : 0 < Real.log ((d:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem weight_nn (p : ℝ) (d : ℕ) : 0 ≤ logWeight p d := by
  have := logarg_pos d; unfold logWeight; positivity

theorem weight_lt_one {p : ℝ} (hp : 0 < p) (d : ℕ) : logWeight p d < 1 := by
  cases d with
  | zero => simp [logWeight]
  | succ d =>
    have h : 1 < Real.log ((d+1:ℕ)+2:ℝ) := lt_of_lt_of_le
      ((Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three)
      (Real.log_le_log (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]))
    have hl := Real.one_lt_rpow h hp
    unfold logWeight
    apply (div_lt_one (by have := logarg_pos (d+1); positivity)).mpr
    calc
      _ < _ := hl
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by simp)

theorem logWeight_anti {p : ℝ} (hp : 0 ≤ p) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    logWeight p n ≤ logWeight p m := by
  have ha := logarg_pos m
  have hb : 0 < (m:ℝ) := by exact_mod_cast hm
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul (by exact_mod_cast hmn) (Real.rpow_le_rpow ha.le
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)) hp)
    (by positivity) (Nat.cast_nonneg _)

theorem logWeight_summable {p : ℝ} (hp : 1 < p) : Summable (logWeight p) := by
  refine (summable_condensed_iff_of_nonneg (weight_nn _) (fun _ _ ↦ logWeight_anti (by linarith))).mp ?_
  rw [← summable_nat_add_iff 1]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbase : Summable (fun k : ℕ ↦ 1 / ((k+1:ℕ):ℝ)^p) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)
  apply Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (weight_nn ..)) _
    (hbase.mul_left (1 / (Real.log 2)^p))
  intro n
  let k := n+1
  have h1 : 0 < (2:ℝ)^k := by positivity
  have h2 : 0 < (k:ℝ) := by dsimp [k]; positivity
  change (2:ℝ)^k * logWeight p (2^k) ≤ (1 / (Real.log 2)^p)*(1/(k:ℝ)^p)
  simp only [logWeight,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_one_div, div_mul_cancel_left₀ h1.ne', ← one_div, one_div_mul_one_div, mul_comm ((Real.log 2)^p),
    ← Real.mul_rpow h2.le hlog.le, ← Real.log_pow]
  apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by rw [Real.log_pow]; positivity) _)
  exact Real.rpow_le_rpow (by rw [Real.log_pow]; positivity) (Real.log_le_log h1 (by linarith)) (by linarith)

/-- Written without division: exactly `d ≥ b/(24 log^p(b+2))`. -/
def logScale (p : ℝ) (b d : ℕ) : Prop :=
  (b:ℝ) ≤ 24 * (d:ℝ) * Real.log ((b:ℝ)+2)^p

theorem spec_of_logScale {C : ℕ} {p : ℝ} (hp : 1 < p) (loc : Local.{u} (logScale p) C) :
    Erdos184Audit.Ordinary.{u} := by
  apply spec_of_local loc (logWeight_summable hp) (weight_nn _) (weight_lt_one (by linarith))
  intro b d hd hdb hw
  have h1 := logarg_pos d
  have h2 : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [logWeight,mul_one_div,div_le_iff₀ (by positivity),← mul_assoc] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1.le
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hdb.le 2)) (by linarith)) (by positivity))

end Weighted184
