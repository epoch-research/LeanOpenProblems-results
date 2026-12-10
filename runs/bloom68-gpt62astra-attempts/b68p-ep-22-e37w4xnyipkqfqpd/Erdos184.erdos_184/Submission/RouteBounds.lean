import Submission.RouteBall
import Submission.RandomUnion

/-! # The numerical budgets for the logarithmically many routing passes -/

namespace EG.Routing
noncomputable section
open EG.Random (logOrder)

/-- This many halvings already suffices; an extra spare slice is unnecessary. -/
def rounds (n : ℕ) : ℕ := Nat.clog 2 (n^2+1)

theorem rounds_pos {n : ℕ} (hn : 0 < n) : 0 < rounds n :=
  Nat.clog_pos (by decide) (by
    have h : 0 < n^2 := by positivity
    omega)

theorem rounds_le_sq (n : ℕ) : rounds n ≤ n^2 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self

theorem one_le_logOrder {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logOrder n := by
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^2) (by linarith : (2:ℝ)^2 ≤ 2*n)
  rw [Real.log_pow] at h
  simp only [Nat.cast_ofNat] at h
  unfold Random.logOrder; linarith only [h,Real.log_two_gt_d9]

/-- `ceil(log₂(n²+1))` grows at most logarithmically in `n`. -/
theorem rounds_le_log {n : ℕ} (hn : 2 ≤ n) : (rounds n : ℝ) ≤ 5 * logOrder n := by
  have hL := one_le_logOrder hn
  have hL₀ : 0 ≤ logOrder n := zero_le_one.trans hL
  have hnr : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.logb (2:ℝ) ((n^2+1:ℕ):ℝ) :=
    Real.logb_nonneg (by norm_num) (by push_cast; nlinarith only [sq_nonneg (n:ℝ)])
  have hc := Nat.ceil_lt_add_one hlog
  have hlog' : Real.logb (2:ℝ) ((n^2+1:ℕ):ℝ) ≤ 4*logOrder n := by
    unfold Real.logb; apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
    have hsq : ((n^2+1:ℕ):ℝ) ≤ (2*(n:ℝ))^2 := by
      push_cast; nlinarith only [hnr, sq_nonneg ((n:ℝ)-1)]
    have hp : 0 < ((n^2+1:ℕ):ℝ) := by positivity
    have h := Real.log_le_log hp hsq
    rw [Real.log_pow] at h
    change Real.log _ ≤ ((2:ℕ):ℝ) * logOrder n at h
    simp only [Nat.cast_ofNat] at h
    have ht : 1/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    nlinarith only [h, mul_le_mul_of_nonneg_left ht hL₀]
  rw [rounds, ← Real.natCeil_logb_natCast 2 (n^2+1)]
  simp only [Nat.cast_ofNat]
  linarith only [hc,hlog',hL]

theorem lengthBound_mul_le {n : ℕ} {α : ℝ} (hn : 2 ≤ n) (hα : 0 < α) (hα1 : α ≤ 1) :
    (lengthBound n α : ℝ) * α ≤ 10 * logOrder n := by
  have hL := one_le_logOrder hn
  have hL₀ : 0 ≤ logOrder n := zero_le_one.trans hL
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*logOrder n/α by positivity)
  have h := mul_lt_mul_of_pos_right hc hα
  rw [add_mul,div_mul_cancel₀ _ hα.ne',one_mul] at h
  change (radius n α : ℝ)*α < 4*logOrder n + α at h
  simp only [lengthBound,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h,hα1,hL]

/-- The single quadratic threshold pays for both uniform edge-color tests and
all of the residual pruning/greedy length budget within a color. -/
theorem slice_budgets {n D : ℕ} {α t : ℝ} (hn : 2 ≤ n) (hD : 1 ≤ D)
    (hα : 0 < α) (hα1 : α ≤ 1) (ht : 100000 * (D:ℝ) * (logOrder n)^2 / α^2 ≤ t) :
    672 * logOrder n * rounds n ≤ t ∧ 0 < t/(2*(rounds n:ℝ)) ∧
      10 * (lengthBound n α : ℝ) * D ≤ α * (t/(2*(rounds n:ℝ))) := by
  have hL := one_le_logOrder hn
  have hLp : 0 < logOrder n := zero_lt_one.trans_le hL
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hDp : (0:ℝ) < D := zero_lt_one.trans_le hD'
  have hm : (0:ℝ) < rounds n := Nat.cast_pos.mpr (rounds_pos (by omega))
  have hmL := rounds_le_log hn
  have hℓ := lengthBound_mul_le hn hα hα1
  have ht0 := (div_le_iff₀ (pow_pos hα 2)).mp ht
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hA : α^2 ≤ 1 := by simpa using pow_le_pow_left₀ hα.le hα1 2
  have ht1 : 100000 * (D:ℝ) * (logOrder n)^2 ≤ t :=
    ht0.trans (mul_le_of_le_one_right htp.le hA)
  refine ⟨?_,by positivity,?_⟩
  · nlinarith only [ht1,mul_le_mul_of_nonneg_left hmL hLp.le,
                    mul_le_mul_of_nonneg_right hD' (sq_nonneg (logOrder n)),sq_nonneg (logOrder n)]
  · rw [← mul_div_assoc]; apply (le_div_iff₀ (by positivity)).mpr
    apply (mul_le_mul_iff_left₀ hα).mp
    have hprod := mul_le_mul hℓ hmL (Nat.cast_nonneg (rounds n) : (0:ℝ) ≤ _) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hprod hDp.le, ht0,
      mul_nonneg hDp.le (sq_nonneg (logOrder n))]

end
end EG.Routing
