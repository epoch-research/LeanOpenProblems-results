import Submission.ShellDef

/-! # Comparing the lengths before and after pulling back `d` -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Filter

/-- The pulled length differs from `4*R*S*W` by at most one. In particular,
removing `R*S` from it changes `log W` by at most `log 8`. -/
private lemma pullback_logs {X R S W P x : ℝ} {d z : ℕ}
    (h : Box X R S W P d z) (hL : 0 ≤ log X) (hxlo : X/d ≤ x) (hxhi : x ≤ X/d + 1) :
    0 < x ∧ log X / 2 ≤ log x ∧ log x ≤ log X + log 2 ∧
    log W ≤ log (x/(R*S)) ∧ log (x/(R*S)) ≤ log W + 3 := by
  have hs : 0 < S := by linarith only [h.layout.hs]
  have hr : 0 < R := by linarith only [hs, h.layout.hr]
  have ht : 0 < X/d := div_pos h.layout.hx (Nat.cast_pos.mpr h.hd)
  have hx := ht.trans_le hxlo
  have htlog : log (X/d) = 2*log 2 + log R + log S + log W := by
    rw [h.identity, log_mul (by positivity) h.hw.ne', log_mul (by positivity) hs.ne',
      log_mul (by norm_num) hr.ne', show (4 : ℝ) = 2*2 by norm_num,
      log_mul (by norm_num) (by norm_num), two_mul]
  have h2 := log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have hhalf : log X / 2 ≤ log (X/d) := by
    linarith only [htlog, h2, h.layout.hrl, h.layout.hsl, h.ht, hL]
  have ht1 : 1 ≤ X/d := (log_nonneg_iff ht).mp (by linarith only [hhalf, hL])
  have hlo := log_le_log ht hxlo
  have hhi : log x ≤ log 2 + log (X/d) := by
    rw [← log_mul (by norm_num) ht.ne']
    exact log_le_log hx (by linarith only [hxhi, ht1])
  refine ⟨hx, hhalf.trans hlo, ?_, ?_⟩
  · have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt h.hd
    have hle := log_le_log ht (div_le_self h.layout.hx.le hd)
    linarith only [hhi, hle]
  · rw [log_div hx.ne' (mul_pos hr hs).ne', log_mul hr.ne' hs.ne']
    constructor
    · linarith only [htlog, hlo, h2]
    · linarith only [htlog, hhi, log_two_lt_d9]

/-- Uniformly over terminal boxes, the pulled length is large enough for the
local estimate, and the resulting residual scale still admits the block `P`. -/
theorem pullback : Pullback := by
  intro D B M hD hB
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 100,
    tendsto_log_atTop.eventually_ge_atTop (2*M),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually_ge_atTop 10)]
    with X hL hM he
  intro R S W P x d z h hlo hhi hxlo hxhi
  have hL0 : 0 < log X := by linarith only [hL]
  obtain ⟨hx, hlx, hux, hlow, hupp⟩ := pullback_logs h hL0.le hxlo hxhi
  -- Taking logs once more absorbs the constant factors in `log x`.
  have hel : log (log X) / 2 ≤ log (log x) := by
    have hl := log_le_log (half_pos hL0) hlx
    rw [log_div hL0.ne' (by norm_num)] at hl
    linarith only [hl, he, log_two_lt_d9]
  have heu : log (log x) ≤ 2*log (log X) := by
    have hu : log x ≤ 2*log X := by linarith only [hux, hL, log_two_lt_d9]
    have hu' := log_le_log ((half_pos hL0).trans_le hlx) hu
    rw [log_mul (by norm_num) hL0.ne'] at hu'
    linarith only [hu', he, log_two_lt_d9]
  have hB0 : 0 ≤ B := by linarith only [hB]
  have hDB : 0 ≤ D*B := mul_nonneg (by linarith only [hD]) hB0
  refine ⟨?_, ?_, hel, ?_, ?_, ?_, ?_⟩
  · linarith only [hM, hlx, log_le_self hx.le]
  · linarith only [hux, h.layout.hsl, hL, log_two_lt_d9]
  · linarith only [hlow, hlo, mul_le_mul_of_nonneg_left heu hB0]
  · linarith only [hupp, hhi, h.ht, mul_le_mul_of_nonneg_left hel hDB]
  · linarith only [hupp, h.ht, h.hlo]
  · linarith only [hlow, h.ht, h.hhi]

end E970.Tree
