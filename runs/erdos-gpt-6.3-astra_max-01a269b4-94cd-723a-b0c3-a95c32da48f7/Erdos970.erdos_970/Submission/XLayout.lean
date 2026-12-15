import Submission.ShellDef

/-! # Size and initial cutoff of the common subtree -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Filter

/-- The two prescribed prime ranges leave room for the common subtree, even
when the cutoff is increased from `⌊S⌋₊` to the top of the second block. -/
theorem layout_law : LayoutLaw := by
  unfold LayoutLaw
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually_ge_atTop 1000]
    with X hx hL
  intro R S hr hs hrl hru hsl hsu
  have hs2 : 2 < S := by
    apply (log_lt_log_iff (by norm_num) hs).mp
    linarith only [hL, hsl, log_two_lt_d9]
  have h2s : log (2*S) = log 2 + log S := log_mul (by norm_num) hs.ne'
  have hsep : 2*S < R := by
    apply (log_lt_log_iff (by positivity) hr).mp
    linarith only [hL, h2s, hsu, hrl, log_two_lt_d9]
  have hw : log (width X R S) = log X - (log 4 + log R + log S) := by
    rw [width, log_div hx.ne' (by positivity), log_mul (by positivity) hs.ne',
      log_mul (by norm_num) hr.ne']
  have hlo : 0.4 * log X ≤ log (width X R S) := by
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]
    linarith only [hw, h4, log_two_lt_d9, hru, hsu, hL]
  have hhi : log (width X R S) ≤ log X := by
    linarith only [hw, log_pos (show (1 : ℝ) < 4 by norm_num), hrl, hsl, hL]
  -- Rounding the cutoff down loses at most `log 2` in logarithmic coordinates.
  have hz : 2 ≤ ⌊S⌋₊ := (Nat.le_floor_iff hs.le).mpr (by simpa using hs2.le)
  have hz2 : (2 : ℝ) ≤ ⌊S⌋₊ := by exact_mod_cast hz
  have hzpos : (0 : ℝ) < ⌊S⌋₊ := by linarith only [hz2]
  have hzu : log ⌊S⌋₊ ≤ log S := log_le_log hzpos (Nat.floor_le hs.le)
  have hzl : log S ≤ log 2 + log ⌊S⌋₊ := by
    rw [← log_mul (by norm_num) hzpos.ne']
    exact log_le_log hs (by linarith only [Nat.lt_floor_add_one S, hz2])
  refine ⟨hx, by linarith only [hs2], hsep, hrl, hsl, div_pos hx (by positivity),
    hlo, hhi, ⟨hz, ?_, fun _ ↦ ?_⟩, ?_, ?_⟩
  · linarith only [hzu, hsu, hlo, hL]
  · linarith only [hzu, hsu, hlo, hL]
  · linarith only [hhi, hzl, hsl, log_two_lt_d9, hL]
  · linarith only [hlo, h2s, hsu, log_two_lt_d9, hL]

end E970.Tree
