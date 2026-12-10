import Submission.Stages
import Submission.TrimJobs
import Submission.TrimBounds

/-! # Trimming overloaded terminals

Mark vertices with more than `n^0.55` raw terminal occurrences. Trim both
ends of each rod at this fixed marked set. In the surviving packing a vertex
outside the set has at most its original load plus one new occurrence per
marked neighbor. All discarded edges belong to the marked stars.
-/

namespace EG.Route

open Filter
universe u

/-- Trim a raw compatible packing at a cutoff independent of its vertex type,
with the load, sparsity, and schedule bounds specified by `TrimStage`. -/
theorem trimStage : TrimStage.{u} := by
  filter_upwards [eventually_ge_atTop 1, Trimming.eventually_clog,
    Classes.eventually_mul_rpow_le 2 (show (0.55 : ℝ) < 0.58 by norm_num)] with n hn hlog hgap
  intro V _ U W F rel bs hu hW hG hp hc hlen
  let B := Trimming.heavy U (terminals bs) n
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hB : (B.card : ℝ) ≤ (n : ℝ)^(0.47 : ℝ) := by
    apply Trimming.heavy_card _ _ hn _ hlog
    rw [Trimming.terminals_length]
    calc
      _ ≤ 2 * (4*n*Nat.clog 2 (2*n)) := Nat.mul_le_mul_left _ hlen
      _ = _ := by ring
  obtain ⟨F', hF, cs, pack, _, rows, zero, load, lost⟩ := Trimming.trimPacking B hG hp hc
  refine ⟨F', hF, cs, pack, rows.batch_count, rows.rod_count, ?_, ?_, ?_⟩
  · intro g hg c hcs
    obtain ⟨_, b, hb, hl, _⟩ := rows.source c hcs
    exact hl.trans (hg b hb)
  · intro v hv
    by_cases h : v ∈ B
    · rw [zero v h]; exact Nat.zero_le _
    · have hold : ((terminals bs).count v : ℝ) ≤ (n : ℝ)^(0.55 : ℝ) :=
        le_of_not_gt fun hl => h (Finset.mem_filter.mpr ⟨hW hv, hl⟩)
      have hload : ((terminals cs).count v : ℝ) ≤ ((terminals bs).count v : ℝ) + B.card := by
        exact_mod_cast load v
      apply (Nat.cast_le (α := ℝ)).mp
      calc
        _ ≤ 2 * (n : ℝ)^(0.55 : ℝ) := by
          have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (show (0.47 : ℝ) ≤ 0.55 by norm_num)
          linarith only [hload, hold, hB, hpow]
        _ ≤ (n : ℝ)^(0.58 : ℝ) := hgap
        _ ≤ _ := Nat.le_ceil _
  · calc
      _ ≤ ((B.card * U.card : ℕ) : ℝ) := by exact_mod_cast lost
      _ ≤ (n : ℝ)^(0.47 : ℝ) * n := by
        rw [Nat.cast_mul, hu]; exact mul_le_mul_of_nonneg_right hB hpos.le
      _ = (n : ℝ)^((0.47 : ℝ) + 1) := (Real.rpow_add_one hpos.ne' _).symm
      _ ≤ (n : ℝ)^(1.51 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

end EG.Route
