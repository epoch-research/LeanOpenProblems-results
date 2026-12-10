import Submission.Proof.BufferConclusion
import Submission.Proof.CubeMissing

/-! # Splicing the buffered income to the square prefix

The exact loss from the buffered prefix to the square is the sum of the
outer first hits. Adding the positive-part payments to that loss charges
only the larger of the nominal and actual count on each row.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Filter
noncomputable section

/-- Primes strictly above the buffered cut and at most the square-root cut. -/
def outerBand (T : ℝ) : Finset ℕ := Tail.band (log T) (Schedule.H T) 0

/-- The actual saving below the nominal count on the outer first-hit rows. -/
def outerPay (m : ℕ) (a : ℤ) : ℝ :=
  ∑ p ∈ outerBand m, max 0 (2 * primaryUnit ((m : ℝ) / p) - Pressure.firstHit a m p)

/-- All buffered terminal payments together with the outer saving. -/
def combinedPay (m : ℕ) (a : ℤ) (depth : ℕ) : ℝ := rootIncome m a depth + outerPay m a

private theorem cut_zero {T : ℝ} (hT : 0 < T) : Tail.cut (log T) 0 = sqrt T := by
  rw [Tail.cut, sub_zero, ← log_sqrt hT.le, exp_log (sqrt_pos.mpr hT)]

/-- Buchstab with the inclusive square prefix as parent. The small prefix
is inclusive too, whereas every first hit sees only strictly smaller primes. -/
theorem outer_buchstab {m : ℕ} (hm : 0 < (m : ℝ)) (hH : 0 ≤ Schedule.H m) (a : ℤ) :
    ((liv (Pressure.square m) 1 a m).card : ℝ) + (∑ p ∈ outerBand m, Pressure.firstHit a m p) =
      ((liv (Nat.primesLE ⌊Schedule.z m⌋₊) 1 a m).card : ℝ) := by
  let r := ⌊Schedule.z m⌋₊
  let P := Pressure.square m
  have hr : r ≤ ⌊sqrt (m : ℝ)⌋₊ := Nat.floor_mono ((Tail.cut_anti (log m) hH).trans_eq (cut_zero hm))
  have small : P.filter (· ≤ r) = Nat.primesLE r := by
    ext p
    simp only [P, Pressure.square, mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hr, h.2⟩, h.1⟩⟩
  have large : P.filter (r < ·) = outerBand m := by
    change _ = Nat.primesLE ⌊Tail.cut (log m) 0⌋₊ \ Nat.primesLE r
    rw [cut_zero hm]
    ext p
    simp only [P, Pressure.square, mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
    exact and_congr_right fun hp => by simp only [hp.2, and_true, not_le]
  have hid := Model.liv_buchstab (P := P) (d := 1) (by simp) r a m
  rw [small] at hid
  refine (congrArg (fun x : ℝ => ((liv P 1 a m).card : ℝ) + x) ?_).trans hid
  refine sum_congr large.symm fun p hp => ?_
  have hpP : p ∈ P := (mem_filter.mp hp).1
  rw [Pressure.firstHit, show P = Nat.primesLE ⌊sqrt (m : ℝ)⌋₊ from rfl,
    Model.strict_primesLE (Nat.le_of_mem_primesLE hpP), one_mul]

private theorem outerBand_subset {T : ℝ} (hT : 0 < T) (hL : 64 ≤ log T)
    (hsq : Schedule.H T ^ 2 ≤ log T) : outerBand T ⊆ Pressure.band T := by
  intro p hp
  obtain ⟨hprime, hlo, hhi⟩ := Tail.mem_band.mp hp
  refine mem_edgeChildren.mpr ⟨hprime, lt_of_le_of_lt ?_ hlo, ?_⟩
  · rw [rpow_def_of_pos hT, Tail.cut, exp_le_exp]
    linarith only [Tail.eight_width_le hL hsq, hL]
  · rwa [cut_zero hT, sqrt_eq_rpow] at hhi

/-- The outer hits and payments share *one* sharp cap per row. -/
private theorem outer_charge_le {m : ℕ} (hL : 64 ≤ log m) (hH : 0 ≤ Schedule.H m)
    (hsq : Schedule.H m ^ 2 ≤ log m) (a : ℤ) :
    outerPay m a + (∑ p ∈ outerBand m, Pressure.firstHit a m p) ≤
      (8 * Schedule.H m + Tail.nearError) * secondaryUnit m := by
  have hm : 1 < (m : ℝ) := (log_pos_iff m.cast_nonneg).mp (by linarith only [hL])
  have hsub := outerBand_subset (zero_lt_one.trans hm) hL hsq
  obtain ⟨hn, hb⟩ := Tail.near_measure_nonneg (zero_lt_one.trans hm) hL (D := 0) le_rfl hH hsq
  rw [sub_zero] at hn
  rw [outerPay, ← sum_add_distrib]
  calc
    _ ≤ ∑ p ∈ outerBand m, (2 * primaryUnit ((m : ℝ) / p) + 256 * secondaryUnit ((m : ℝ) / p)) := by
      refine sum_le_sum fun p hp => ?_
      rw [← max_add_add_right, zero_add, sub_add_cancel]
      have hF : 0 ≤ secondaryUnit ((m : ℝ) / p) := div_nonneg (by positivity) (sq_nonneg _)
      exact max_le (Pressure.row_upper hm (hsub hp) a) (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add hn hb).trans_eq (by unfold Tail.nearError; ring)

/-- A single secondary-unit error pays for every length, shift, and depth
in the eventual range. The `8 * H` terms cancel before taking the bound. -/
theorem actual_square_pay : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (a : ℤ) (d : ℕ),
    combinedPay m a d ≤ ((liv (Pressure.square m) 1 a m).card : ℝ) + C * secondaryUnit m := by
  refine ⟨rootLoss Schedule.j + Tail.nearError, ?_⟩
  have hlog : Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [actual_buffer_lower, hlog.eventually_ge_atTop 64,
    (Schedule.tendsto_H.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (Schedule.eventually_H_sq_le zero_lt_one)] with m hlower hL hH hsq
  have hm : 0 < (m : ℝ) := zero_lt_one.trans ((log_pos_iff m.cast_nonneg).mp (by linarith only [hL]))
  have hs : Schedule.H m ^ 2 ≤ log m := by simpa only [one_mul, Schedule.L] using hsq
  intro a d
  unfold combinedPay
  linarith only [hlower a d, outer_buchstab hm hH a, outer_charge_le hL hH hs a]

end
end Erdos970.Research.Brun.Edge.Buffer
