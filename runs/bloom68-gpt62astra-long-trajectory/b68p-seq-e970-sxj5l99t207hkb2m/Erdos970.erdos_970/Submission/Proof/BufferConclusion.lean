import Submission.Proof.BufferDescent
import Submission.Proof.BufferSchedule
import Submission.Proof.BufferRoot
import Submission.Proof.BufferTail

/-! # A shift-uniform buffered square lower bound and the Jacobsthal estimate

On the left of the prefix bound we keep *every actual terminal payment*
down to any chosen depth. Discarding all payments gives the classical
log-squared loss in the uniform square-length problem.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Filter Parity Tower
noncomputable section

/-- One fixed error for the passage from the even root model to unit sites. -/
def rootLoss (j : ℕ) : ℝ := rootConst j + descentConst j

theorem rootLoss_pos (j : ℕ) : 0 < rootLoss j := by
  unfold rootLoss; linarith only [rootConst_pos j, one_le_descentConst j]

theorem root_unit_le {X : ℝ} (hX : 1 < X) (s : ℝ) : unit (log X) X s ≤ secondaryUnit X := by
  have hb : 0 < b := by norm_num [b]
  have hm := hb.trans_le (le_max_left b s)
  have hw : wt s ≤ 1 := pow_le_one₀ (div_nonneg hb.le hm.le) ((div_le_one hm).mpr (le_max_left ..))
  have hF : 0 ≤ secondaryUnit X := div_nonneg (zero_lt_one.trans hX).le (sq_nonneg _)
  simpa only [unit,tilt,div_self (log_pos hX).ne',one_rpow,mul_one] using
    (mul_le_of_le_one_right hF hw : secondaryUnit X * wt s ≤ secondaryUnit X)

/-- Actual total credited through `depth` levels below the scheduled root. -/
def rootIncome (m : ℕ) (a : ℤ) (depth : ℕ) : ℝ :=
  harvest Schedule.j (Schedule.h m) (Schedule.V m) (Schedule.Y m) depth 1 m
    (Schedule.s m) (Nat.primesLE ⌊Schedule.z m⌋₊) 1 a m

theorem rootIncome_nonneg (m : ℕ) (a : ℤ) (depth : ℕ) : 0 ≤ rootIncome m a depth := harvest_nonneg ..

/-- All constants are fixed before the physical length and shift are given. -/
theorem actual_buffer_lower : ∀ᶠ m : ℕ in atTop, ∀ (a : ℤ) (depth : ℕ),
    (8*Schedule.H m - rootLoss Schedule.j) * secondaryUnit m + rootIncome m a depth ≤
      ((liv (Nat.primesLE ⌊Schedule.z m⌋₊) 1 a m).card : ℝ) := by
  have hcert := tendsto_natCast_atTop_atTop.eventually Schedule.eventually_ready_root
  filter_upwards [hcert] with m hm
  obtain ⟨ready, root⟩ := hm
  intro a depth
  let P := Nat.primesLE ⌊Schedule.z m⌋₊
  have hP : PrefixAt ((m:ℝ)^(1/Schedule.s m)) P := by rw [root.cut]; exact prefixAt_inclusive _
  have hgap := full_comparison ready P root.two_le_length le_rfl root.half_log root.two_le_param
    root.param_le root.buffer hP (d := 1) one_pos (fun _ _ => Nat.coprime_one_left _) a m (by simp) (Or.inl rfl) depth
  change - (1:ℝ) * (((liv P 1 a m).card : ℝ) - sifted Schedule.j 1 (Schedule.h m) m P) + rootIncome m a depth ≤ _ at hgap
  have heven := root_sifted_lower Schedule.j (zero_lt_two.trans_le root.two_le_length) ready.width root.square
  change (8*Schedule.H m - rootConst Schedule.j) * secondaryUnit m ≤ sifted Schedule.j 1 (Schedule.h m) m P at heven
  have hunit := mul_le_mul_of_nonneg_left (root_unit_le (one_lt_two.trans_le root.two_le_length) (Schedule.s m))
    (zero_le_one.trans (one_le_descentConst Schedule.j))
  change _ ≤ ((liv P 1 a m).card : ℝ)
  unfold rootLoss
  linarith only [hgap, heven, hunit]

/-- Unconditional uniform bound for arbitrary positive moduli with at most
`k` distinct prime factors. No assumption on the size of the modulus. -/
theorem uniform_log_square : ∃ C > (0:ℝ), ∀ k : ℕ, 0 < k →
    (uniformLength k : ℝ) ≤ C * (k : ℝ)^2 * (log (2 * (k : ℝ)))^2 := by
  apply Tail.jacobsthal_of_buffer_function (H := fun m => Schedule.H m)
    (Schedule.tendsto_H.comp tendsto_natCast_atTop_atTop)
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually Schedule.eventually_root] with m hm
    rw [add_comm _ 1]
    exact hm.square
  · refine ⟨rootLoss Schedule.j, rootLoss_pos _, ?_⟩
    filter_upwards [actual_buffer_lower] with m hm a
    simpa only [rootIncome, harvest, add_zero, Schedule.z, Schedule.L] using hm a 0

end
end Erdos970.Research.Brun.Edge.Buffer
