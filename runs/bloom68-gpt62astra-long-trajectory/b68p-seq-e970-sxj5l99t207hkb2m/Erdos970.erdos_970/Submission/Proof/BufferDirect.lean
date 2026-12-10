import Submission.Proof.BufferConclusion
import Submission.Proof.CubeMissing

/-! # Direct first-hit payments in the buffered prefix

The scheduled cut splits the cube-to-square band. Rows at or below the cut
are terminal at the root, so their positive-part savings are already paid
at depth one. The complementary rows form the half-open tail band.
-/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Filter Real
noncomputable section

/-- The direct rows included in the root's prime prefix. -/
def innerPart (T : ℝ) : Finset ℕ := (Pressure.band T).filter (fun p => (p : ℝ) ≤ Schedule.z T)

private theorem innerPart_subset_terminal {T : ℝ}
    (root : Schedule.RootFeasible T (Schedule.V T) (Schedule.Y T) (Schedule.H T)
      (Schedule.s T) (Schedule.z T)) (hV : 3 ≤ Schedule.V T) (hH : 0 ≤ Schedule.H T) :
    innerPart T ⊆ terminalPart Schedule.j (Schedule.h T) T (Schedule.V T) (Schedule.s T)
      (Nat.primesLE ⌊Schedule.z T⌋₊) := by
  intro p hp
  obtain ⟨hband, hpz⟩ := mem_filter.mp hp
  obtain ⟨hprime, hcube, _⟩ := mem_edgeChildren.mp hband
  have hT := zero_lt_two.trans_le root.two_le_length
  have hlo : T ^ (1 / Schedule.V T) < (p : ℝ) :=
    (rpow_le_rpow_of_exponent_le (one_le_two.trans root.two_le_length)
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hV)).trans_lt hcube
  have hlog := log_lt_log (rpow_pos_of_pos hT _) hcube
  rw [log_rpow hT] at hlog
  rw [terminalPart, mem_filter, activeRows, mem_filter, lastRows, mem_filter, mem_edgeChildren, root.cut]
  refine ⟨⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpz, hprime⟩,
    (Nat.floor_lt (rpow_nonneg hT.le _)).mpr hlo⟩, ⟨⟨hprime, hlo, hpz⟩, ?_⟩⟩
  change log T < 3 * log p + Schedule.H T
  linarith only [hlog, hH]

/-- The first level of root income includes every inner direct-row saving. -/
theorem direct_inner : ∀ᶠ m : ℕ in atTop, ∀ a : ℤ,
    (∑ p ∈ innerPart m, max 0 (2 * primaryUnit ((m : ℝ) / p) - Pressure.firstHit a m p)) ≤
      rootIncome m a 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually Schedule.eventually_root,
    tendsto_natCast_atTop_atTop.eventually Schedule.eventually_scales,
    (Schedule.tendsto_V.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 3] with m root hsc hV a
  obtain ⟨hh, _, _, _, _, hY⟩ := hsc
  have hH : 0 ≤ Schedule.H m := by rw [Schedule.H_eq]; linarith only [hh]
  have hactive : Schedule.Y m ≤ log m := hY
  simp only [rootIncome, harvest, if_pos hactive, sum_const_zero, add_zero]
  calc
    _ = ∑ p ∈ innerPart m, income (-1) m p 1 a m := by
      simp only [income, if_neg (by norm_num : (-1 : ℝ) ≠ 1), one_mul, Pressure.firstHit]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (innerPart_subset_terminal root hV hH)
      (fun _ _ _ => income_nonneg ..)

/-- Splitting at the inclusive buffered cut preserves the sum of any real row weights. -/
theorem band_partition : ∀ᶠ m : ℕ in atTop, ∀ f : ℕ → ℝ,
    (∑ p ∈ innerPart m, f p) + (∑ p ∈ Tail.band (log m) (Schedule.H m) 0, f p) =
      ∑ p ∈ Pressure.band m, f p := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually Schedule.eventually_scales,
    eventually_gt_atTop (1 : ℕ)] with m hsc hm f
  have hm' : 1 < (m : ℝ) := Nat.one_lt_cast.mpr hm
  have hpos := zero_lt_one.trans hm'
  obtain ⟨_, hroom, _, _, _, hY⟩ := hsc
  have hwidth : 100 * (Schedule.H m + 1) ≤ log m := hroom.trans hY
  have hcube : (m : ℝ) ^ (1 / 3 : ℝ) ≤ Schedule.z m := by
    rw [rpow_def_of_pos hpos, Schedule.z, Schedule.L, exp_le_exp]
    linarith only [hwidth, log_pos hm']
  have htop : Tail.cut (log m) 0 = (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Tail.cut, sub_zero, exp_half, exp_log hpos, sqrt_eq_rpow]
  have htail : (Pressure.band m).filter (fun p : ℕ => ¬ (p : ℝ) ≤ Schedule.z m) =
      Tail.band (log m) (Schedule.H m) 0 := by
    ext p
    rw [mem_filter, not_le, Pressure.band, mem_edgeChildren, Tail.mem_band, htop]
    exact ⟨fun ⟨⟨hp, _, hhi⟩, hz⟩ => ⟨hp, hz, hhi⟩,
      fun ⟨hp, hz, hhi⟩ => ⟨⟨hp, hcube.trans_lt hz, hhi⟩, hz⟩⟩
  rw [← htail]
  exact sum_filter_add_sum_filter_not (Pressure.band m) (fun p => (p : ℝ) ≤ Schedule.z m) f

end
end Erdos970.Research.Brun.Edge.Buffer
