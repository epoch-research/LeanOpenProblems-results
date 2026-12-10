import Submission.ArchBaseline

/-! # The mass of one half of the arcsine convolution -/

namespace Erdos66.Arch

open Finset Filter
open scoped BigOperators Topology

/-- Reflect the strict upper half onto the lower half, omitting the middle term
exactly when `n` is even. -/
theorem arc_conv_half (n : ℕ) :
    ∑ a ∈ range (n / 2 + 1), arc a * arc (n - a) =
      (1 + (if Even n then arc (n / 2) ^ 2 else 0)) / 2 := by
  let w (a : ℕ) := arc a * arc (n - a)
  change ∑ a ∈ range (n / 2 + 1), w a = _
  have hfull : ∑ a ∈ range (n + 1), w a = 1 := by
    simpa only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using arc_conv n
  have href : ∑ a ∈ Ico (n / 2 + 1) (n + 1), w a = ∑ a ∈ range (n - n / 2), w a := calc
    _ = ∑ a ∈ Ico (n / 2 + 1) (n + 1), w (n - a) := by
      refine sum_congr rfl fun a ha ↦ ?_
      have ha' : a ≤ n := Nat.lt_succ_iff.mp (mem_Ico.mp ha).2
      simp only [w, Nat.sub_sub_self ha', mul_comm]
    _ = _ := by
      simpa only [Nat.sub_self, Nat.Ico_zero_eq_range, Nat.add_sub_add_right] using
        (sum_Ico_reflect w (n / 2 + 1) (n := n) le_rfl)
  have h := sum_range_add_sum_Ico w (show n / 2 + 1 ≤ n + 1 by omega)
  rw [href, hfull] at h
  split_ifs with he
  · obtain ⟨k, hk⟩ := he
    have hmid : n - n / 2 = n / 2 := by omega
    rw [hmid] at h
    have hlast := sum_range_succ w (n / 2)
    have hw : w (n / 2) = arc (n / 2) ^ 2 := by simp only [w, hmid, pow_two]
    rw [hw] at hlast
    linarith
  · rw [Nat.even_iff] at he
    rw [show n - n / 2 = n / 2 + 1 by omega] at h
    linarith

/-- Explicit decay of the parity correction in `arc_conv_half`. -/
theorem arc_diag_le (n : ℕ) :
    (if Even n then arc (n / 2) ^ 2 else 0) ≤ 1 / ((n / 2 : ℕ) + 1 : ℝ) := by
  split_ifs
  · exact (le_div_iff₀ (by positivity)).2 (arc_sq_mul_le_one (n / 2))
  · positivity

theorem arc_diag_tendsto :
    Tendsto (fun n : ℕ ↦ if Even n then arc (n / 2) ^ 2 else 0) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ by split_ifs <;> positivity) arc_diag_le
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Nat.tendsto_div_const_atTop two_ne_zero))

theorem arc_conv_half_tendsto :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ range (n / 2 + 1), arc a * arc (n - a)) atTop (𝓝 (1 / 2)) := by
  simp_rw [arc_conv_half]
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add arc_diag_tendsto).div_const 2

/-- Uniform bound on the first `q` summands, including the empty prefix. -/
theorem arc_conv_prefix_le (n q : ℕ) :
    ∑ a ∈ range q, arc a * arc (n - a) ≤
      2 * Real.sqrt q / Real.sqrt (((n + 1 - q : ℕ) : ℝ) + 1) := by
  cases q with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one]
    exact (le_div_iff₀ (Real.sqrt_pos.2 (by positivity))).2 (endpointMass_mul_sqrt_le n m)

/-- In the lower half, the omitted prefix can be bounded just in terms of
its relative length `q / n`, uniformly in `n`. -/
theorem arc_conv_prefix_le_sqrt {n q : ℕ} (hn : 0 < n) (hq : q ≤ n / 2 + 1) :
    ∑ a ∈ range q, arc a * arc (n - a) ≤ 2 * Real.sqrt (2 * ((q : ℝ) / n)) := by
  refine (arc_conv_prefix_le n q).trans ?_
  rw [mul_div_assoc, ← Real.sqrt_div (Nat.cast_nonneg q)]
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hn)]
  have hden : n ≤ 2 * ((n + 1 - q) + 1) := by omega
  have hden' : (n : ℝ) ≤ 2 * (((n + 1 - q : ℕ) : ℝ) + 1) := by exact_mod_cast hden
  nlinarith [mul_le_mul_of_nonneg_left hden' (Nat.cast_nonneg (α := ℝ) q)]

end Erdos66.Arch
