import Submission.FarStage
import Submission.FarWeight
import Submission.FarAbsorb

/-! # Far edges with a bounded small summand

For every fixed `N`, the bottom period at `y = n - x` eventually exceeds every
`x < N`. The lag at `y` also pays for the selector bound on its actual key.
Neither conclusion requires a proper stage, or even a positive value, at `x`.
-/

namespace Erdos66.Schedule.Ladder
open Filter

variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable (S : Schedule.Ladder P a r F c pad)

/-- The bottom index is at least half the stage index, and `B` is strictly increasing. -/
theorem tendsto_D : Tendsto S.D atTop atTop := by
  refine tendsto_atTop.2 fun N => (eventually_ge_atTop (2 * N)).mono fun t ht => ?_
  exact (show N ≤ S.W.b t by have := S.W.half t; omega).trans (S.B_strict.id_le _)

/-- The full lag before the large endpoint gives a gap at the target tier. -/
private theorem startup_log_gap {t j n : ℕ} (hc : 32 ≤ c) (htj : t ≤ j)
    (hk : 65 ≤ S.k t) (hn : S.B (t + 32) ≤ n) :
    Real.log ((n : ℝ) + 1) / (8 * ((S.k j : ℝ) + 1) ^ 192) ≤
      Real.log ((n : ℝ) / S.B t) := by
  have hn₂ : (2 : ℝ) ≤ n := by
    exact_mod_cast (show 2 ≤ t + 32 by omega).trans ((S.B_strict.id_le _).trans hn)
  have hlog : Real.log ((n : ℝ) + 1) ≤ 32 * Real.log n := calc
    _ ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity)
      (by nlinarith only [hn₂, sq_nonneg ((n : ℝ) - 2)])
    _ = 2 * Real.log n := by rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.log_natCast_nonneg n)
  have hden : (S.k t : ℝ) ≤ 8 * ((S.k j : ℝ) + 1) ^ 192 := calc
    (S.k t : ℝ) ≤ (S.k j : ℝ) := by exact_mod_cast S.W.mono htj
    _ ≤ (S.k j : ℝ) + 1 := by linarith
    _ ≤ ((S.k j : ℝ) + 1) ^ 192 := le_self_pow₀ (by simp) (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  calc
    _ ≤ 32 * Real.log n / (S.k t : ℝ) := div_le_div₀ (by positivity) hlog
      (Nat.cast_pos.mpr (S.W.positive t)) hden
    _ ≤ _ := by simpa only [Nat.cast_ofNat, div_mul_eq_mul_div] using S.lag_gap t 32 n hc hk hn

namespace Aligned
variable {S} {A : Geom.Layout} (H : S.Aligned 32 A)
include H

/-- Pointwise selector gain for a large summand in a proper stage of tier at least 65.
The other summand and its tier do not enter the estimate. -/
theorem keyProb_le_target_gain {y n : ℕ} (hc : 32 ≤ c) (hcut : S.B 32 ≤ y)
    (hyn : y ≤ n) (hny : n ≤ 2 * y) (hk : 65 ≤ S.k (S.occ 32 y)) :
    (S.keyProb 32 A (A.key y) : ℝ) ≤ 2 * (1 + Real.log ((n : ℝ) + 1)) *
      Real.exp (-Real.log ((n : ℝ) + 1) / (16 * ((S.k (S.occ 32 n) : ℝ) + 1) ^ 192)) := by
  let t := S.occ 32 y
  let j := S.occ 32 n
  let X := Real.log ((n : ℝ) + 1)
  have hX : 0 ≤ X := Real.log_nonneg (by simp)
  have hn : 0 < n := (S.B_pos 32).trans_le (hcut.trans hyn)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hstart : S.B (t + 32) ≤ y := (S.occ_spec hcut).1
  have hBy : 2 * S.B t ≤ y := by
    refine le_trans ?_ hstart
    by_contra! h
    exact (S.B_strict (show t < t + 32 by omega)).ne'
      (Nat.eq_of_dvd_of_lt_two_mul (S.B_pos _).ne' (S.B_dvd_B (Nat.le_add_right t 32)) h)
  have hgap := S.startup_log_gap hc (S.occ_mono 32 hyn) hk (hstart.trans hyn)
  have hD : (1 : ℝ) ≤ S.D t := by exact_mod_cast S.B_pos (S.W.b t)
  calc
    _ ≤ √(4 * (S.B t : ℝ) * X / ((S.D t : ℝ) * n)) := by
      simpa only [Geom.Layout.key, H.stage_eq] using S.keyProb_keyAt_le_target H hyn hBy hny hn
    _ ≤ √(4 * X * (S.B t : ℝ) / n) := by
      rw [mul_right_comm 4 X (S.B t : ℝ)]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hn'
        (le_mul_of_one_le_left hn'.le hD))
    _ ≤ √(4 * X) * Real.exp (-X / (16 * ((S.k j : ℝ) + 1) ^ 192)) :=
      Far.sqrt_mul_div_le_gain (by positivity) (Nat.cast_pos.mpr (S.B_pos t)) hn' hgap
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hX, sq_nonneg X]⟩

/-- A single cutoff on `n` works for all bounded summands, including `x = 0`.
In particular, the result applies on the far edges without using their stage separation. -/
theorem eventually_farStartup (hc : 34 ≤ c) (N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℕ, x < N → x + y = n →
      x < S.D (S.occ 32 y) ∧
      (S.keyProb 32 A (A.key y) : ℝ) ≤ 2 * (1 + Real.log ((n : ℝ) + 1)) *
        Real.exp (-Real.log ((n : ℝ) + 1) / (16 * ((S.k (S.occ 32 n) : ℝ) + 1) ^ 192)) := by
  have ho := S.tendsto_occ 32
  obtain ⟨Y, hY⟩ := eventually_atTop.1 <|
    ((S.tendsto_D.comp ho).eventually_ge_atTop N).and
      (((S.W.divergent.comp ho).eventually_ge_atTop 65).and (eventually_ge_atTop (S.B 32)))
  filter_upwards [eventually_ge_atTop (2 * N), eventually_ge_atTop (N + Y)] with n hn hnY x y hx hsum
  obtain ⟨hD, hk, hy⟩ := hY y (by omega)
  exact ⟨hx.trans_le hD, H.keyProb_le_target_gain (by omega) hy (by omega) (by omega) hk⟩

end Aligned
end Erdos66.Schedule.Ladder
