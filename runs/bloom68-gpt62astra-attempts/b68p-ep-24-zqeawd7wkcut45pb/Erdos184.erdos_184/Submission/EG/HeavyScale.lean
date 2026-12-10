import Submission.EG.HeavyBlocks

/-! # Fixed powers in the uniform heavy-pair argument -/

namespace EG.Heavy
open Cores Filter Real

noncomputable def coreRate (n : ℕ) : ℝ := (n : ℝ)^(998/1000 : ℝ)
noncomputable def threshold (n : ℕ) : ℝ := (n : ℝ)^(196/100 : ℝ)
noncomputable def blockRate (n : ℕ) : ℝ := (1/8 : ℝ) * (n : ℝ)^(958/1000 : ℝ)

theorem count_scale {S E C} (hc : Family S E (coreRate S.card) C) :
    (C.card : ℝ) ≤ (S.card : ℝ)^(2/1000 : ℝ) := by
  rcases Nat.eq_zero_or_pos S.card with hn | hn
  · have hempty : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun A ha => by
      have := hc.two_le A ha
      have := Finset.card_le_card (hc.sub A ha)
      omega)
    simp only [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hp : 0 < (S.card : ℝ) := by exact_mod_cast hn
    have hpos : 0 < coreRate S.card := rpow_pos_of_pos hp _
    calc
      _ ≤ (S.card : ℝ) / coreRate S.card := hc.count_le hpos
      _ = _ := by rw [show (2/1000 : ℝ) = 1 - 998/1000 by norm_num, rpow_sub hp, rpow_one, coreRate]

theorem budget_scale {n t : ℕ} (ht : (t : ℝ) ≤ (n : ℝ)^(2/1000 : ℝ)) :
    (t : ℝ)^2 * threshold n ≤ (n : ℝ)^(1964/1000 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [threshold, zero_rpow] at *
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ((n : ℝ)^(2/1000 : ℝ))^2 * threshold n := by
      gcongr; exact rpow_nonneg (Nat.cast_nonneg _) _
    _ = _ := by
      rw [show (1964/1000 : ℝ) = 2/1000 * ((2 : ℕ) : ℝ) + 196/100 by norm_num,
        rpow_add hp, rpow_mul_natCast hp.le, threshold]

/-- The numerical dichotomy applied to the two scale-free cut estimates.
Even `h/4` surviving internal expansion suffices for the `1/8` version.
In the small-minority case we retain at least half the heavy threshold. -/
theorem cut_scale {n : ℕ} (hn : 1 ≤ n) {u w k : ℝ} (hu : 0 ≤ u) (hun : u ≤ (n : ℝ))
    (hcore : coreRate n / 4 * w ≤ k) (hpair : w < u → threshold n ≤ k + n*w) : blockRate n * u ≤ k := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  let δ := (n : ℝ)^(-4/100 : ℝ)
  have hδ : 0 ≤ δ := rpow_nonneg hp.le _
  have hδ1 : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num : (-4/100 : ℝ) ≤ 0)
  by_cases hw : u * δ / 2 ≤ w
  · have heq : coreRate n * δ = (n : ℝ)^(958/1000 : ℝ) := by
      dsimp only [coreRate, δ]
      rw [← rpow_add hp]; norm_num
    calc
      _ = coreRate n / 4 * (u * δ / 2) := by rw [blockRate, ← heq]; ring
      _ ≤ coreRate n / 4 * w := mul_le_mul_of_nonneg_left hw (div_nonneg (rpow_nonneg hp.le _) (by norm_num))
      _ ≤ _ := hcore
  · have hw' := lt_of_not_ge hw
    have hwu : w < u := by linarith only [hw', mul_le_mul_of_nonneg_left hδ1 hu, hu]
    have heq : (n : ℝ) ^ (2 : ℝ) * δ = threshold n := by
      dsimp only [threshold, δ]
      rw [← rpow_add hp]; norm_num
    have hloss : (n : ℝ) * w ≤ threshold n / 2 := by
      calc
        _ ≤ (n : ℝ) * (u * δ / 2) := mul_le_mul_of_nonneg_left hw'.le hp.le
        _ ≤ (n : ℝ) * (n * δ / 2) := by gcongr
        _ = _ := by rw [← heq, rpow_two]; ring
    have hhalf : threshold n / 2 ≤ k := by linarith [hpair hwu]
    have hnrate : (n : ℝ)^(958/1000 : ℝ) * n ≤ threshold n := by
      calc
        _ = (n : ℝ)^((958/1000 : ℝ) + 1) := by rw [rpow_add hp, rpow_one]
        _ ≤ _ := rpow_le_rpow_of_exponent_le hn1 (by norm_num : (958/1000 : ℝ) + 1 ≤ 196/100)
    calc
      _ ≤ blockRate n * n := mul_le_mul_of_nonneg_left hun (by unfold blockRate; positivity)
      _ ≤ threshold n / 2 := by
        unfold blockRate
        nlinarith only [hnrate, (show 0 ≤ threshold n from rpow_nonneg hp.le _)]
      _ ≤ _ := hhalf

/-- The cutoff is absolute, depending on none of the graphs, cores, or routes. -/
theorem eventually_rate : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (n : ℝ)^(94/100 : ℝ) ≤ blockRate n := by
  have hgap : ∀ᶠ n : ℕ in atTop, 8 ≤ (n : ℝ)^(18/1000 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18/1000)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 8
  filter_upwards [eventually_ge_atTop (1 : ℕ), hgap] with n hn hg
  refine ⟨hn, ?_⟩
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [blockRate, show (958/1000 : ℝ) = 94/100 + 18/1000 by norm_num, rpow_add hp]
  nlinarith only [mul_le_mul_of_nonneg_left hg (rpow_nonneg hp.le (94/100 : ℝ))]

end EG.Heavy
