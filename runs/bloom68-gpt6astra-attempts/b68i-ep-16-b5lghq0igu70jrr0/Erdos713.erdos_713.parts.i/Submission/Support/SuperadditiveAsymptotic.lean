import Mathlib

/-!
# A Fekete reduction for eventually linearly bounded superadditive sequences

Only standard Mathlib results are used. In particular, this file does not import
any problem statement or conjectural declaration.
-/

namespace Erdos713

open Filter
open scoped Topology

/-- An eventually linearly bounded superadditive real sequence has a limiting
ratio. Every positive-index ratio is at most the limit, and the limit is at most
the eventual linear upper-bound constant. No sign assumption on `a` is needed. -/
theorem exists_ratio_limit_of_superadditive (a : ℕ → ℝ)
    (hadd : ∀ m n, a m + a n ≤ a (m + n)) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, a n ≤ C * (n : ℝ)) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 c) ∧
      (∀ n : ℕ, n ≠ 0 → a n / (n : ℝ) ≤ c) ∧ c ≤ C := by
  have hsub : Subadditive (fun n => -a n) := by
    intro m n
    dsimp
    linarith [hadd m n]
  have hbound : ∀ᶠ n : ℕ in atTop, a n / (n : ℝ) ≤ C := by
    filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    exact (div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr hn
  have hbdd : BddBelow (Set.range (fun n : ℕ => -a n / (n : ℝ))) := by
    apply Filter.IsBoundedUnder.bddBelow_range
    refine ⟨-C, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hbound] with n hn
    simpa only [neg_div] using neg_le_neg hn
  have hlim : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 (-hsub.lim)) := by
    simpa only [neg_div, neg_neg] using (hsub.tendsto_lim hbdd).neg
  refine ⟨-hsub.lim, hlim, ?_, le_of_tendsto hlim hbound⟩
  intro n hn
  have h := hsub.lim_le_div hbdd hn
  rw [neg_div] at h
  linarith

/-- A nonzero ratio limit gives asymptotic equivalence to the corresponding
linear function. -/
theorem isEquivalent_linear_of_ratio_tendsto {a : ℕ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hlim : Tendsto (fun n : ℕ => a n / (n : ℝ)) atTop (𝓝 c)) :
    Asymptotics.IsEquivalent atTop a (fun n : ℕ => c * (n : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  change Tendsto (fun n : ℕ => a n / (c * (n : ℝ))) atTop (𝓝 1)
  simpa only [Pi.div_apply, div_div, mul_comm, div_self hc] using hlim.div_const c

/-- In particular, if one positive-index term is positive, then an eventually
linearly bounded superadditive sequence is asymptotic to `c*n` for some `c > 0`. -/
theorem exists_pos_linear_asymptotic_of_superadditive (a : ℕ → ℝ)
    (hadd : ∀ m n, a m + a n ≤ a (m + n))
    (hpos : ∃ k : ℕ, 0 < k ∧ 0 < a k) {C : ℝ}
    (hC : ∀ᶠ n : ℕ in atTop, a n ≤ C * (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ C ∧
      Asymptotics.IsEquivalent atTop a (fun n : ℕ => c * (n : ℝ)) := by
  obtain ⟨c, hlim, hrat, hcC⟩ := exists_ratio_limit_of_superadditive a hadd hC
  obtain ⟨k, hk, hka⟩ := hpos
  have hc : 0 < c := (div_pos hka (Nat.cast_pos.mpr hk)).trans_le (hrat k hk.ne')
  exact ⟨c, hc, hcC, isEquivalent_linear_of_ratio_tendsto hc.ne' hlim⟩

end Erdos713
