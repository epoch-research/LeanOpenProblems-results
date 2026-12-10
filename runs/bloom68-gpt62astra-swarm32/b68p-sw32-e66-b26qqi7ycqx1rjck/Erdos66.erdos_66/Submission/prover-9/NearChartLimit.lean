import Submission.NearRows
import Submission.ChartLimit

/-! # From the near graph to the chart's near bad event

The physical count and the independent-endpoint baseline use exactly the same near interval.
Only the centered off-diagonal score is random in the upper bound on the physical error;
the baseline error and the loop allowance can be budgeted before taking a stage union.
-/

namespace Erdos66.Roll.Chart

open Finset ChartRows NearRows

variable (c : Roll.Chart)

/-- Both constructions select the integers whose (defined) key is active. -/
theorem pick_eq_realize (ω : Key → Bool) : c.pick ω = Mask.realize c.key ω := rfl

open scoped Classical in
/-- A slice counts its first summands, with the same support convention as the graph. -/
theorem slice_eq_card (ω : Key → Bool) (n : ℕ) (s : Finset ℕ) :
    c.slice ω n s = ((s.filter fun a =>
      a ∈ Mask.realize c.key ω ∧ n-a ∈ Mask.realize c.key ω).card : ℝ) := by
  simp only [slice, hit, pick_eq_realize, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one]
  apply sum_congr rfl
  intro a _
  by_cases h : a ∈ Mask.realize c.key ω ∧ n-a ∈ Mask.realize c.key ω <;> simp [h]

/-- No stage restriction is needed: the truncated antidiagonal is parametrized by `a ↦ (a,n-a)`,
even when the near interval is empty. -/
theorem near_eq_count (k n : ℕ) (ω : Key → Bool) :
    c.near k n ω = (NearRows.count c k n ω : ℝ) := by
  classical
  simp only [near, slice_eq_card, NearRows.count, card_filter, sum_D_eq_Ico]

/-- The independent-endpoint (fake) mean in natural first-summand coordinates. -/
theorem baseline_eq_sum_Ico (k n : ℕ) (p : Key → ℝ) :
    baseline c k n p = ∑ a ∈ Ico (c.place (k-1)) (n+1-c.place (k-1)),
      Mask.value p (c.key a) * Mask.value p (c.key (n-a)) :=
  sum_D_eq_Ico c k n (fun ab => Mask.value p (c.key ab.1) * Mask.value p (c.key ab.2))

/-- The same formula using the point marginal `(c.key a).elim 0 p`. -/
theorem baseline_eq_sum_Ico_elim (k n : ℕ) (p : Key → ℝ) :
    baseline c k n p = ∑ a ∈ Ico (c.place (k-1)) (n+1-c.place (k-1)),
      (c.key a).elim 0 p * (c.key (n-a)).elim 0 p := by
  rw [c.baseline_eq_sum_Ico]
  have h (a : ℕ) : Mask.value p (c.key a) = (c.key a).elim 0 p := by cases c.key a <;> rfl
  simp_rw [h]

variable {k n : ℕ} (p : Key → ℝ) (hp : ∀ u, p u ∈ Set.Icc (0 : ℝ) 1)
include hp

/-- Removing the diagonal changes the *signed* centered row by at most the baseline
error plus one loop allowance: the two diagonals both lie in `[0, loops]`. -/
theorem abs_near_sub_score_le (hn : n < c.place (k+1)) (ω : Key → Bool) (t : ℝ) :
    |(c.near k n ω - t) - (score c k n (Mask.bit ω) - score c k n p)| ≤
      |baseline c k n p - t| + loops c k n := by
  let d (q : Key → ℝ) := Mask.diag (V c k) (fun u v => W c k n u v) q
  have hd (q : Key → ℝ) (hq : ∀ u, q u ∈ Set.Icc (0 : ℝ) 1) :
      d q ∈ Set.Icc 0 (loops c k n) :=
    Mask.diag_mem_Icc _ _ q (fun _ _ => Nat.cast_nonneg _) (fun u _ => hq u)
  have hω := hd (Mask.bit ω) (fun u => by unfold Mask.bit; split_ifs <;> norm_num)
  have hdiag : |d (Mask.bit ω) - d p| ≤ loops c k n :=
    abs_le.mpr ⟨by linarith [hω.1, (hd p hp).2], by linarith [hω.2, (hd p hp).1]⟩
  have he : (c.near k n ω - t) - (score c k n (Mask.bit ω) - score c k n p) =
      (baseline c k n p - t) + (d (Mask.bit ω) - d p) := by
    rw [c.near_eq_count, count_eq hn, baseline_eq hn]
    dsimp only [d]; ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl hdiag)

/-- The deterministic triangle inequality used to transfer a centered score tail to a row tail. -/
theorem abs_near_sub_le (hn : n < c.place (k+1)) (ω : Key → Bool) (t : ℝ) :
    |c.near k n ω - t| ≤ |baseline c k n p - t| + loops c k n +
      |score c k n (Mask.bit ω) - score c k n p| := by
  exact sub_le_iff_le_add.mp
    ((abs_sub_abs_le_abs_sub _ _).trans (c.abs_near_sub_score_le p hp hn ω t))

/-- `b`, `l`, and `s` are absolute error allowances. The score inequality is strict because
`nearBad` includes the threshold itself; the other three budget inequalities can be weak. -/
theorem notMem_nearBad_of_score_lt (hn : n < c.place (k+1)) (z : ℕ → ℝ) (η : ℝ)
    (ω : Key → Bool) {b l s : ℝ} (hb : |baseline c k n p - z n| ≤ b)
    (hl : loops c k n ≤ l) (hs : |score c k n (Mask.bit ω) - score c k n p| < s)
    (hbudget : b + l + s ≤ η * c.scale k) : ω ∉ c.nearBad z η k n :=
  not_le.mpr (((c.abs_near_sub_le p hp hn ω (z n)).trans_lt
    (add_lt_add_of_le_of_lt (add_le_add hb hl) hs)).trans_le hbudget)

/-- Under the deterministic estimates, every bad mask lies in the closed score tail. The
threshold `s` is independent of the mask and can be chosen constant throughout the stage. -/
theorem nearBad_subset_score (hn : n < c.place (k+1)) (z : ℕ → ℝ) (η : ℝ)
    {b l s : ℝ} (hb : |baseline c k n p - z n| ≤ b) (hl : loops c k n ≤ l)
    (hbudget : b + l + s ≤ η * c.scale k) :
    c.nearBad z η k n ⊆ {ω | s ≤ |score c k n (Mask.bit ω) - score c k n p|} :=
  fun ω hω => le_of_not_gt fun hs =>
    c.notMem_nearBad_of_score_lt p hp hn z η ω hb hl hs hbudget hω

/-- In the other direction, a score deviation at least the bad-row threshold *plus*
the deterministic allowances forces a physical bad event. -/
theorem score_subset_nearBad (hn : n < c.place (k+1)) (z : ℕ → ℝ) (η : ℝ)
    {b l s : ℝ} (hb : |baseline c k n p - z n| ≤ b) (hl : loops c k n ≤ l)
    (hbudget : η * c.scale k + b + l ≤ s) :
    {ω | s ≤ |score c k n (Mask.bit ω) - score c k n p|} ⊆ c.nearBad z η k n := by
  intro ω hω
  change s ≤ |score c k n (Mask.bit ω) - score c k n p| at hω
  change η * c.scale k ≤ |c.near k n ω - z n|
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (c.abs_near_sub_score_le p hp hn ω (z n))
  linarith [(abs_le.mp h).1]

/-- Stagewise form for `exists_of_stage_bounds`, with no summation over the targets. -/
theorem nearBad_window_subset_score (k : ℕ) (z : ℕ → ℝ) (η : ℝ) {b l s : ℝ}
    (hb : ∀ n ∈ c.window k, |baseline c k n p - z n| ≤ b)
    (hl : ∀ n ∈ c.window k, loops c k n ≤ l) (hbudget : b + l + s ≤ η * c.scale k) :
    (⋃ n ∈ c.window k, c.nearBad z η k n) ⊆
      ⋃ n ∈ c.window k, {ω | s ≤ |score c k n (Mask.bit ω) - score c k n p|} :=
  Set.iUnion₂_mono fun n hn => c.nearBad_subset_score p hp (mem_Ico.mp hn).2 z η
    (hb n hn) (hl n hn) hbudget

end Erdos66.Roll.Chart
