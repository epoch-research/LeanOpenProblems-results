import Submission.E101.Weld.TileOverlap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Passing a common bad-list budget to the color test

`Y` may be fixed before the coloring is chosen. Only its domination of the
bad indicator is used here, not any stochastic origin or a crossing law.
-/

namespace E101.Weld

open Finset

/-- The centered empirical budget (2) at *every* index radius through `K`.
For the note's enlargement one takes `K = D*R`. -/
def BudgetSeed (Y : Tile → ℝ) (z : Tile) (K : ℕ) (η : ℝ) : Prop :=
  ∀ n ≤ K, (∑ u ∈ square z n, Y u) / (square z n).card ≤ η

theorem BudgetSeed.bad_le {Y : Tile → ℝ} {c : Coloring} {z : Tile} {K n : ℕ} {η : ℝ}
    (seed : BudgetSeed Y z K η) (hn : n ≤ K)
    (hdom : ∀ u ∈ square z n, (if c u = none then (1 : ℝ) else 0) ≤ Y u) :
    fraction c z n none ≤ η := by
  apply le_trans ?_ (seed n hn)
  unfold fraction count
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [natCast_card_filter]
  exact sum_le_sum hdom

/-- Budget-seed version of the obstruction. The two caps `pz,pw` are where
the crossing bill (3) is used; the bad fractions follow from (2). For example
one can take `δ = C₁*(B*ε+η)`. Domination is needed only on the finite crop
of test squares, and the coloring (but not the budget) may depend on a test. -/
theorem budget_seeds_agree {c : Coloring} {Y : Tile → ℝ} {o z w : Tile} {R K : ℕ} {η δ : ℝ}
    (hR : 0 < R) (hz : z ∈ square o R) (hw : w ∈ square o R) (hK : 4*R ≤ K)
    (hη : η ≤ 1/32) (hδ : δ < (1/32) * ((1-η)/2))
    (bz : BudgetSeed Y z K η) (bw : BudgetSeed Y w K η)
    (hdom : ∀ u ∈ square z (4*R) ∪ square w (4*R),
      (if c u = none then (1 : ℝ) else 0) ≤ Y u)
    (pz : ∀ n, TestRadius R n → fraction c z n (some true) * fraction c z n (some false) ≤ δ)
    (pw : ∀ n, TestRadius R n → fraction c w n (some true) * fraction c w n (some false) ≤ δ) :
    ∃ b : Bool, c z = some b ∧ c w = some b := by
  apply seeds_agree_of_tests hR hz hw hη
  · intro n hn
    exact ⟨bz.bad_le (hn.1.trans hK) (fun u hu => hdom u (mem_union_left _ (square_mono z hn.1 hu))),
      (pz n hn).trans_lt hδ⟩
  · intro n hn
    exact ⟨bw.bad_le (hn.1.trans hK) (fun u hu => hdom u (mem_union_right _ (square_mono w hn.1 hu))),
      (pw n hn).trans_lt hδ⟩

end E101.Weld
