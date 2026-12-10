import Submission.DeletionLink
import Submission.SmallKernels
import Submission.Kernel413
import Submission.PerfectBoundary

/-!
# Three forbidden matching edges in ranks two, three, and four

The exact kernels at `(7,2,3)`, `(10,3,3)`, and `(13,4,3)` propagate by
largest-vertex deletion/link. The cover size `n.choose r - (n-2).choose r`
satisfies the same Pascal recurrence. The unconditional maximum lower bound
then identifies the extremal count, without a separate clique/cover comparison.
Together with the two boundary formulas, this proves the original EMC formula
for `k = 3`, `2 ≤ r ≤ 4`, and every `n ≥ r*3-1`.
-/

namespace Erdos1020

/-- Pascal's identity for the size of the family meeting a fixed two-set. -/
theorem three_star_pascal (n r : ℕ) (hn : 2 ≤ n) (hr : 1 ≤ r) :
    (n + 1).choose r - (n + 1 - 2).choose r =
      (n.choose r - (n - 2).choose r) +
        (n.choose (r - 1) - (n - 2).choose (r - 1)) := by
  have hp : (n + 1).choose r = n.choose (r - 1) + n.choose r := by
    simpa only [Nat.sub_add_cancel hr] using Nat.choose_succ_succ' n (r - 1)
  have hq : (n + 1 - 2).choose r =
      (n - 2).choose (r - 1) + (n - 2).choose r := by
    rw [show n + 1 - 2 = (n - 2) + 1 by omega]
    simpa only [Nat.sub_add_cancel hr] using Nat.choose_succ_succ' (n - 2) (r - 1)
  have h₁ := Nat.choose_le_choose r (Nat.sub_le n 2)
  have h₂ := Nat.choose_le_choose (r - 1) (Nat.sub_le n 2)
  rw [hp, hq]
  omega

/-- Propagate a cover upper bound when the preceding rank has that upper bound. -/
private theorem propagate_three_star_bound (r N : ℕ) (hr : 2 ≤ r)
    (hN : 2 ≤ N) (hNr : r * 3 ≤ N + 1)
    (hbase : sSup (admissibleEdgeCounts N r 3) ≤
      N.choose r - (N - 2).choose r)
    (hlink : ∀ n, N ≤ n → sSup (admissibleEdgeCounts n (r - 1) 3) ≤
      n.choose (r - 1) - (n - 2).choose (r - 1))
    (n : ℕ) (hn : N ≤ n) :
    sSup (admissibleEdgeCounts n r 3) ≤ n.choose r - (n - 2).choose r := by
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
    calc
      sSup (admissibleEdgeCounts (n + 1) r 3) ≤
          sSup (admissibleEdgeCounts n r 3) +
            sSup (admissibleEdgeCounts n (r - 1) 3) :=
        sSup_admissibleEdgeCounts_succ_le n r 3 hr (by decide) (by omega)
      _ ≤ (n.choose r - (n - 2).choose r) +
          (n.choose (r - 1) - (n - 2).choose (r - 1)) :=
        Nat.add_le_add ih (hlink n hn)
      _ = (n + 1).choose r - (n + 1 - 2).choose r :=
        (three_star_pascal n r (hN.trans hn) (by omega)).symm

/-- Rank two propagates from seven vertices using the rank-one upper bound two. -/
theorem sSup_admissibleEdgeCounts_three_rank_two_le (n : ℕ) (hn : 7 ≤ n) :
    sSup (admissibleEdgeCounts n 2 3) ≤ n.choose 2 - (n - 2).choose 2 := by
  apply propagate_three_star_bound 2 7 (by decide) (by decide) (by decide) ?_ ?_ n hn
  · rw [sSup_admissibleEdgeCounts_7_2_3]
    decide
  · intro m hm
    have h := sSup_admissibleEdgeCounts_uniform_one_le m 3
    simp only [Nat.reduceSub, Nat.choose_one_right]
    omega

/-- Rank three propagates from ten vertices using the rank-two upper bound. -/
theorem sSup_admissibleEdgeCounts_three_rank_three_le (n : ℕ) (hn : 10 ≤ n) :
    sSup (admissibleEdgeCounts n 3 3) ≤ n.choose 3 - (n - 2).choose 3 := by
  apply propagate_three_star_bound 3 10 (by decide) (by decide) (by decide) ?_ ?_ n hn
  · rw [sSup_admissibleEdgeCounts_10_3_3]
    decide
  · intro m hm
    exact sSup_admissibleEdgeCounts_three_rank_two_le m (by omega)

/-- Rank four propagates from thirteen vertices using the rank-three upper bound. -/
theorem sSup_admissibleEdgeCounts_three_rank_four_le (n : ℕ) (hn : 13 ≤ n) :
    sSup (admissibleEdgeCounts n 4 3) ≤ n.choose 4 - (n - 2).choose 4 := by
  apply propagate_three_star_bound 4 13 (by decide) (by decide) (by decide) ?_ ?_ n hn
  · rw [sSup_admissibleEdgeCounts_13_4_3]
    decide
  · intro m hm
    exact sSup_admissibleEdgeCounts_three_rank_three_le m (by omega)

/-- Above the two boundary sizes, the two-vertex cover is extremal in ranks 2–4. -/
theorem sSup_admissibleEdgeCounts_three_eq_star (r n : ℕ)
    (hr : 2 ≤ r) (hr4 : r ≤ 4) (hn : r * 3 + 1 ≤ n) :
    sSup (admissibleEdgeCounts n r 3) = n.choose r - (n - 2).choose r := by
  apply le_antisymm
  · interval_cases r
    · exact sSup_admissibleEdgeCounts_three_rank_two_le n (by omega)
    · exact sSup_admissibleEdgeCounts_three_rank_three_le n (by omega)
    · exact sSup_admissibleEdgeCounts_three_rank_four_le n (by omega)
  · have h := max_lower_bound n r 3 (by omega) (by decide) (by omega)
    rw [show n - 3 + 1 = n - 2 by omega] at h
    exact (le_max_right _ _).trans h

/-- Exact rank-two cover value for every `n ≥ 7`. -/
theorem sSup_admissibleEdgeCounts_three_rank_two (n : ℕ) (hn : 7 ≤ n) :
    sSup (admissibleEdgeCounts n 2 3) = n.choose 2 - (n - 2).choose 2 :=
  sSup_admissibleEdgeCounts_three_eq_star 2 n (by decide) (by decide) hn

/-- Exact rank-three cover value for every `n ≥ 10`. -/
theorem sSup_admissibleEdgeCounts_three_rank_three (n : ℕ) (hn : 10 ≤ n) :
    sSup (admissibleEdgeCounts n 3 3) = n.choose 3 - (n - 2).choose 3 :=
  sSup_admissibleEdgeCounts_three_eq_star 3 n (by decide) (by decide) hn

/-- Exact rank-four cover value for every `n ≥ 13`. -/
theorem sSup_admissibleEdgeCounts_three_rank_four (n : ℕ) (hn : 13 ≤ n) :
    sSup (admissibleEdgeCounts n 4 3) = n.choose 4 - (n - 2).choose 4 :=
  sSup_admissibleEdgeCounts_three_eq_star 4 n (by decide) (by decide) hn

/-- The original EMC formula for three forbidden matching edges, ranks 2–4,
and every admissible ambient size. -/
theorem formula_three_small_rank (r n : ℕ) (hr : 2 ≤ r) (hr4 : r ≤ 4)
    (hn : r * 3 - 1 ≤ n) :
    sSup (admissibleEdgeCounts n r 3) =
      max ((r * 3 - 1).choose r) (n.choose r - (n - 3 + 1).choose r) := by
  rcases lt_trichotomy n (r * 3) with hlt | heq | hgt
  · have heq : n = r * 3 - 1 := by omega
    subst n
    exact formula_at_min_n r 3 (by omega) (by decide)
  · subst n
    exact formula_at_mul r 3 (by omega) (by decide)
  · apply le_antisymm
    · rw [sSup_admissibleEdgeCounts_three_eq_star r n hr hr4 (by omega),
        show n - 3 + 1 = n - 2 by omega]
      exact le_max_right _ _
    · exact max_lower_bound n r 3 (by omega) (by decide) hn

/-- Rank-two EMC for every admissible `n`. -/
theorem formula_three_rank_two (n : ℕ) (hn : 5 ≤ n) :
    sSup (admissibleEdgeCounts n 2 3) =
      max 10 (n.choose 2 - (n - 3 + 1).choose 2) :=
  formula_three_small_rank 2 n (by decide) (by decide) hn

/-- Rank-three EMC for every admissible `n`. -/
theorem formula_three_rank_three (n : ℕ) (hn : 8 ≤ n) :
    sSup (admissibleEdgeCounts n 3 3) =
      max 56 (n.choose 3 - (n - 3 + 1).choose 3) :=
  formula_three_small_rank 3 n (by decide) (by decide) hn

/-- Rank-four EMC for every admissible `n`. -/
theorem formula_three_rank_four (n : ℕ) (hn : 11 ≤ n) :
    sSup (admissibleEdgeCounts n 4 3) =
      max 330 (n.choose 4 - (n - 3 + 1).choose 4) :=
  formula_three_small_rank 4 n (by decide) (by decide) hn

end Erdos1020
