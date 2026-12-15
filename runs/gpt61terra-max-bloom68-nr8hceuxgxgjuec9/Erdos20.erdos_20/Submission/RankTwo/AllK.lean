import Submission.RankTwo.OddDegreeLower

/-!
# Verified all-petal rank-two estimates

Both parity branches of the proposed Chvátal–Hanson expression are
achieved by explicit finite graphs, so the expression plus one is a lower
bound for `f 2 k`.  The upper bound is a proved maximum-matching bound;
we do not assert the sharp Chvátal–Hanson graph upper bound or the original
Erdős 20 conjecture.
-/

namespace Erdos20RankTwoAll

/-- All positive petal counts: the proposed Chvátal–Hanson expression is
    attained by an explicit rank-two sunflower-free family.  This establishes
    only the lower bound on `f`, not the universal graph theorem. -/
theorem f_two_ge_chvatal_expression (k : ℕ) (hk : 1 ≤ k) :
    chvatalHansonExpr (k - 1) + 1 ≤ Erdos20.f 2 k := by
  by_cases hk1 : k = 1
  · subst k
    norm_num [chvatalHansonExpr, Erdos20Analysis.f_one_petal]
  · have hk2 : 2 ≤ k := by omega
    let t := (k - 1) / 2
    rcases Nat.mod_two_eq_zero_or_one (k - 1) with heven | hodd
    · have hd : k - 1 = 2 * t := by dsimp [t]; omega
      have hkt : k = 2 * t + 1 := by omega
      have ht : 1 ≤ t := by omega
      rw [hd, hkt]
      exact f_two_odd_ge_chvatal_expression t ht
    · have hd : k - 1 = 2 * t + 1 := by dsimp [t]; omega
      have hkt : k = 2 * t + 2 := by omega
      rw [hd, hkt]
      exact f_two_even_ge_chvatal_expression t

/-- Explicit all-k interval.  The upper endpoint is generally not sharp. -/
theorem f_two_bounds_all_positive (k : ℕ) (hk : 1 ≤ k) :
    chvatalHansonExpr (k - 1) + 1 ≤ Erdos20.f 2 k ∧
      Erdos20.f 2 k ≤ ((k - 1) * (2 * (k - 1) + max 2 (k - 2))) / 2 + 1 :=
  ⟨f_two_ge_chvatal_expression k hk, f_two_le_augmented k⟩

/-- Combine both proven upper bounds; unlike the augmented bound alone this
    also gives the exact upper threshold when `k = 2`. -/
theorem f_two_le_both_quadratics (k : ℕ) :
    Erdos20.f 2 k ≤
      min ((k - 1) * (2 * (k - 2) + 1) + 1)
        (((k - 1) * (2 * (k - 1) + max 2 (k - 2))) / 2 + 1) :=
  (Nat.le_min).mpr ⟨f_two_le_quadratic k, f_two_le_augmented k⟩

/-- Some concrete consequences, illustrating that the all-k interval is
    not being claimed to be exact. -/
theorem f_two_four_bounds : 11 ≤ Erdos20.f 2 4 ∧ Erdos20.f 2 4 ≤ 13 := by
  have hl := f_two_even_ge_near_clique 1
  have hu := f_two_le_augmented 4
  norm_num at hl hu ⊢
  exact ⟨hl, hu⟩

theorem f_two_five_bounds : 21 ≤ Erdos20.f 2 5 ∧ Erdos20.f 2 5 ≤ 23 := by
  have hl := f_two_odd_ge_two_cliques 2 (by decide)
  have hu := f_two_le_augmented 5
  norm_num at hl hu ⊢
  exact ⟨hl, hu⟩

end Erdos20RankTwoAll
