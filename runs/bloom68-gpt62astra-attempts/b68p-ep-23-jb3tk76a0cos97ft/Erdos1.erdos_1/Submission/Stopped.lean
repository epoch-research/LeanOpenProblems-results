import Submission.Framework

namespace HeightConstruction

/-- The walk stops successfully on the boundary, and unsuccessfully if its
step budget runs out in the interior. -/
private def walk (d : ℕ) : ℕ → ℤ → HTree
  | 0, h => .leaf (decide (|h| = (d : ℤ)))
  | n + 1, h => if |h| = (d : ℤ) then .leaf true else
      .node (walk d n (h + 1)) (walk d n (h - 1))

private theorem potential_nonneg {d : ℕ} {h : ℤ} (hh : |h| ≤ (d : ℤ)) :
    0 ≤ (d : ℝ) ^ 2 - (h : ℝ) ^ 2 := by
  rw [sub_nonneg, ← sq_abs (h : ℝ)]
  exact pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast hh) 2

/-- At an interior node, the average of the two child potentials is exactly
one less than the parent potential. Since bad mass is at most one, this
pays for increasing its coefficient from `n` to `n + 1`. -/
private theorem walk_spec (d n : ℕ) (h : ℤ) (hh : |h| ≤ (d : ℤ)) :
    (walk d n h).Safe d h ∧ (walk d n h).bad ≤ 1 ∧
      (n : ℝ) * (walk d n h).bad ≤ (d : ℝ) ^ 2 - (h : ℝ) ^ 2 := by
  induction n generalizing h with
  | zero =>
    by_cases hit : |h| = (d : ℤ) <;>
      simp [walk, hit, HTree.Safe, HTree.bad, potential_nonneg hh]
  | succ n ih =>
    by_cases hit : |h| = (d : ℤ)
    · simp [walk, hit, HTree.Safe, HTree.bad, potential_nonneg hh]
    · have hi := abs_lt.mp (lt_of_le_of_ne hh hit)
      obtain ⟨sp, bp, ep⟩ := ih (h + 1) (abs_le.mpr ⟨by omega, by omega⟩)
      obtain ⟨sm, bm, em⟩ := ih (h - 1) (abs_le.mpr ⟨by omega, by omega⟩)
      simp only [walk, if_neg hit, HTree.Safe, HTree.bad]
      refine ⟨⟨sp, sm⟩, by linarith only [bp, bm], ?_⟩
      push_cast at ep em ⊢
      linarith only [ep, em, bp, bm]

theorem stopped (d : ℕ) (hd : 2 ≤ d) :
    ∃ t : HTree, t.Safe d 1 ∧ t.bad ≤ 1/2 := by
  have hh : |(1 : ℤ)| ≤ (d : ℤ) := by simpa using (show (1 : ℤ) ≤ d by omega)
  obtain ⟨hs, _, hb⟩ := walk_spec d (2 * d ^ 2) 1 hh
  refine ⟨_, hs, ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpos : 0 < 2 * (d : ℝ) ^ 2 := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  push_cast at hb
  linarith only [hb]

end HeightConstruction
