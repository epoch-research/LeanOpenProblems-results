import Submission.LowerBlocks

/-!
# Sharp lower obstruction for Erdős problem 107

The witness for `n` is `Lower.row (n - 2) (n - 2)`. Its coordinates are
given by the finite sums and translations in `LowerPlacement`.
-/

open EuclideanGeometry

namespace Erdos107

lemma Lower.Bounds.not_hasConvexNGon {s : Finset ℝ²} {u d g n : ℕ} (h : Lower.Bounds s u d g)
    (hn : g < n) : ¬ HasConvexNGon n (s : Set ℝ²) := by
  rintro ⟨t, ht, hsub, hc⟩
  have hle := (h.sizes t (Finset.coe_subset.mp hsub)).2.2 (Lower.triangleFree_of_convexIndep hc)
  omega

/-- For every `n ≥ 3`, there are `2^(n-2)` planar points in general position
with no `n`-element subset in convex position. -/
theorem lower_obstruction (n : ℕ) (hn : 3 ≤ n) :
    ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧ NonTrilinear (pts : Set ℝ²) ∧
      ¬ HasConvexNGon n pts := by
  obtain ⟨hcard, hb⟩ := Lower.full_row (n - 2)
  exact ⟨Lower.row (n - 2) (n - 2), hcard, hb.regular.nonTrilinear, hb.not_hasConvexNGon (by omega)⟩

end Erdos107

#print axioms Erdos107.lower_obstruction
