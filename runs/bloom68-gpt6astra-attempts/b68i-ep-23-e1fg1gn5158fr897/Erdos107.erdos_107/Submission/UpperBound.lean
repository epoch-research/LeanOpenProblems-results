import Submission.UpperBound.CupsCaps
import Submission.UpperBound.Shear

/-! # An explicit classical Erdős--Szekeres upper bound

For every `n ≥ 3`, any `choose (2*n-4) (n-2) + 1` points in the real plane,
no three collinear, contain a convex `n`-gon in the actual convex-hull sense.
No coordinate distinctness assumption is made: a generic invertible shear
provides a distinct-x chart, and a linear-equivalence argument transports
the convex polygon back to the original configuration.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ErdosSzekeresUpper
noncomputable section

/-- More than the diagonal binomial bound forces a convex `n`-gon in every
finite, non-trilinear plane set, without a distinct-coordinate assumption. -/
theorem convex_ngon_of_card_gt (n : ℕ) (hn : 2 ≤ n) (S : Finset ℝ²)
    (hcard : (2 * n - 4).choose (n - 2) < S.card)
    (hg : NonTrilinear (S : Set ℝ²)) : HasConvexNGon n S := by
  obtain ⟨t, hx⟩ := exists_distinctX_shear S
  apply (hasConvexNGon_shear_iff t n S).mp
  exact convex_ngon_of_distinctX n hn (S.image (shear t)) hx
    (orderedGP_of_nonTrilinear (nonTrilinear_shear t hg)) (by simpa only [card_shear] using hcard)

/-- The classical explicit upper bound, for general-position points in the real plane. -/
theorem explicit_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    ∀ pts : Finset ℝ², pts.card = (2 * n - 4).choose (n - 2) + 1 →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts := by
  intro pts hcard hg
  apply convex_ngon_of_card_gt n (by omega) pts ?_ hg
  omega

/-- The bound is also valid when the input contains at least that many points. -/
theorem explicit_upper_bound_of_le (n : ℕ) (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hcard : (2 * n - 4).choose (n - 2) + 1 ≤ pts.card)
    (hg : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon n pts :=
  convex_ngon_of_card_gt n (by omega) pts (by omega) hg

end
end ErdosSzekeresUpper
