import Submission.UpperBound
import Submission.Pointed

/-!
# The pointed binomial upper bound

The pointed projective reduction lowers the required cup size by one. Combining
it with the cups--caps theorem gives the classical upper bound
`choose (2*n-5) (n-2) + 2` for every `n ≥ 3`.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower

namespace ErdosSzekeresUpper

/-- The projective improvement of the diagonal binomial bound. -/
theorem pointed_upper_bound (n : ℕ) (hn : 3 ≤ n) (P : Finset ℝ²)
    (hcard : (2 * n - 5).choose (n - 2) + 2 ≤ P.card)
    (hgp : NonTrilinear (P : Set ℝ²)) : HasConvexNGon n P := by
  classical
  by_contra hno
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q, hQcard, hQgp, hQx, hQno, hQcup⟩ :=
    ErdosSzekeresPointed.pointed_reduction n hn P hne hgp hno
  have hsum : n + (n - 1) - 4 = 2 * n - 5 := by omega
  have hbound : (n + (n - 1) - 4).choose (n - 2) < Q.card := by
    rw [hsum]
    omega
  obtain ⟨T, hTQ, hTcard, hcap⟩ | ⟨T, hTQ, hTcard, hcup⟩ :=
    cups_caps_of_nonTrilinear n (n - 1) (by omega) (by omega) Q hQx hQgp hbound
  · exact hQno ⟨T, hTcard, Finset.coe_subset.mpr hTQ,
      convexIndep_of_cap (distinctX_mono hQx hTQ) hcap⟩
  · have := hQcup T hTQ hcup
    omega

end ErdosSzekeresUpper
