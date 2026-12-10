import Submission.Pentagon.Bridge

/-! # Nine general-position points contain a convex pentagon

This is the finite case `n = 5` of the planar Erdős–Szekeres upper-bound problem.
The polygons are actual convex-hull-independent subsets of the real plane.
The proof combines the pointed-chart reduction with the eight-point contradiction
in `Submission.Pentagon.Bridge` and does not use or resolve the general conjecture.

The combinatorial input is Jineon Baek's four-cap-or-polygon theorem, copied from
LeanPool/ErdosTuzaValtr into the attributed `Submission/Pentagon/Baek*.lean` files.
No LeanPool binary, external certificate, or native decision procedure is needed.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace ErdosSzekeresPentagon

/-- Every finite general-position set of at least nine points in the real plane
contains five points which are the vertices of their convex hull. -/
theorem pentagon_upper_bound (P : Finset ℝ²) (hcard : 9 ≤ P.card)
    (hgp : NonTrilinear (P : Set ℝ²)) : HasConvexNGon 5 P := by
  classical
  by_contra hno
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Q, hQcard, hQgp, hQx, hQno, hQcups⟩ :=
    ErdosSzekeresPointed.pointed_reduction 5 (by omega) P hne hgp hno
  exact pointed_eight_contradiction Q (by omega) hQgp hQx hQno hQcups

end ErdosSzekeresPentagon
