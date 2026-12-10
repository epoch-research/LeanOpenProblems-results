import FormalConjecturesUtil
import Submission.LowerBound.Construction

/-!
# Classical sharp Erdős–Szekeres lower bound

`ErdosSzekeresLower.sharp_lower_bound` proves that, for every `n ≥ 3`,
there are exactly `2^(n-2)` points in the Euclidean plane, with no three
collinear, containing no convex `n`-gon in the sense of
`EuclideanGeometry.HasConvexNGon`.

The construction uses binomial cups-and-caps blocks and high-separated joins.
The geometric bridge is proved directly with barycentric coordinates and the
actual convex hull definition. All joins are realized by translations of
finite point sets; the argument is uniform in `n`.

This is only the classical lower bound. Neither the exact Erdős–Szekeres
conjecture nor its negation is imported or used.
-/
