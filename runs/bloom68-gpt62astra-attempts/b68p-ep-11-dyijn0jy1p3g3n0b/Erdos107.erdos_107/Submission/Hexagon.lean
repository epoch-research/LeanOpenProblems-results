import Submission.Hexagon.HX040

/-!
# The 17-point convex hexagon theorem

Order the points by a walk along successive supporting edges. At each pivot
the rays to later points are angularly ordered. A chain of five such points
with successive left turns gives a convex hexagon with the pivot. A bad set
would therefore give a Boolean model of the sign and chain constraints in
`Hexagon.Clauses` (see `good17_of_refute`). The imported batches refute that
model by unit propagation. `c101636` is the empty clause of that refutation.
The batches contain the proof data as string literals; checking does not
require an external solver, proof file, or native decision axiom.
-/

open EuclideanGeometry

namespace Erdos107

/-- Any 17 points in planar general position contain a convex hexagon. -/
theorem hexagon_of_card_seventeen (P : Finset ℝ²) (hc : P.card = 17)
    (hg : NonTrilinear (P : Set ℝ²)) : HasConvexNGon 6 (P : Set ℝ²) :=
  Hexshort.Kernel.good17_of_refute Hexshort.Kernel.c101636 P hc hg

end Erdos107
