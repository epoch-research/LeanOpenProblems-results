import Submission.ESSmallReduction
import Submission.ESSmallFive
import Submission.ESUpper

/-! # Nine planar points in general position contain a convex pentagon

`geometric_upper` takes a purely finite `ForcesPolygon` proof to the exact
geometric predicate. `forces_five_nine` discharges that premise here. For
seventeen points the corresponding remaining finite goal is `ForcesPolygon 6 17`.
-/

open EuclideanGeometry

namespace ES107Small

/-- The exact-cardinality geometric upper bound on the pentagon threshold. -/
theorem hasConvexNGon_five_of_card_nine (P : Finset ℝ²) (hc : P.card = 9)
    (hp : NonTrilinear (P : Set ℝ²)) : HasConvexNGon 5 (P : Set ℝ²) :=
  geometric_upper (by decide) forces_five_nine P hc hp

theorem nine_mem_cardSet_five : 9 ∈ ES107Upper.cardSet 5 :=
  hasConvexNGon_five_of_card_nine

/-- `f(5) ≤ 9`, with the defining set for the infimum supplied by `ESUpper`. -/
theorem sInf_cardSet_five_le : sInf (ES107Upper.cardSet 5) ≤ 9 :=
  Nat.sInf_le nine_mem_cardSet_five

end ES107Small

#print axioms ES107Small.forces_five_nine
#print axioms ES107Small.geometric_upper
#print axioms ES107Small.hasConvexNGon_five_of_card_nine
#print axioms ES107Small.sInf_cardSet_five_le
