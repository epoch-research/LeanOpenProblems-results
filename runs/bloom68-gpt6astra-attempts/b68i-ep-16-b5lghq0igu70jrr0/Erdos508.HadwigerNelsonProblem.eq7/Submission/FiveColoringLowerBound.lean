import Submission.LowerBound.PartsSpindle

/-!
# The known bounds for the plane unit-distance graph

The lower bound is transported from Egor Lyfar's Apache-2.0 formalization of
Jaan Parts' certificate, ported under `Submission.LowerBound`. The seven-color
upper bound is supplied by `Submission.SevenColoring`.

These results establish only `5 ≤ χ(ℝ²) ≤ 7`, not equality to seven or its
negation. This module neither imports nor changes `Submission.Spec`.
-/

namespace Erdos508

/-- The plane unit-distance graph requires at least five colors. -/
theorem plane_chromaticNumber_ge_five :
    (5 : ℕ∞) ≤ (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber := by
  apply le_trans HadwigerNelsonBounds.five_le_chromaticNumber
  apply SimpleGraph.chromaticNumber_mono_of_hom
  refine { toFun := fun p => ⟨p, Set.mem_univ p⟩, map_rel' := ?_ }
  intro p q hpq
  change dist p q = 1
  rcases (HadwigerNelsonBounds.unitDistanceGraph_adj p q).mp hpq with ⟨_, h | h⟩
  · exact h
  · simpa only [_root_.dist_comm] using h

/-- The established lower and upper bounds; this does not settle the exact value. -/
theorem plane_known_bounds :
    (5 : ℕ∞) ≤ (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ∧
      (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ (7 : ℕ∞) :=
  ⟨plane_chromaticNumber_ge_five, plane_chromaticNumber_le_seven⟩

/-- Only these three values remain possible; no particular value is asserted. -/
theorem plane_chromaticNumber_cases :
    (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 5 ∨
      (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 6 ∨
      (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = 7 := by
  have hl := plane_chromaticNumber_ge_five
  have hu := plane_chromaticNumber_le_seven
  generalize hχ : (SimpleGraph.UnitDistancePlaneGraph Set.univ).chromaticNumber = n at hl hu ⊢
  lift n to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top 7) hu
  norm_cast at hl hu ⊢
  omega

end Erdos508
