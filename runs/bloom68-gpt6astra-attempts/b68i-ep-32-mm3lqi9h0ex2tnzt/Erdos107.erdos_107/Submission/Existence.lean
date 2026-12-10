import Submission.FivePoints
import Submission.FiniteRamsey
/-!
# Existence of a finite convex-polygon threshold

Color four-point subsets by convex independence. Hypergraph Ramsey yields either
five points all of whose four-point subsets fail convex independence (excluded
by the five-point theorem), or a sufficiently large set all of whose four-point
subsets are convex independent. Planar Carathéodory handles the latter case.
-/
open EuclideanGeometry
namespace Erdos107

/-- The non-sharp finite existence theorem for convex polygons. -/
theorem exists_polygon_threshold (n : ℕ) :
    ∃ N : ℕ, ∀ s : Finset ℝ², N ≤ s.card → NonTrilinear (s : Set ℝ²) →
      HasConvexNGon n (s : Set ℝ²) := by
  classical
  obtain ⟨N, hN⟩ := FiniteRamsey.exists_two_color ℝ² 4 5 (max n 4)
  refine ⟨N, ?_⟩
  intro s hs hgen
  let c : Finset ℝ² → Bool := fun t ↦ decide (ConvexIndep (t : Set ℝ²))
  rcases hN s hs c with ⟨t, hts, htcard, ht⟩ | ⟨t, hts, htcard, ht⟩
  · have hgent : NonTrilinear (t : Set ℝ²) :=
      Set.Triplewise.mono (Finset.coe_subset.mpr hts) hgen
    obtain ⟨u, hucard, hut, hu⟩ :=
      Erdos107FivePoints.five_points_hasConvexNGon_four htcard hgent
    have hfalse := ht u (Finset.coe_subset.mp hut) hucard
    exact False.elim ((of_decide_eq_false hfalse) hu)
  · apply hasConvexNGon_le (Nat.le_max_left n 4)
    refine ⟨t, htcard, Finset.coe_subset.mpr hts, ?_⟩
    apply (convexIndep_iff_four_subsets t (by omega)).mpr
    intro u hut hucard
    exact of_decide_eq_true (ht u hut hucard)

end Erdos107
