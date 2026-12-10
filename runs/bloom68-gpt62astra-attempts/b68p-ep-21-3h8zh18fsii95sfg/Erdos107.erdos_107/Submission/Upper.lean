import Submission.UpperOrderType
import Submission.UpperProjection

/-!
# Classical cups–caps upper bound for Erdős problem 107

Above `choose (2*n - 4) (n - 2)`, every finite planar configuration with no
collinear triple contains `n` convex-independent points. No coordinate-order
hypothesis is made on the input. This is the binomial upper bound, not the
conjectured sharp bound.
-/

open EuclideanGeometry

namespace Erdos107

/-- Specialization of the asymmetric bound in an already regular chart. -/
theorem Upper.hasConvexNGon_of_regular (n : ℕ) (hn : 2 ≤ n) {pts : Finset ℝ²}
    (hr : Lower.Regular pts) (hcard : Nat.choose (2 * n - 4) (n - 2) < pts.card) :
    HasConvexNGon n pts := by
  have hk : n - 2 + 2 = n := by omega
  have hs : Nat.choose (n - 2 + (n - 2)) (n - 2) < pts.card := by
    rwa [show n - 2 + (n - 2) = 2 * n - 4 by omega]
  rcases Upper.cups_caps (n - 2) (n - 2) hr hs with ⟨t, ht, hc, h⟩ | ⟨t, ht, hc, h⟩
  · exact ⟨t, hc.trans hk, Finset.coe_subset.mpr ht, Upper.convexIndep_of_cap (hr.mono ht).xInj h⟩
  · exact ⟨t, hc.trans hk, Finset.coe_subset.mpr ht, Upper.convexIndep_of_cup (hr.mono ht).xInj h⟩

/-- The Erdős–Szekeres cups–caps upper bound, in the original (unsheared) plane. -/
theorem cups_caps_upper (n : ℕ) (hn : 3 ≤ n) (pts : Finset ℝ²) (h : NonTrilinear (pts : Set ℝ²))
    (hcard : Nat.choose (2 * n - 4) (n - 2) < pts.card) : HasConvexNGon n pts := by
  obtain ⟨t, hr⟩ := Upper.exists_regular_shear h
  have hg := Upper.hasConvexNGon_of_regular n (by omega) hr (by simpa using hcard)
  rw [Finset.coe_map] at hg
  exact (Upper.hasConvexNGon_affine_image_iff (Upper.shear t).toAffineEquiv).mp hg

end Erdos107

#print axioms Erdos107.Upper.cups_caps
#print axioms Erdos107.Upper.hasConvexNGon_of_ordered_turns
#print axioms Erdos107.Upper.hasConvexNGon_of_cup_cap
#print axioms Erdos107.Upper.exists_regular_shear
#print axioms Erdos107.Upper.hasConvexNGon_affine_image_iff
#print axioms Erdos107.cups_caps_upper
