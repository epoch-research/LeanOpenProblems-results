import FormalConjecturesUtil

/-!
# Unit circles through two points

Their centers lie in the intersection of the unit circles centered at the two given points.
-/

open scoped EuclideanGeometry

namespace Erdos104

open EuclideanGeometry

/-- At most two unit circles in the plane contain both of two distinct points. -/
theorem unitCirclesThroughPair_finite_ncard_le_two {p q : ℝ²} (hpq : p ≠ q) :
    {s : Sphere ℝ² | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.Finite ∧
      {s : Sphere ℝ² | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}.ncard ≤ 2 := by
  apply (Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp
  -- A unit circle is determined by its center, which must lie in this intersection.
  let C := Metric.sphere p 1 ∩ Metric.sphere q 1
  refine (Set.encard_le_encard_of_injOn (t := C) (f := Sphere.center) ?_ ?_).trans ?_
  · rintro s ⟨hr, hp, hq⟩
    exact ⟨(mem_sphere'.mp hp).trans hr, (mem_sphere'.mp hq).trans hr⟩
  · rintro a ⟨ha, _, _⟩ b ⟨hb, _, _⟩ h
    exact Sphere.ext h (ha.trans hb.symm)
  · rcases C.subsingleton_or_nontrivial with hC | ⟨a, ha, b, hb, hab⟩
    · exact (Set.encard_le_one_iff_subsingleton.mpr hC).trans (by norm_num)
    · -- Once there are two distinct centers, the two distances rule out any third.
      have hsub : C ⊆ {a, b} := Set.subset_pair_iff.mpr fun c hc =>
        eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hpq hab
          ha.1 hb.1 hc.1 ha.2 hb.2 hc.2
      exact (Set.encard_le_encard hsub).trans (Set.encard_pair hab).le

end Erdos104
