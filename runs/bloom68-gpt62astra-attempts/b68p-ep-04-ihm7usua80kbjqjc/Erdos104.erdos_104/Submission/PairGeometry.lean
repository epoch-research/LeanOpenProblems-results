import FormalConjecturesUtil

/-! # Unit spheres through two points in the Euclidean plane -/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos104

/-- Two distinct circles in the plane have at most two common points. -/
theorem sphere_inter_encard_le_two {s t : Sphere ℝ²} (hst : s ≠ t) :
    ((s : Set ℝ²) ∩ (t : Set ℝ²)).encard ≤ 2 := by
  rcases le_or_gt ((s : Set ℝ²) ∩ (t : Set ℝ²)).encard 1 with h | h
  · exact h.trans (by decide)
  obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp h
  have hsub : (s : Set ℝ²) ∩ (t : Set ℝ²) ⊆ {a, b} := by
    intro x hx
    exact eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (V := ℝ²) finrank_euclideanSpace_fin
      hst hab ha.1 hb.1 hx.1 ha.2 hb.2 hx.2
  exact (Set.encard_mono hsub).trans_eq (Set.encard_pair hab)

/-- The bundled unit spheres containing both `p` and `q`. -/
abbrev unitSpheresThroughPair (p q : ℝ²) : Set (Sphere ℝ²) :=
  {s | s.radius = 1 ∧ p ∈ s ∧ q ∈ s}

/-- Sending a unit sphere to its center embeds the candidates into the intersection of
    the unit circles centered at `p` and `q`. -/
theorem unitSpheresThroughPair_encard_le_two {p q : ℝ²} (hpq : p ≠ q) :
    (unitSpheresThroughPair p q).encard ≤ 2 := by
  let sp : Sphere ℝ² := ⟨p, 1⟩
  let sq : Sphere ℝ² := ⟨q, 1⟩
  have hne : sp ≠ sq := fun h ↦ hpq (congrArg Sphere.center h)
  refine (Set.encard_le_encard_of_injOn (f := Sphere.center) ?_ ?_).trans
    (sphere_inter_encard_le_two hne)
  · intro s hs
    exact ⟨(mem_sphere'.mp hs.2.1).trans hs.1, (mem_sphere'.mp hs.2.2).trans hs.1⟩
  · intro s hs t ht h
    exact Sphere.ext h (hs.1.trans ht.1.symm)

/-- Only finitely many unit spheres contain two prescribed distinct points. -/
theorem unitSpheresThroughPair_finite {p q : ℝ²} (hpq : p ≠ q) :
    (unitSpheresThroughPair p q).Finite :=
  ((Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp (unitSpheresThroughPair_encard_le_two hpq)).1

/-- At most two unit spheres contain two prescribed distinct points. -/
theorem unitSpheresThroughPair_ncard_le_two {p q : ℝ²} (hpq : p ≠ q) :
    (unitSpheresThroughPair p q).ncard ≤ 2 :=
  ((Set.encard_le_coe_iff_finite_ncard_le (k := 2)).mp (unitSpheresThroughPair_encard_le_two hpq)).2

end Erdos104
