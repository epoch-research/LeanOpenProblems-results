import Submission.UpperGeometry
/-!
# The classical binomial Erdős--Szekeres upper bound

The cups--caps theorem gives the non-sharp bound
`choose (2*n-4) (n-2) + 1` for every `n ≥ 3`.
This does not assert the sharp exponential Erdős--Szekeres conjecture.
-/
open EuclideanGeometry
namespace Erdos107

/-- The subtraction-free classical binomial upper bound, including its small cases. -/
theorem classical_upper_add_two (k : ℕ) (s : Finset ℝ²)
    (hcard : (2 * k).choose k + 1 ≤ s.card)
    (hgen : NonTrilinear (s : Set ℝ²)) : HasConvexNGon (k + 2) (s : Set ℝ²) := by
  classical
  let p : s → ℝ² := fun a ↦ a.1
  have hp : Function.Injective p := Subtype.val_injective
  have hg : NonTrilinear (Set.range p) := by
    apply Set.Triplewise.mono (s := (s : Set ℝ²)) ?_ hgen
    rintro _ ⟨a, rfl⟩
    exact a.2
  obtain ⟨r, hr⟩ := Upper.exists_regular_shear hp hg
  have hbound : (k + k).choose k + 1 ≤ (Finset.univ : Finset s).card := by
    simpa only [Finset.card_univ, Fintype.card_coe, ← two_mul] using hcard
  have hcc := Upper.cups_caps k k hr Finset.univ hbound
  have hex : ∃ t : Finset s, t.card = k + 2 ∧
      ConvexIndep ((fun a ↦ Upper.shear r (p a)) '' (t : Set s)) := by
    rcases hcc with ⟨t, _, ht, hc⟩ | ⟨t, _, ht, hc⟩
    · exact ⟨t, ht, Upper.cup_convexIndep hr hc⟩
    · exact ⟨t, ht, Upper.cap_convexIndep hr hc⟩
  obtain ⟨t, ht, hi⟩ := hex
  refine ⟨t.image p, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hp, ht]
  · rintro _ hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.2
  · rw [Finset.coe_image]
    apply Upper.convexIndep_of_image (Upper.shear r).toAffineMap (Upper.shear_injective r)
    simpa only [Set.image_image, LinearMap.coe_toAffineMap, Function.comp_def] using hi

/-- Every sufficiently large general-position planar set contains a convex `n`-gon.
The displayed bound is the classical binomial upper bound, not the sharp conjectured one. -/
theorem classical_explicit_upper (n : ℕ) (hn : 3 ≤ n) (s : Finset ℝ²)
    (hcard : (2 * n - 4).choose (n - 2) + 1 ≤ s.card)
    (hgen : NonTrilinear (s : Set ℝ²)) : HasConvexNGon n (s : Set ℝ²) := by
  have he : n - 2 + 2 = n := by omega
  have he' : 2 * (n - 2) = 2 * n - 4 := by omega
  simpa only [he] using classical_upper_add_two (n - 2) s (by rwa [he']) hgen

end Erdos107
