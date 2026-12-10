import Submission.Existence.Geometry

/-! # Transport of finite convex configurations

These helpers use actual convex-hull independence, not an abstract orientation surrogate.
-/
open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower ErdosSzekeresExistence

namespace ErdosSzekeresPointed
noncomputable section

/-- An injective map which carries hull containment forward reflects convex independence. -/
lemma convexIndep_pullback {f : ℝ² → ℝ²} {S : Set ℝ²}
    (hi : Set.InjOn f S)
    (hh : ∀ C ⊆ S, f '' convexHull ℝ C ⊆ convexHull ℝ (f '' C))
    (hc : ConvexIndep (f '' S)) : ConvexIndep S := by
  intro p hp hmem
  apply hc (f p) ⟨p, hp, rfl⟩
  apply convexHull_mono (s := f '' (S \ {p})) _
    (hh (S \ {p}) Set.sdiff_subset ⟨p, hmem, rfl⟩)
  rintro q ⟨r, hr, rfl⟩
  refine ⟨⟨r, hr.1, rfl⟩, ?_⟩
  intro heq
  exact hr.2 (hi hr.1 hp heq)

/-- The finite, cardinality-preserving version of `convexIndep_pullback`. -/
lemma noConvexNGon_image {f : ℝ² → ℝ²} {S : Finset ℝ²} {n : ℕ}
    (hi : Set.InjOn f (S : Set ℝ²))
    (hh : ∀ C ⊆ (S : Set ℝ²), f '' convexHull ℝ C ⊆ convexHull ℝ (f '' C))
    (hno : ¬ HasConvexNGon n S) : ¬ HasConvexNGon n (S.image f : Set ℝ²) := by
  classical
  rintro ⟨T, hTcard, hTS, hTconv⟩
  obtain ⟨U, hUS, hUT⟩ := Finset.subset_image_iff.mp (Finset.coe_subset.mp hTS)
  apply hno
  refine ⟨U, ?_, Finset.coe_subset.mpr hUS, ?_⟩
  · rw [← Finset.card_image_of_injOn (hi.mono (Finset.coe_subset.mpr hUS)), hUT]
    exact hTcard
  · apply convexIndep_pullback (hi.mono (Finset.coe_subset.mpr hUS))
      (fun C hC => hh C (hC.trans (Finset.coe_subset.mpr hUS)))
    simpa only [← Finset.coe_image, hUT] using hTconv

/-- Determinant-zero reflection suffices to transport general position. -/
lemma nonTrilinear_image {f : ℝ² → ℝ²} {S : Finset ℝ²}
    (ht : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      turn (f a) (f b) (f c) = 0 → turn a b c = 0)
    (hg : NonTrilinear (S : Set ℝ²)) : NonTrilinear (S.image f : Set ℝ²) := by
  intro a ha b hb c hc hab hbc hac hcol
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  have hpq : p ≠ q := fun h => hab (congrArg f h)
  have hqr : q ≠ r := fun h => hbc (congrArg f h)
  have hpr : p ≠ r := fun h => hac (congrArg f h)
  exact hg hp hq hr hpq hqr hpr
    (collinear_of_turn_eq_zero hpq (ht p hp q hq r hr (turn_eq_zero_of_collinear hcol)))

lemma convexIndep_subset {S T : Set ℝ²} (h : ConvexIndep T) (hST : S ⊆ T) :
    ConvexIndep S := by
  intro p hp hmem
  exact h p (hST hp) (convexHull_mono (Set.sdiff_subset_sdiff_left hST) hmem)

/-- A convex independent subset larger than the forbidden size is also forbidden. -/
lemma card_lt_of_noConvexNGon {n : ℕ} {P S : Finset ℝ²}
    (hno : ¬ HasConvexNGon n P) (hSP : S ⊆ P) (hc : ConvexIndep (S : Set ℝ²)) :
    S.card < n := by
  classical
  by_contra! hle
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hle
  exact hno ⟨T, hTcard, Finset.coe_subset.mpr (hTS.trans hSP),
    convexIndep_subset hc (Finset.coe_subset.mpr hTS)⟩

end
end ErdosSzekeresPointed
