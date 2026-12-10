import Submission.Pointed.Chart

/-! # A chart cup together with the root is convex independent

Every vertex has a supporting edge: consecutive angular vertices for the cup
chain, and the root edges at the two ends.  This includes the empty, singleton,
and two-point cup cases.
-/
open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower ErdosSzekeresExistence

namespace ErdosSzekeresPointed
noncomputable section

/-- A cup in the pointed chart lifts to a convex independent set after adjoining zero. -/
theorem cup_insert_root_convex {S : Finset ℝ²} (hS : ∀ p ∈ S, 0 < p 0)
    (hx : DistinctX (S.image chart)) (hc : Cup (S.image chart)) :
    ConvexIndep (↑(insert (0 : ℝ²) S) : Set ℝ²) := by
  classical
  have hkey : ∀ a ∈ S, ∀ b ∈ S, chart a 0 = chart b 0 → a = b := by
    intro a ha b hb hab
    exact chart_injOn (hS a ha) (hS b hb)
      (hx _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb) hab)
  have htrip : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      chart a 0 < chart b 0 → chart b 0 < chart c 0 → 0 < turn a b c := by
    intro a ha b hb c hc' hab hbc
    exact (turn_chart_pos_iff (hS a ha) (hS b hb) (hS c hc')).mp
      (hc _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
        _ (Finset.mem_image_of_mem _ hc') hab hbc)
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · by_cases hne : S.Nonempty
    · obtain ⟨b, hb, hmin⟩ := S.exists_min_image (fun p => chart p 0) hne
      apply notMem_convexHull_of_supporting_edge (S := insert 0 S)
        (ne_zero_of_x_pos (hS b hb)).symm
      intro c hc' hc0 hcb
      have hcS : c ∈ S := (Finset.mem_insert.mp hc').resolve_left hc0
      apply turn_root_pos (hS b hb) (hS c hcS)
      apply lt_of_le_of_ne (hmin c hcS)
      intro heq
      exact hcb (hkey c hcS b hb heq.symm)
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [he]
  · by_cases hright : (S.filter (fun b => chart a 0 < chart b 0)).Nonempty
    · obtain ⟨b, hb, hmin⟩ :=
        (S.filter (fun b => chart a 0 < chart b 0)).exists_min_image (fun p => chart p 0) hright
      obtain ⟨hbS, hab⟩ := Finset.mem_filter.mp hb
      have hab' : a ≠ b := fun h => hab.ne (congrArg (fun p => chart p 0) h)
      apply notMem_convexHull_of_supporting_edge (S := insert 0 S) hab'
      intro c hc' hca hcb
      by_cases hc0 : c = 0
      · subst c
        rw [turn_cycle 0 a b]
        exact turn_root_pos (hS a ha) (hS b hbS) hab
      · have hcS : c ∈ S := (Finset.mem_insert.mp hc').resolve_left hc0
        have hne : chart c 0 ≠ chart a 0 := fun h => hca (hkey c hcS a ha h)
        rcases lt_or_gt_of_ne hne with hca' | hac
        · rw [turn_cycle c a b]
          exact htrip c hcS a ha b hbS hca' hab
        · have hbc : chart b 0 < chart c 0 := by
            apply lt_of_le_of_ne (hmin c (Finset.mem_filter.mpr ⟨hcS, hac⟩))
            intro heq
            exact hcb (hkey c hcS b hbS heq.symm)
          exact htrip a ha b hbS c hcS hab hbc
    · apply notMem_convexHull_of_supporting_edge (S := insert 0 S)
        (ne_zero_of_x_pos (hS a ha))
      intro c hc' hca hc0
      have hcS : c ∈ S := (Finset.mem_insert.mp hc').resolve_left hc0
      have hle : chart c 0 ≤ chart a 0 := by
        by_contra! hac
        exact hright ⟨c, Finset.mem_filter.mpr ⟨hcS, hac⟩⟩
      have hlt : chart c 0 < chart a 0 :=
        lt_of_le_of_ne hle (fun h => hca (hkey c hcS a ha h))
      rw [← turn_cycle a 0 c]
      exact turn_root_pos (hS c hcS) (hS a ha) hlt

end
end ErdosSzekeresPointed
