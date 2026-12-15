import Submission.Erdos213Lacunary

/-!
# A two-circle cover for common lacunary neighbours

This purely metric/counting theorem isolates the exact geometric input: at
most `C` points of the configuration lie on a circle with a chosen center,
and at most `E` points lie on the perpendicular bisector of two distinct
centers.  For general-position planar sets `C = 3`, `E = 2`; if there is no
integral kite and no three equal radii, `C = 2`, `E = 1`.
-/
namespace Erdos213LacunaryCover
open Erdos213Lacunary

/-- All unequal-leg common neighbours lie on two circles of one common
radius. -/
theorem finite_unequal_two_circle_cover {V : Type*} [DecidableEq V]
    (N : Finset V) (r s : V → ℝ) (delta : ℝ) (L : Set ℝ)
    (hpos : ∀ x ∈ N, 0 < r x ∧ 0 < s x)
    (hmem : ∀ x ∈ N, r x ∈ L ∧ s x ∈ L)
    (hsep : ∀ x ∈ L, ∀ y ∈ L, Separated x y)
    (htri : ∀ x ∈ N, delta < r x+s x ∧
      r x < s x+delta ∧ s x < r x+delta) :
    ∃ w : ℝ, ∀ x ∈ N, r x ≠ s x → r x = w ∨ s x = w := by
  classical
  let U := N.filter (fun x => r x ≠ s x)
  by_cases hU : U.Nonempty
  · obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image U (fun x => max (r x) (s x)) hU
    have hvN : v ∈ N := (Finset.mem_filter.mp hv).1
    have hvne : r v ≠ s v := (Finset.mem_filter.mp hv).2
    let w := max (r v) (s v)
    have hwL : w ∈ L := by
      rcases le_total (r v) (s v) with hh | hh
      · dsimp [w]; rw [max_eq_right hh]; exact (hmem v hvN).2
      · dsimp [w]; rw [max_eq_left hh]; exact (hmem v hvN).1
    have hwlarge : 2*delta < 3*w :=
      large_max_of_unequal (hpos v hvN).1 (hpos v hvN).2 hvne
        (hsep _ (hmem v hvN).1 _ (hmem v hvN).2) (htri v hvN).1
    refine ⟨w, ?_⟩
    intro x hx hn
    have hxmin : w ≤ max (r x) (s x) := hmin x (Finset.mem_filter.mpr ⟨hx,hn⟩)
    exact smallest_max_covers hwlarge (hpos x hx).1 (hpos x hx).2 hn
      (hsep _ (hmem x hx).1 _ (hmem x hx).2)
      (hsep _ hwL _ (hmem x hx).1) (hsep _ hwL _ (hmem x hx).2)
      hxmin (htri x hx).2.1 (htri x hx).2.2
  · refine ⟨0, ?_⟩
    intro x hx hn
    exact False.elim (hU ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩⟩)

/-- The common-neighbour bound from a two-circle cover and a bisector bound. -/
theorem common_neighbors_card_le {V : Type*} [DecidableEq V]
    (N : Finset V) (r s : V → ℝ) (delta : ℝ) (L : Set ℝ)
    (hpos : ∀ x ∈ N, 0 < r x ∧ 0 < s x)
    (hmem : ∀ x ∈ N, r x ∈ L ∧ s x ∈ L)
    (hsep : ∀ x ∈ L, ∀ y ∈ L, Separated x y)
    (htri : ∀ x ∈ N, delta < r x+s x ∧
      r x < s x+delta ∧ s x < r x+delta)
    (C E : ℕ)
    (hcircleR : ∀ w, (N.filter (fun x => r x = w)).card ≤ C)
    (hcircleS : ∀ w, (N.filter (fun x => s x = w)).card ≤ C)
    (hequal : (N.filter (fun x => r x = s x)).card ≤ E) :
    N.card ≤ 2*C+E := by
  classical
  obtain ⟨w,hw⟩ := finite_unequal_two_circle_cover N r s delta L hpos hmem hsep htri
  let A := N.filter (fun x => r x = w)
  let B := N.filter (fun x => s x = w)
  let D := N.filter (fun x => r x = s x)
  have hsub : N ⊆ (A ∪ B) ∪ D := by
    intro x hx
    by_cases he : r x = s x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,he⟩)
    · rcases hw x hx he with hr | hs
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hr⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hs⟩))
  have hb : N.card ≤ A.card+B.card+D.card := by
    calc
      _ ≤ ((A ∪ B) ∪ D).card := Finset.card_le_card hsub
      _ ≤ (A ∪ B).card+D.card := Finset.card_union_le _ _
      _ ≤ A.card+B.card+D.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hA : A.card ≤ C := hcircleR w
  have hB : B.card ≤ C := hcircleS w
  have hD : D.card ≤ E := hequal
  omega

#print axioms finite_unequal_two_circle_cover
#print axioms common_neighbors_card_le
end Erdos213LacunaryCover
