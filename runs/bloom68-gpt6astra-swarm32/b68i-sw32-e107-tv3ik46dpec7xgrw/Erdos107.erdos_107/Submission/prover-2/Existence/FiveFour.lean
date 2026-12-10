import Submission.Existence.HappyEnding

/-!
# Five points contain a convex quadrilateral

The ten triple orientations of five points have a four-point subset with an even
number of positive signs: each triple belongs to two of the five four-point
subsets. For four points in general position, this parity condition certifies
convex independence. The determinant identity excludes the two alternating
patterns, and the remaining six patterns give a cyclic ordering of the vertices.

This is a small universal upper bound, independent of the open general exact
Erdős–Szekeres conjecture.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.Existence

/-- The signed areas of the four triples satisfy an affine dependence. -/
private theorem orient_four_identity (a b c d : ℝ²) :
    orient a b c - orient a b d + orient a c d - orient b c d = 0 := by
  dsimp [orient]
  ring

private theorem orient_swap_last (a b c : ℝ²) :
    orient a c b = -orient a b c := by
  dsimp [orient]
  ring

/-- Of the eight even sign patterns, the area identity rules out the two
alternating ones. -/
private theorem four_sign_patterns (a b c d : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hid : a - b + c - d = 0)
    (heven : ((0 < a) ↔ (0 < b)) ↔ ((0 < c) ↔ (0 < d))) :
    (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d) ∨
    (a < 0 ∧ b < 0 ∧ c < 0 ∧ d < 0) ∨
    (0 < a ∧ 0 < b ∧ c < 0 ∧ d < 0) ∨
    (a < 0 ∧ b < 0 ∧ 0 < c ∧ 0 < d) ∨
    (0 < a ∧ b < 0 ∧ c < 0 ∧ 0 < d) ∨
    (a < 0 ∧ 0 < b ∧ 0 < c ∧ d < 0) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;>
    rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc <;>
    rcases lt_or_gt_of_ne hd with hd | hd <;>
    simp_all [not_lt_of_gt ha, not_lt_of_gt hb, not_lt_of_gt hc, not_lt_of_gt hd] <;>
    linarith

/-- The existing oriented-sequence certificate, specialized to four vertices. -/
private theorem convexIndep_four_of_signs (p : Fin 4 → ℝ²)
    (hp : Function.Injective p)
    (h : (0 < orient (p 0) (p 1) (p 2) ∧
          0 < orient (p 0) (p 1) (p 3) ∧
          0 < orient (p 0) (p 2) (p 3) ∧
          0 < orient (p 1) (p 2) (p 3)) ∨
         (orient (p 0) (p 1) (p 2) < 0 ∧
          orient (p 0) (p 1) (p 3) < 0 ∧
          orient (p 0) (p 2) (p 3) < 0 ∧
          orient (p 1) (p 2) (p 3) < 0)) :
    ConvexIndep (Set.range p) := by
  rcases h with h | h
  · apply convexIndep_range_of_orient_pos (by decide) p hp
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  · apply convexIndep_range_of_orient_neg (by decide) p hp
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

/-- A noncollinear four-point family with even orientation-sign parity is
convex independent. The order of the four labels need not be geometric. -/
theorem convexIndep_four_of_even_orientations (p : Fin 4 → ℝ²)
    (hp : Function.Injective p)
    (hn : ∀ i j k : Fin 4, i < j → j < k → orient (p i) (p j) (p k) ≠ 0)
    (heven : ((0 < orient (p 0) (p 1) (p 2)) ↔
              (0 < orient (p 0) (p 1) (p 3))) ↔
             ((0 < orient (p 0) (p 2) (p 3)) ↔
              (0 < orient (p 1) (p 2) (p 3)))) :
    ConvexIndep (Set.range p) := by
  have h := four_sign_patterns
    (orient (p 0) (p 1) (p 2)) (orient (p 0) (p 1) (p 3))
    (orient (p 0) (p 2) (p 3)) (orient (p 1) (p 2) (p 3))
    (hn 0 1 2 (by decide) (by decide)) (hn 0 1 3 (by decide) (by decide))
    (hn 0 2 3 (by decide) (by decide)) (hn 1 2 3 (by decide) (by decide))
    (orient_four_identity (p 0) (p 1) (p 2) (p 3)) heven
  rcases h with h | h | h | h | h | h
  · exact convexIndep_four_of_signs p hp (Or.inl h)
  · exact convexIndep_four_of_signs p hp (Or.inr h)
  · let e : Fin 4 → Fin 4 := ![0, 1, 3, 2]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_four_of_signs (p ∘ e) (hp.comp (by decide))
    left
    change 0 < orient (p 0) (p 1) (p 3) ∧
      0 < orient (p 0) (p 1) (p 2) ∧
      0 < orient (p 0) (p 3) (p 2) ∧ 0 < orient (p 1) (p 3) (p 2)
    rw [orient_swap_last (p 0) (p 2) (p 3), orient_swap_last (p 1) (p 2) (p 3)]
    exact ⟨h.2.1, h.1, neg_pos.mpr h.2.2.1, neg_pos.mpr h.2.2.2⟩
  · let e : Fin 4 → Fin 4 := ![0, 1, 3, 2]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_four_of_signs (p ∘ e) (hp.comp (by decide))
    right
    change orient (p 0) (p 1) (p 3) < 0 ∧
      orient (p 0) (p 1) (p 2) < 0 ∧
      orient (p 0) (p 3) (p 2) < 0 ∧ orient (p 1) (p 3) (p 2) < 0
    rw [orient_swap_last (p 0) (p 2) (p 3), orient_swap_last (p 1) (p 2) (p 3)]
    exact ⟨h.2.1, h.1, neg_neg_of_pos h.2.2.1, neg_neg_of_pos h.2.2.2⟩
  · let e : Fin 4 → Fin 4 := ![0, 2, 1, 3]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_four_of_signs (p ∘ e) (hp.comp (by decide))
    right
    change orient (p 0) (p 2) (p 1) < 0 ∧
      orient (p 0) (p 2) (p 3) < 0 ∧
      orient (p 0) (p 1) (p 3) < 0 ∧ orient (p 2) (p 1) (p 3) < 0
    rw [orient_swap_last (p 0) (p 1) (p 2),
      orient_rotate (p 2) (p 1) (p 3), orient_swap_last (p 1) (p 2) (p 3)]
    exact ⟨neg_neg_of_pos h.1, h.2.2.1, h.2.1, neg_neg_of_pos h.2.2.2⟩
  · let e : Fin 4 → Fin 4 := ![0, 2, 1, 3]
    rw [← (show Function.Surjective e from by decide).range_comp p]
    apply convexIndep_four_of_signs (p ∘ e) (hp.comp (by decide))
    left
    change 0 < orient (p 0) (p 2) (p 1) ∧
      0 < orient (p 0) (p 2) (p 3) ∧
      0 < orient (p 0) (p 1) (p 3) ∧ 0 < orient (p 2) (p 1) (p 3)
    rw [orient_swap_last (p 0) (p 1) (p 2),
      orient_rotate (p 2) (p 1) (p 3), orient_swap_last (p 1) (p 2) (p 3)]
    exact ⟨neg_pos.mpr h.1, h.2.2.1, h.2.1, neg_pos.mpr h.2.2.2⟩

/-- Every assignment of signs to the ten triples of five labels has an even
four-point packet. This finite reflection is checked by the Lean kernel. -/
private theorem five_even_packet :
    ∀ a b c d e f g h i j : Bool,
      ((a = b) ↔ (d = g)) ∨ ((a = c) ↔ (e = h)) ∨
      ((b = c) ↔ (f = i)) ∨ ((d = e) ↔ (f = j)) ∨ ((g = h) ↔ (i = j)) := by
  decide

/-- Any five distinct points in a nontrilinear set contain a convex quadrilateral. -/
theorem hasConvexNGon_four_of_five_points {S : Set ℝ²}
    (p : Fin 5 → ℝ²) (hp : Function.Injective p) (hS : Set.range p ⊆ S)
    (hnt : NonTrilinear S) : HasConvexNGon 4 S := by
  classical
  have finish (e : Fin 4 → Fin 5) (he : Function.Injective e)
      (h : ((0 < orient (p (e 0)) (p (e 1)) (p (e 2))) ↔
            (0 < orient (p (e 0)) (p (e 1)) (p (e 3)))) ↔
           ((0 < orient (p (e 0)) (p (e 2)) (p (e 3))) ↔
            (0 < orient (p (e 1)) (p (e 2)) (p (e 3))))) :
      HasConvexNGon 4 S := by
    apply hasConvexNGon_of_sequence (p ∘ e) (hp.comp he)
    · rintro x ⟨i, rfl⟩
      exact hS ⟨e i, rfl⟩
    · apply convexIndep_four_of_even_orientations (p ∘ e) (hp.comp he) ?_ h
      intro i j k hij hjk
      exact orient_ne_zero_of_not_collinear
        (hnt (hS ⟨e i, rfl⟩) (hS ⟨e j, rfl⟩) (hS ⟨e k, rfl⟩)
          ((hp.comp he).ne (ne_of_lt hij)) ((hp.comp he).ne (ne_of_lt hjk))
          ((hp.comp he).ne (ne_of_lt (lt_trans hij hjk))))
  have h := five_even_packet
    (decide (0 < orient (p 0) (p 1) (p 2)))
    (decide (0 < orient (p 0) (p 1) (p 3)))
    (decide (0 < orient (p 0) (p 1) (p 4)))
    (decide (0 < orient (p 0) (p 2) (p 3)))
    (decide (0 < orient (p 0) (p 2) (p 4)))
    (decide (0 < orient (p 0) (p 3) (p 4)))
    (decide (0 < orient (p 1) (p 2) (p 3)))
    (decide (0 < orient (p 1) (p 2) (p 4)))
    (decide (0 < orient (p 1) (p 3) (p 4)))
    (decide (0 < orient (p 2) (p 3) (p 4)))
  simp only [decide_eq_decide] at h
  rcases h with h | h | h | h | h
  · exact finish ![0, 1, 2, 3] (by decide) h
  · exact finish ![0, 1, 2, 4] (by decide) h
  · exact finish ![0, 1, 3, 4] (by decide) h
  · exact finish ![0, 2, 3, 4] (by decide) h
  · exact finish ![1, 2, 3, 4] (by decide) h

/-- The universal five-point upper bound: five planar points with no three
collinear contain four vertices of a convex quadrilateral. -/
theorem hasConvexNGon_four_of_card_eq_five (pts : Finset ℝ²)
    (hcard : pts.card = 5) (hnt : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon 4 (pts : Set ℝ²) := by
  classical
  let e : Fin 5 ≃ pts := (Finset.equivFinOfCardEq hcard).symm
  apply hasConvexNGon_four_of_five_points (fun i => (e i : ℝ²))
    (Subtype.val_injective.comp e.injective) ?_ hnt
  rintro x ⟨i, rfl⟩
  exact (e i).property

/-- The same upper bound for every finite set of at least five points, by
restricting to a five-element subset. -/
theorem hasConvexNGon_four_of_card_ge_five (pts : Finset ℝ²)
    (hcard : 5 ≤ pts.card) (hnt : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon 4 (pts : Set ℝ²) := by
  obtain ⟨q, hq, hcardq⟩ := Finset.exists_subset_card_eq hcard
  have hsub : (q : Set ℝ²) ⊆ (pts : Set ℝ²) := hq
  obtain ⟨r, hcardr, hr, hc⟩ := hasConvexNGon_four_of_card_eq_five q hcardq
    (Set.Triplewise.mono hsub hnt)
  exact ⟨r, hcardr, hr.trans hsub, hc⟩

end Erdos107.Existence
