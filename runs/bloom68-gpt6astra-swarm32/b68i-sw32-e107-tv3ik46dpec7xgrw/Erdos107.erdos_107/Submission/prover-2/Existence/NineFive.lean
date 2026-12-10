import Submission.Existence.NineFiveFinite
import Submission.Existence.NineFiveGeometry

/-!
# Nine points contain a convex pentagon

The exact small upper bound: nine planar points with no three collinear
contain five convex-independent points. A generic horizontal shear orders the
points by first coordinate without changing orientations. The finite packet
lemma supplies one of eight explicitly certified cyclic orders.

This proves only the nine-to-five upper bound (and its monotone extension).
It does not assert the open general exact Erdős–Szekeres formula.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.Existence

/-- Nine points in nontrilinear position, ordered after an orientation-preserving
horizontal shear, contain a convex pentagon. -/
theorem hasConvexNGon_five_of_sorted_nine {S : Set ℝ²}
    (p : Fin 9 → ℝ²) (hp : Function.Injective p) (hS : Set.range p ⊆ S)
    (hnt : NonTrilinear S) (t : ℝ)
    (hx : StrictMono (fun i => shearX t (p i))) : HasConvexNGon 5 S := by
  have hm : ∀ i j k l : Fin 9, i < j → j < k → k < l →
      NineFive.packet (0 < orient (p i) (p j) (p k))
        (0 < orient (p i) (p j) (p l)) (0 < orient (p i) (p k) (p l))
        (0 < orient (p j) (p k) (p l)) := by
    intro i j k l hij hjk hkl
    simpa only [orient_shear] using NineFive.packet_of_increasing_x
      (shear t (p i)) (shear t (p j)) (shear t (p k)) (shear t (p l))
      (hx hij) (hx hjk) (hx hkl)
  obtain ⟨i, j, k, l, m, hij, hjk, hkl, hlm, hpat⟩ :=
    NineFive.nine_pattern (fun i j k => 0 < orient (p i) (p j) (p k)) hm
  let e : Fin 5 → Fin 9 := ![i, j, k, l, m]
  have he : StrictMono e := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro a
    fin_cases a
    · exact hij
    · exact hjk
    · exact hkl
    · exact hlm
  apply hasConvexNGon_of_sequence (p ∘ e) (hp.comp he.injective)
  · rintro x ⟨a, rfl⟩
    exact hS ⟨e a, rfl⟩
  · apply NineFive.convexIndep_of_fivePattern (p ∘ e) (hp.comp he.injective) ?_ hpat
    intro a b c hab hbc
    exact orient_ne_zero_of_not_collinear
      (hnt (hS ⟨e a, rfl⟩) (hS ⟨e b, rfl⟩) (hS ⟨e c, rfl⟩)
        ((hp.comp he.injective).ne (ne_of_lt hab))
        ((hp.comp he.injective).ne (ne_of_lt hbc))
        ((hp.comp he.injective).ne (ne_of_lt (lt_trans hab hbc))))

/-- Every nine planar points with no three collinear contain a convex pentagon. -/
theorem hasConvexNGon_five_of_card_eq_nine (pts : Finset ℝ²)
    (hcard : pts.card = 9) (hnt : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon 5 (pts : Set ℝ²) := by
  classical
  obtain ⟨t, ht⟩ := exists_shearX_injective pts
  let : LinearOrder pts := LinearOrder.lift' (fun p : pts => shearX t p) ht
  let e : Fin 9 ≃o pts := Fintype.orderIsoFinOfCardEq pts (by simpa using hcard)
  apply hasConvexNGon_five_of_sorted_nine (fun i => (e i : ℝ²))
    (Subtype.val_injective.comp e.injective) ?_ hnt t ?_
  · rintro x ⟨i, rfl⟩
    exact (e i).property
  · exact e.strictMono

/-- The nine-to-five upper bound for all larger finite point sets. -/
theorem hasConvexNGon_five_of_card_ge_nine (pts : Finset ℝ²)
    (hcard : 9 ≤ pts.card) (hnt : NonTrilinear (pts : Set ℝ²)) :
    HasConvexNGon 5 (pts : Set ℝ²) := by
  obtain ⟨q, hq, hcardq⟩ := Finset.exists_subset_card_eq hcard
  have hsub : (q : Set ℝ²) ⊆ (pts : Set ℝ²) := hq
  obtain ⟨r, hcardr, hr, hc⟩ := hasConvexNGon_five_of_card_eq_nine q hcardq
    (Set.Triplewise.mono hsub hnt)
  exact ⟨r, hcardr, hr.trans hsub, hc⟩

end Erdos107.Existence
