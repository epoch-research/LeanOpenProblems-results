import Submission.Existence.Geometry
import Submission.Existence.Ramsey

/-!
# Classical Erdős–Szekeres existence

A finite two-colour Ramsey theorem applied to triple orientations gives a finite
threshold for every target size. No sharp bound is claimed or used.
The linear order on the plane is arbitrary: the supporting-edge argument needs
only consistency of all increasing triple orientations, not distinct x-coordinates.
-/
open scoped EuclideanGeometry
open EuclideanGeometry ErdosSzekeresLower

namespace ErdosSzekeresExistence

/-- For every natural number `n` there is a finite threshold forcing a convex `n`-gon.
The statement also holds for `n = 0`, `1`, and `2`. -/
theorem exists_convex_ngon : ∀ n : ℕ, ∃ N : ℕ,
    ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts := by
  classical
  let : LinearOrder ℝ² := linearOrderOfSTO WellOrderingRel
  intro n
  obtain ⟨N, hN⟩ := finite_ramsey_diagonal ℝ² 3 n
  refine ⟨N, ?_⟩
  intro pts hcard hgp
  let color : Finset ℝ² → Bool := fun T => decide (OrderedPositive T)
  obtain ⟨S, hS, hScard, b, hmono⟩ := hN pts (by omega) color
  refine ⟨S, hScard, Finset.coe_subset.mpr hS, ?_⟩
  cases b with
  | true =>
    apply convexIndep_of_ordered_turns
    intro a ha b hb c hc hab hbc
    have hcol := hmono {a, b, c} (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨ha, hb, hc⟩)
      (by simp [hab.ne, hbc.ne, (hab.trans hbc).ne])
    have hpos : OrderedPositive {a, b, c} := of_decide_eq_true hcol
    exact hpos a (by simp) b (by simp) c (by simp) hab hbc
  | false =>
    apply convexIndep_of_ordered_turns_neg
    intro a ha b hb c hc hab hbc
    have hcol := hmono {a, b, c} (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨ha, hb, hc⟩)
      (by simp [hab.ne, hbc.ne, (hab.trans hbc).ne])
    have hnot : ¬ OrderedPositive {a, b, c} := of_decide_eq_false hcol
    have hne : turn a b c ≠ 0 := fun hz =>
      hgp (hS ha) (hS hb) (hS hc) hab.ne hbc.ne (hab.trans hbc).ne
        (collinear_of_turn_eq_zero hab.ne hz)
    have hle : turn a b c ≤ 0 := le_of_not_gt (fun h => hnot (orderedPositive_triple hab hbc h))
    exact lt_of_le_of_ne hle hne

end ErdosSzekeresExistence
