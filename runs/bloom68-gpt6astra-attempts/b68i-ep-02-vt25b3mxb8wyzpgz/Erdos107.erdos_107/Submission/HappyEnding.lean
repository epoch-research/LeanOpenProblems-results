import Submission.HappyEndingGeometry
import Submission.HappyEndingRamsey

/-!
# The coarse happy-ending theorem

For every `n`, some finite number of planar points in general position forces
`n` points in convex position, using the actual `EuclideanGeometry.HasConvexNGon`
definition. This is only an existence theorem; it does not assert the proposed
sharp upper bound `2^(n-2)+1`.

The proof colours triples in an arbitrary enumeration by coordinate orientation,
applies finite Ramsey, and uses supporting edges to establish convex independence.
-/

open scoped EuclideanGeometry
open EuclideanGeometry ESLower

namespace ESHappyEnding

/-- The orientation colour of a triple, extended harmlessly to all finite sets. -/
noncomputable def orientationColor {m : ℕ} (p : Fin m → ℝ²)
    (e : Finset (Fin m)) : Bool := by
  classical
  exact decide (∀ a ∈ e, ∀ b ∈ e, ∀ c ∈ e,
    a < b → b < c → 0 < orient (p a) (p b) (p c))

/-- On an increasing triple the colouring records exactly its orientation sign. -/
theorem orientationColor_triple {m : ℕ} (p : Fin m → ℝ²) {i j k : Fin m}
    (hij : i < j) (hjk : j < k) :
    orientationColor p {i, j, k} = true ↔ 0 < orient (p i) (p j) (p k) := by
  classical
  rw [orientationColor, decide_eq_true_eq]
  constructor
  · intro h
    exact h i (by simp) j (by simp) k (by simp) hij hjk
  · intro h a ha b hb c hc hab hbc
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> first | assumption | omega

/-- A homogeneous orientation set is convex independent if the original points
are distinct and no three are collinear. -/
theorem convexIndep_of_monochromatic_orientation {m : ℕ} (p : Fin m → ℝ²)
    (hp : Function.Injective p) (hnt : NonTrilinear (Set.range p))
    (S : Finset (Fin m)) (b : Bool) (hmono : Monochromatic (orientationColor p) 3 b S) :
    ConvexIndep (p '' (S : Set (Fin m))) := by
  have hnz : ∀ i j k : Fin m, i < j → j < k → orient (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hjk hz
    exact hnt (Set.mem_range_self i) (Set.mem_range_self j) (Set.mem_range_self k)
      (hp.ne hij.ne) (hp.ne hjk.ne) (hp.ne (hij.trans hjk).ne)
      (collinear_of_orient_eq_zero hz)
  cases b
  · apply convexIndep_of_ordered_orient S p hp.injOn (-1)
    intro i hi j hj k hk hij hjk
    have he := hmono {i, j, k} (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hi, hj, hk⟩)
      (Finset.card_triple_eq_three_iff.mpr ⟨hij.ne, (hij.trans hjk).ne, hjk.ne⟩)
    have hnot : ¬ 0 < orient (p i) (p j) (p k) := by
      intro h
      have h' := (orientationColor_triple p hij hjk).mpr h
      rw [he] at h'
      contradiction
    have hne := hnz i j k hij hjk
    simp only [neg_one_mul]
    have hle := le_of_not_gt hnot
    exact neg_pos.mpr (lt_of_le_of_ne hle hne)
  · apply convexIndep_of_ordered_orient S p hp.injOn 1
    intro i hi j hj k hk hij hjk
    have he := hmono {i, j, k} (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hi, hj, hk⟩)
      (Finset.card_triple_eq_three_iff.mpr ⟨hij.ne, (hij.trans hjk).ne, hjk.ne⟩)
    simpa only [one_mul] using (orientationColor_triple p hij hjk).mp he

/-- **The coarse happy-ending theorem**, for every natural number, including
`0`, `1`, and `2`. No sharp value or explicit bound for the threshold is claimed. -/
theorem exists_happy_ending (n : ℕ) :
    ∃ N, ∀ pts : Finset ℝ², pts.card = N → NonTrilinear (pts : Set ℝ²) →
      HasConvexNGon n (pts : Set ℝ²) := by
  classical
  obtain ⟨N, hN⟩ := exists_ramsey_three_diagonal n
  refine ⟨N, fun pts hcard hnt => ?_⟩
  let e : pts ≃ Fin N := Finset.equivFinOfCardEq hcard
  let p : Fin N → ℝ² := fun i => (e.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  have hprange : Set.range p ⊆ (pts : Set ℝ²) := by
    rintro _ ⟨i, rfl⟩
    exact (e.symm i).property
  have hnt' : NonTrilinear (Set.range p) := hnt.mono hprange
  obtain ⟨S, hS, b, hb⟩ := hN (orientationColor p)
  refine ⟨S.image p, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S hp, hS]
  · rintro _ hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (e.symm i).property
  · simpa only [Finset.coe_image] using
      convexIndep_of_monochromatic_orientation p hp hnt' S b hb

/-- The requested universally quantified formulation. -/
theorem happy_ending :
    ∀ n : ℕ, ∃ N, ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) :=
  exists_happy_ending

end ESHappyEnding
