import Submission.EightPoints

/-!
# Checks for the portable eight-point result

These examples check the exact statement, its positive-radius interpretation,
and the need for the nonemptiness hypothesis. The guarded dependency audit fails
if the theorem acquires any dependency other than the three listed below.
-/

open EuclideanGeometry
open Erdos97

/--
info: 'Erdos97.EightPoints.erdos97_card_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Erdos97.EightPoints.erdos97_card_le_eight

example {A : Finset ℝ²} (hne : A.Nonempty) (hA : ConvexIndep A)
    (hsmall : A.card ≤ 8) : ¬ HasNEquidistantProperty 4 A :=
  Erdos97.EightPoints.erdos97_card_le_eight hne hA hsmall

/-- The exactly-eight case requires no separate nonemptiness assumption. -/
example {A : Finset ℝ²} (hA : ConvexIndep A) (hcard : A.card = 8) :
    ¬ HasNEquidistantProperty 4 A :=
  Erdos97.Portable.EightPoints.no_four_property_card_eq_eight hA hcard

/-- Every nonempty counterexample must have at least nine vertices. -/
example {A : Finset ℝ²} (hne : A.Nonempty) (hA : ConvexIndep A)
    (hall : HasNEquidistantProperty 4 A) : 9 ≤ A.card := by
  by_contra h
  exact Erdos97.EightPoints.erdos97_card_le_eight hne hA (by omega) hall

/-- The conclusion really gives a vertex with fewer than four points at every
positive distance, with no common-radius assumption. -/
example {A : Finset ℝ²} (hne : A.Nonempty) (hA : ConvexIndep A)
    (hsmall : A.card ≤ 8) :
    ∃ p ∈ A, ∀ r : ℝ, 0 < r → (A.filter fun q ↦ dist p q = r).card < 4 := by
  classical
  have h := Erdos97.EightPoints.erdos97_card_le_eight hne hA hsmall
  unfold HasNEquidistantProperty HasNEquidistantPointsOn HasNEquidistantPointsAt at h
  push Not at h
  exact h

/-- The property is vacuous for the empty set, explaining `hne`. -/
example : HasNEquidistantProperty 4 (∅ : Finset ℝ²) := by
  intro p hp
  simp only [Finset.notMem_empty] at hp

/-- In particular, the general theorem applies to a singleton. -/
example (p : ℝ²) : ¬ HasNEquidistantProperty 4 ({p} : Finset ℝ²) := by
  apply Erdos97.EightPoints.erdos97_card_le_eight
  · exact ⟨p, Finset.mem_singleton_self p⟩
  · simp [ConvexIndep]
  · simp
