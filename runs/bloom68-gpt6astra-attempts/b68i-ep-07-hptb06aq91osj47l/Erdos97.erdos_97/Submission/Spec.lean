import FormalConjecturesUtil
import Submission.SmallCases

/-!
# Erdős Problem 97

*Reference:* [erdosproblems.com/97](https://www.erdosproblems.com/97)
-/

open EuclideanGeometry
open Real

namespace Erdos97

/--
A set of points $A$ has n equidistant points at $p$
if there exist at least $n$ other points in $A$ that are equidistant from $p$.
-/
def HasNEquidistantPointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  ∃ r : ℝ, r > 0 ∧ (A.filter fun q ↦ dist p q = r).card ≥ n

/--
A set of points $A$ has n equidistant points on a set of points $B$
if for every point in $B$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantPointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNEquidistantPointsAt n A p

/--
A set of points $A$ has n equidistant property
if for every point in $A$, there exist at least $n$ other points in $A$ that are equidistant from it.
-/
def HasNEquidistantProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNEquidistantPointsOn n A A

/-- A verified small-cardinality case; no convexity assumption is needed. -/
theorem erdos_97_of_card_le_six (A : Finset ℝ²) (hA : A.Nonempty)
    (hcard : A.card ≤ 6) : ¬HasNEquidistantProperty 4 A :=
  no_four_equidistant_of_card_le_six A hA hcard

/-- The conjectured conclusion holds, without a cardinality bound, for concyclic sets. -/
theorem erdos_97_of_cospherical (A : Finset ℝ²) (hA : A.Nonempty)
    (hC : Cospherical (A : Set ℝ²)) : ¬HasNEquidistantProperty 4 A := by
  intro hall
  obtain ⟨p, hp⟩ := hA
  obtain ⟨r, hr, hcard⟩ := hall p hp
  have htwo := circle_filter_card_le_two_of_cospherical A hC hp hr
  omega

/-- Any counterexample contains a cardinality-minimal counterexample. Such a set
has at least seven points and is not concyclic. This is a reduction, not an
existence assertion. -/
theorem minimal_counterexample_subset (A : Finset ℝ²) (hA : A.Nonempty)
    (hconv : ConvexIndep (A : Set ℝ²)) (hbad : HasNEquidistantProperty 4 A) :
    ∃ B ⊆ A, B.Nonempty ∧ ConvexIndep (B : Set ℝ²) ∧
      HasNEquidistantProperty 4 B ∧ 7 ≤ B.card ∧
      ¬Cospherical (B : Set ℝ²) ∧
      ∀ C ⊆ B, C.Nonempty → HasNEquidistantProperty 4 C → B.card ≤ C.card := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ B : Finset ℝ²,
    B.card = n ∧ B ⊆ A ∧ B.Nonempty ∧ HasNEquidistantProperty 4 B
  have hex : ∃ n, P n := ⟨A.card, A, rfl, Finset.Subset.refl A, hA, hbad⟩
  obtain ⟨B, hBn, hBA, hBne, hBbad⟩ := Nat.find_spec hex
  have hBconv : ConvexIndep (B : Set ℝ²) := by
    intro p hp hmem
    apply hconv p (hBA hp)
    apply convexHull_mono (s := (B : Set ℝ²) \ {p})
      (t := (A : Set ℝ²) \ {p}) _ hmem
    intro x hx
    exact ⟨hBA hx.1, hx.2⟩
  have hseven : 7 ≤ B.card := by
    by_contra h
    exact erdos_97_of_card_le_six B hBne (by omega) hBbad
  have hnoncyclic : ¬Cospherical (B : Set ℝ²) := fun hC ↦
    erdos_97_of_cospherical B hBne hC hBbad
  refine ⟨B, hBA, hBne, hBconv, hBbad, hseven, hnoncyclic, ?_⟩
  intro C hCB hCne hCbad
  rw [hBn]
  exact Nat.find_min' hex ⟨C, rfl, hCB.trans hBA, hCne, hCbad⟩

/--
A set of points $A$ has n unit distance points at $p$
if there exist at least $n$ other points in $A$ that are at unit distance from $p$.
-/
def HasNUnitDistancePointsAt (n : ℕ) (A : Finset ℝ²) (p : ℝ²) : Prop :=
  (A.filter fun q ↦ dist p q = 1).card ≥ n

/--
A set of points $A$ has n unit distance points on a set of points $B$
if for every point in $B$, there exist at least $n$ other points in $A$ that are at unit distance from it.
-/
def HasNUnitDistancePointsOn (n : ℕ) (A : Finset ℝ²) (B : Finset ℝ²) : Prop :=
  ∀ p ∈ B, HasNUnitDistancePointsAt n A p

/--
A set of points $A$ has n unit distance property
if for every point in $A$, there exist at least $n$ other points in $A$ that are at unit distance from it.
-/
def HasNUnitDistanceProperty (n : ℕ) (A : Finset ℝ²) : Prop :=
  HasNUnitDistancePointsOn n A A

/--
Does every convex polygon have a vertex with no other 4 vertices equidistant from it?
-/
theorem erdos_97 :
    ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬HasNEquidistantProperty 4 A := by
  sorry

/--
A two-part partition $\{A, B\}$ of $V$ is a cut if the convex hulls of $A$ and $B$ are disjoint.
-/
def IsCut (V A B : Finset ℝ²) : Prop :=
  A ∪ B = V ∧ Disjoint A B ∧
  Disjoint (convexHull ℝ (A : Set ℝ²)) (convexHull ℝ (B : Set ℝ²))

end Erdos97

theorem Erdos97.erdos_97.disproof : ¬ (type_of% @Erdos97.erdos_97) := sorry
