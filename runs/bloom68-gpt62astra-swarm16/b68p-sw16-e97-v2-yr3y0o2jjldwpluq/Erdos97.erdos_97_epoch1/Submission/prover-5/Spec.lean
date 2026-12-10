import FormalConjecturesUtil
import Submission.ShapeReal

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

/-- Turns the coordinates, exposing linear functionals, and four neighbors into a set in the
Euclidean plane. In particular, the construction preserves the number of sites. -/
theorem unit_stars_of_coordinates {I : Type*} [Fintype I] [Nonempty I]
    (x y u v : I → ℝ) (edge : I → Fin 4 → I)
    (expose : ∀ i j : I, i ≠ j → u i * x j + v i * y j < u i * x i + v i * y i)
    (distinct : ∀ i, Function.Injective (edge i))
    (unit : ∀ i k, (x i - x (edge i k)) ^ 2 + (y i - y (edge i k)) ^ 2 = 1) :
    ∃ A : Finset ℝ², A.card = Fintype.card I ∧ A.Nonempty ∧
      ConvexIndep A ∧ HasNUnitDistanceProperty 4 A := by
  classical
  let p : I → ℝ² := fun i ↦ WithLp.toLp 2 ![x i, y i]
  let eval : I → ℝ² → ℝ := fun i z ↦ u i * z 0 + v i * z 1
  have lin (i : I) : IsLinearMap ℝ (eval i) := by
    constructor
    · intro a b
      change _ * (a 0 + b 0) + _ * (a 1 + b 1) = _
      dsimp [eval]; ring
    · intro r a
      change _ * (r * a 0) + _ * (r * a 1) = r * (_ * a 0 + _ * a 1)
      ring
  have sep (i j : I) (h : i ≠ j) : eval i (p j) < eval i (p i) := expose i j h
  have inj : Function.Injective p := by
    intro i j e
    by_contra h
    simpa [e] using sep i j h
  let A := Finset.univ.image p
  have memA (z : ℝ²) : z ∈ A ↔ ∃ i, p i = z := by simp [A]
  refine ⟨A, ?_, ⟨_, (memA _).2 ⟨Classical.arbitrary I, rfl⟩⟩, ?_, ?_⟩
  · dsimp only [A]; rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
  · intro z hz
    rcases (memA _).1 hz with ⟨i, rfl⟩
    have sub : (A : Set ℝ²) \ {p i} ⊆ {w | eval i w < eval i (p i)} := by
      intro w hw
      rcases (memA _).1 hw.1 with ⟨j, rfl⟩
      exact sep i j fun h ↦ hw.2 (by simp [h])
    exact fun h ↦ (lt_irrefl (eval i (p i))) (convexHull_min sub (convex_halfSpace_lt (lin i) _) h)
  · intro z hz
    rcases (memA _).1 hz with ⟨i, rfl⟩
    have unitDist (k : Fin 4) : dist (p i) (p (edge i k)) = 1 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simpa [p, Real.dist_eq, sq_abs] using congr_arg Real.sqrt (unit i k)
    let nbhd := Finset.univ.image (p ∘ edge i)
    have ncard : nbhd.card = 4 := by
      dsimp only [nbhd]; rw [Finset.card_image_of_injective _ (inj.comp (distinct i))]; rfl
    change 4 ≤ (A.filter fun z ↦ dist (p i) z = 1).card
    rw [← ncard]; apply Finset.card_le_card
    intro w hw
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨(memA _).2 ⟨_, rfl⟩, unitDist k⟩

/-- A 168-vertex convex polygon with four distinct unit-distance neighbors at each vertex. -/
theorem polygon168 : ∃ A : Finset ℝ², A.card = 168 ∧ A.Nonempty ∧
    ConvexIndep A ∧ HasNUnitDistanceProperty 4 A := by
  obtain ⟨x,y,u,v,expose,inj,unit⟩ := Shape97.coordinates
  simpa only [Fintype.card_fin] using
    unit_stars_of_coordinates x y u v Shape97.edge expose inj unit

end Erdos97

theorem Erdos97.erdos_97.disproof : ¬ (type_of% @Erdos97.erdos_97) := by
  intro h
  obtain ⟨A, _, hne, hconv, hunit⟩ := Erdos97.polygon168
  apply h A hne hconv
  intro p hp
  exact ⟨1, by norm_num, hunit p hp⟩
