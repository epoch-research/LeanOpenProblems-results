import FormalConjecturesUtil
import Submission.Realized4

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

end Erdos97

theorem Erdos97.erdos_97.disproof : ¬ (type_of% @Erdos97.erdos_97) := by
  classical
  obtain ⟨x, y, u, v, hsupport, hfour, heq⟩ := G4.realize
  let P : G4.Site → ℝ² := fun i ↦ WithLp.toLp 2 ![x i, y i]
  let L : G4.Site → ℝ² → ℝ := fun i z ↦ u i * z 0 + v i * z 1
  have hL (i : G4.Site) : IsLinearMap ℝ (L i) := by
    constructor
    · intro a b
      change _ * (a 0 + b 0) + _ * (a 1 + b 1) = _
      dsimp [L]; ring
    · intro c a
      change _ * (c * a 0) + _ * (c * a 1) = c * (_ * a 0 + _ * a 1)
      ring
  have hs (i j : G4.Site) (h : i ≠ j) : L i (P j) < L i (P i) := hsupport i j h
  have hP : Function.Injective P := by
    intro i j hij
    by_contra h
    simpa [hij] using hs i j h
  let A : Finset ℝ² := Finset.univ.image P
  have hm (z : ℝ²) : z ∈ A ↔ ∃ i, P i = z := by simp [A]
  have hn : A.Nonempty := ⟨P 0, (hm _).2 ⟨0, rfl⟩⟩
  have hc : ConvexIndep A := by
    intro z hz hconv
    obtain ⟨i, rfl⟩ := (hm _).1 hz
    have sub : (A : Set ℝ²) \ {P i} ⊆ { w | L i w < L i (P i) } := by
      intro w hw
      obtain ⟨j, rfl⟩ := (hm _).1 hw.1
      exact hs i j (fun hij ↦ hw.2 (by simp [hij]))
    exact lt_irrefl (L i (P i)) (convexHull_min sub (convex_halfSpace_lt (hL i) _) hconv)
  intro hall
  apply hall A hn hc
  intro p hp
  obtain ⟨i, rfl⟩ := (hm _).1 hp
  have hd (k : Fin 4) : dist (P i) (P (G4.edge i k)) = Real.sqrt 4 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simpa [P, Real.dist_eq, sq_abs] using congr_arg Real.sqrt (heq i k)
  refine ⟨Real.sqrt 4, by positivity, ?_⟩
  let f : Fin 4 → ℝ² := fun k ↦ P (G4.edge i k)
  have hf : Function.Injective f := hP.comp (hfour i)
  have hcard : (Finset.univ.image f).card = 4 := by rw [Finset.card_image_of_injective _ hf]; decide
  rw [← hcard]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_filter.mpr ⟨(hm _).2 ⟨_, rfl⟩, hd k⟩
