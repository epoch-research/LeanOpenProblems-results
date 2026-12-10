import FormalConjecturesUtil
import Submission.Geom12
import Submission.NumRoot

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

/-- The exposed coordinate certificate in `E97Geo.from_root` gives a
convex-independent finset with the four-equidistant property. -/
private theorem Erdos97.contradict_of_coords {I : Type*} [Fintype I] [Nonempty I]
    (x y u v : I → ℝ) (E : I → Fin 4 → I)
    (hs : ∀ i j : I, i ≠ j → u i * x j + v i * y j < u i * x i + v i * y i)
    (hil : ∀ i, Function.Injective (E i))
    (hd : ∀ i k, (x i - x (E i k)) ^ 2 + (y i - y (E i k)) ^ 2 = 1) :
    ¬ (∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬ HasNEquidistantProperty 4 A) := by
  classical
  let p : I → ℝ² := fun i ↦ WithLp.toLp 2 ![x i, y i]
  let L : I → ℝ² → ℝ := fun i z ↦ u i * z 0 + v i * z 1
  have hL (i : I) : IsLinearMap ℝ (L i) := by
    constructor
    · intro a b; change _ * (a 0 + b 0) + _ * (a 1 + b 1) = _
      dsimp [L]; ring
    · intro c a; change _ * (c * a 0) + _ * (c * a 1) = c * (_ * a 0 + _ * a 1)
      ring
  have hs' (i j : I) (hne : i ≠ j) : L i (p j) < L i (p i) := hs i j hne
  have hi : Function.Injective p := by
    intro i j hj; by_contra h
    have := hs' i j h; simp [hj] at this
  let A := Finset.univ.image p
  have hm (z : ℝ²) : z ∈ A ↔ ∃ i, p i = z := by simp [A]
  have hc : ConvexIndep A := by
    intro z hz hconv; obtain ⟨i,rfl⟩ := (hm _).1 hz
    have hsub : (A : Set ℝ²) \ {p i} ⊆ { z | L i z < L i (p i) } := by
      intro z h; obtain ⟨j,rfl⟩ := (hm _).1 h.1
      exact hs' i j (fun e ↦ h.2 (by simp [e]))
    exact (lt_irrefl (L i (p i))) (convexHull_min hsub (convex_halfSpace_lt (hL i) _) hconv)
  intro h
  apply h A ⟨_, (hm _).2 ⟨Classical.arbitrary I, rfl⟩⟩ hc
  intro z hz; obtain ⟨i,rfl⟩ := (hm _).1 hz
  refine ⟨1, by norm_num, ?_⟩
  have hdist (k : Fin 4) : dist (p i) (p (E i k)) = 1 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simpa [p, Real.dist_eq, sq_abs] using congr_arg Real.sqrt (hd i k)
  let f : Fin 4 → ℝ² := fun k ↦ p (E i k)
  have hf : Function.Injective f := hi.comp (hil i)
  have card4 : (Finset.univ.image f).card = 4 := by
    rw [Finset.card_image_of_injective _ hf]; decide
  rw [← card4]; apply Finset.card_le_card
  intro q hq; obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hq
  exact Finset.mem_filter.mpr ⟨(hm _).2 ⟨_, rfl⟩, hdist k⟩

theorem Erdos97.erdos_97.disproof : ¬ (type_of% @Erdos97.erdos_97) := by
  obtain ⟨t, hbox, hroot⟩ := E97Cert.root168
  obtain ⟨x, y, u, v, hs, hi, hd⟩ :=
    E97Geo.from_root t (fun i ↦ (hbox i).trans (by norm_num)) hroot
  exact Erdos97.contradict_of_coords x y u v E97Geo.N hs hi hd
