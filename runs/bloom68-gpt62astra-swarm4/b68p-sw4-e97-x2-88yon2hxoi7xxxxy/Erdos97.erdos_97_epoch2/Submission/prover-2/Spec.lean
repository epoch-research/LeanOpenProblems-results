import FormalConjecturesUtil
import Submission.BCap
import Submission.BVerify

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

/- A two-cap counterexample.

A register has three vacant states and six occupied states. For a seven-register word
write `P` for the product of its seven complex values. Use `P` when the word has
three occupied registers and `-9*P` when it has four. The local incidence laws give
four equal-length moves from every word to words on the opposite cap (`wordStars`).
The register scales shrink fast enough that the radial functional at each product
strictly exposes it; the two caps also strictly separate each other (`pos_sep`).
The following argument turns these indexed data into a finite set in the real plane.
-/
namespace Back97

theorem of_cert {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y a b R : ι → ℝ) (T : ι → Finset ι)
    (hsep : ∀ i j, i ≠ j → a i * x j + b i * y j < a i * x i + b i * y i)
    (hR : ∀ i, 0 < R i) (hT : ∀ i, 4 ≤ (T i).card)
    (hd : ∀ i j, j ∈ T i → (x i - x j)^2 + (y i - y j)^2 = R i) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ Erdos97.HasNEquidistantProperty 4 A := by
  classical
  let p (i : ι) : ℝ² := !₂[x i, y i]
  let A := Finset.univ.image p
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hn
    have hx := congrArg (fun v : ℝ² => v 0) he
    have hy := congrArg (fun v : ℝ² => v 1) he
    change x i = x j at hx
    change y i = y j at hy
    simpa [hx, hy] using hsep i j hn
  refine ⟨A, Finset.univ_nonempty.image _, ?_, ?_⟩
  · intro z hz hconv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    let f (v : ℝ²) := a i * v 0 + b i * v 1
    have hf : IsLinearMap ℝ f := by
      constructor
      · intro u v
        simp only [f, PiLp.add_apply]; ring
      · intro s v
        simp only [f, PiLp.smul_apply, smul_eq_mul]; ring
    have hsub : (A : Set ℝ²) \ {p i} ⊆ {v | f v < f (p i)} := by
      rintro z ⟨hz, hne⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact hsep i j (fun h => hne (by simp [h]))
    exact lt_irrefl (f (p i)) (show f (p i) < f (p i) from convexHull_min hsub (convex_halfSpace_lt hf _) hconv)
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨Real.sqrt (R i), Real.sqrt_pos.2 (hR _), ?_⟩
    calc
      4 ≤ (T i).card := hT _
      _ = ((T i).image p).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card (Finset.image_subset_iff.mpr fun j hj => by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
        simpa [EuclideanSpace.dist_eq, Fin.sum_univ_two, p, Real.dist_eq] using
          congrArg Real.sqrt (hd i j hj))

theorem of_caps {F : Factors} (hs : StarLaws F)
    (hsep : ∀ u v, u ≠ v → dot (prod F u) (prod F v) < dot (prod F u) (prod F u))
    (hacute : ∀ u v, 0 < dot (prod F u) (prod F v)) :
    ∃ A : Finset ℝ², A.Nonempty ∧ ConvexIndep A ∧ Erdos97.HasNEquidistantProperty 4 A := by
  classical
  let _ := site_nonempty
  obtain ⟨R, T, sep, rad, hT, hd⟩ := caps_cert hs hsep hacute
  exact of_cert (fun i => (pos F i).re) (fun i => (pos F i).im)
    (fun i => (pos F i).re) (fun i => (pos F i).im) R T sep rad hT hd

end Back97

theorem Erdos97.erdos_97.disproof : ¬ (type_of% @Erdos97.erdos_97) := by
  obtain ⟨A, hA, hconv, hstars⟩ := Back97.of_caps Back97.gadget_stars Back97.gadget_global.1 Back97.gadget_global.2
  exact fun h => h A hA hconv hstars
