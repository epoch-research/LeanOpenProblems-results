import FormalConjecturesUtil
import Submission.CoreCert
import Submission.CoreEdges
import Submission.CoreRoot
import Submission.CoreSupport
import Submission.CoreTaylor
import Submission.CoreTrig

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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
open E97Core in
theorem Erdos97.erdos_97.disproof : ¬ (type_of% @Erdos97.erdos_97) := by
  classical
  have htrig : |Real.cos angle - (C : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) ∧
      |Real.sin angle - (S : ℝ) / (D : ℝ)| ≤ 2 / (D : ℝ) := by
    simpa only [C, S, E97Core.angle, D, Int.cast_pow, Int.cast_ofNat] using
      And.intro TrigCert.cos_sin_bounds.1.le TrigCert.cos_sin_bounds.2.le
  obtain ⟨z,hz,hbars⟩ := core_root bI bI_bound bjI_bound fI_bound
    (barF_center_le htrig.1 htrig.2 centerI_bound)
    (barF_remainder htrig.1 htrig.2 centerI_bound)
  have hbox (i : Row) : |z i - x0 i| ≤ 1 / (R : ℝ) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (z - x0) i).trans hz
  -- Place the certified orbit in the Euclidean plane by the real orthonormal basis (1,i).
  let e := Complex.orthonormalBasisOneI.repr
  let f : Idx → ℝ² := fun p => e (point z p)
  let L (p : Idx) : ℝ² →ₗ[ℝ] ℝ := (supportFace p).comp e.symm.toLinearEquiv.toLinearMap
  have hs (p q : Idx) (hne : q ≠ p) : L p (f q) < L p (f p) := by
    simpa only [L, f, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply] using
      (show supportFace p (e.symm (e (point z q))) < supportFace p (e.symm (e (point z p))) by
        simpa only [LinearIsometryEquiv.symm_apply_apply] using
          supportFace_strict htrig.1 htrig.2 hbox p q hne)
  have hf : Function.Injective f := by
    intro p q hpq
    by_contra hn
    exact (hs q p hn).ne (congrArg (L q) hpq)
  let A := Finset.univ.image f
  have ha (p : Idx) : f p ∈ A := Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  intro conjecture
  apply conjecture A ⟨_, ha (0,0)⟩
  · -- Each support functional is strictly maximized at its own index.
    intro x hx hc
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    have hsub : ((A : Set ℝ²) \ {f p}) ⊆ (L p) ⁻¹' Set.Iio (L p (f p)) := by
      intro y hy
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy.1
      exact hs p q (fun eq => hy.2 (by rw [eq]; exact Set.mem_singleton _))
    exact (lt_irrefl _ : ¬ L p (f p) < L p (f p))
      (convexHull_min hsub ((convex_Iio _).linear_preimage (L p)) hc)
  · -- The four certified neighboring labels give four distinct points at radius one.
    intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨g,hg,hgdist⟩ := core_neighbors z hbars p
    let T := Finset.univ.image (f ∘ g)
    have hcard : T.card = 4 := by
      rw [Finset.card_image_of_injective _ (hf.comp hg)]
      exact Finset.card_fin _
    refine ⟨1, zero_lt_one, hcard ▸ ?_⟩
    apply Finset.card_le_card
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_filter.mpr ⟨ha _, ?_⟩
    exact (e.dist_map _ _).trans (hgdist j)
