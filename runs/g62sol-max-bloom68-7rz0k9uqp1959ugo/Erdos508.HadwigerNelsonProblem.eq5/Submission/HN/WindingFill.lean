import Submission.HN.WindingTriangle
import Submission.HN.WindingGridEdge
import Mathlib.Topology.TietzeExtension

/-!
# Filling by a real lift and a collar

A zero-winding circle map has a real lift on a path-connected open complement.
Tietze extends its restriction from a closed patch frontier (in fact one may
use a closed collar). A collar homotopy then restores the *original* graph map
on the frontier, not merely its folded version. The tree and missing-edge cases
need only a null homotopy on an open neighborhood of the frontier.
-/

open Set Topology HN.PairCut HN.Rim
open scoped unitInterval

namespace HN.Winding

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Continuous inclusion of one subspace in another. -/
def incl {A B : Set X} (h : A ⊆ B) : C(A,B) := ⟨Set.inclusion h, continuous_inclusion h⟩

@[simp] theorem incl_val {A B : Set X} (h : A ⊆ B) (x : A) : (incl h x).val = x.val := rfl

/-- Extend a lift from any closed portion of its domain. Compactness or local
connectedness of that portion is not required. -/
theorem exists_lift_extension [NormalSpace X] {U A : Set X} (hA : IsClosed A) (hAU : A ⊆ U)
    (L : C(U,ℝ)) : ∃ M : C(X,ℝ), M.restrict A = L.comp (incl hAU) :=
  (L.comp (incl hAU)).exists_restrict_eq hA

/-- The circle filling principle, expressed with winding on all loops, rather
than with a chosen positively oriented polygon. -/
theorem exists_circle_extension_of_zero_winding [NormalSpace X] {U A : Set X}
    [PathConnectedSpace U] [LocallyPathConnectedSpace U]
    (hA : IsClosed A) (hAU : A ⊆ U) (f : C(U,Torus))
    (hz : ∀ (x : U) (γ : Path x x), winding (γ.map f.continuous) = 0) :
    ∃ g : C(X,Torus), g.restrict A = f.comp (incl hAU) := by
  obtain ⟨L,hL⟩ := exists_real_lift f hz
  obtain ⟨M,hM⟩ := exists_lift_extension hA hAU L
  refine ⟨quotient.comp M, ?_⟩
  ext x
  have e₁ := congrArg (fun g : C(A,ℝ) ↦ g x) hM
  have e₂ := congrArg (fun g : C(U,Torus) ↦ g (incl hAU x)) hL
  exact (congrArg quotient e₁).trans e₂

/-- Change a global map near a closed set by a homotopy defined on an open collar.
A cutoff gives exact agreement on `A`, even for a patch whose boundary pinches. -/
theorem exists_extension_of_collar_homotopy [NormalSpace X] {A U : Set X}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) (g : C(X,Y)) (f : C(U,Y))
    (h : (g.restrict U).Homotopic f) : ∃ k : C(X,Y), k.restrict A = f.comp (incl hAU) := by
  classical
  obtain ⟨H⟩ := h
  obtain ⟨V,hV,hAV,hV₀⟩ := normal_exists_closure_subset hA hU hAU
  have hD : Disjoint Vᶜ A := Set.disjoint_left.mpr fun x hx hxA ↦ hx (hAV hxA)
  obtain ⟨u,hu₀,hu₁,hum⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hA hD
  let t : C(X,I) := ⟨fun x ↦ ⟨u x, hum x⟩, u.continuous.subtype_mk _⟩
  let k : X → Y := fun x ↦ if hx : x ∈ U then H (t x, ⟨x,hx⟩) else g x
  have hkU : ContinuousOn k U := by
    apply continuousOn_iff_continuous_domRestrict.2
    have h' : Continuous (fun x : U ↦ H (t x,x)) :=
      H.continuous.comp ((t.continuous.comp continuous_subtype_val).prodMk continuous_id)
    convert h' using 1
    ext x
    exact dif_pos x.2
  have hkV : ContinuousOn k (closure V)ᶜ := g.continuous.continuousOn.congr (fun x hx ↦ by
    change (if h : x ∈ U then H (t x, ⟨x,h⟩) else g x) = g x
    split_ifs with h
    · have he : t x = 0 := Subtype.ext (hu₀ (fun hxV ↦ hx (subset_closure hxV)))
      rw [he]
      exact H.apply_zero _
    · rfl)
  have hcov : U ∪ (closure V)ᶜ = univ := by
    ext x
    by_cases hx : x ∈ closure V
    · simp [hV₀ hx]
    · simp [hx]
  have hk : Continuous k := continuousOn_univ.1 (hcov ▸ hkU.union_of_isOpen hkV hU isClosed_closure.isOpen_compl)
  refine ⟨⟨k,hk⟩, ?_⟩
  ext x
  change k x.val = f (incl hAU x)
  change (if h : x.val ∈ U then H (t x.val, ⟨x.val,h⟩) else g x.val) = f (incl hAU x)
  rw [dif_pos (hAU x.2), show t x.val = 1 from Subtype.ext (hu₁ x.2)]
  exact H.apply_one _

/-- A null homotopy on an open collar fills its closed core. No disk topology
of the patch is needed. -/
theorem exists_extension_of_nullhomotopic_collar [NormalSpace X] {A U : Set X}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) (f : C(U,Y)) (hf : f.Nullhomotopic) :
    ∃ g : C(X,Y), g.restrict A = f.comp (incl hAU) := by
  obtain ⟨y,hy⟩ := hf
  exact exists_extension_of_collar_homotopy hA hU hAU (.const X y) f hy.symm

/-- On a collar, a folded map factors through the logarithm of a circle map.
Extend the logarithm over the patch, then reverse the fold only in a smaller
collar. This yields equality with the original boundary values. -/
theorem exists_extension_of_fold_and_lift [NormalSpace X] {A U V : Set X}
    (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) (hUV : U ⊆ V)
    (f : C(U,Y)) (d : C(Torus,Y)) (L : C(V,ℝ))
    (H : f.Homotopic ((d.comp (quotient.comp L)).comp (incl hUV))) :
    ∃ g : C(X,Y), g.restrict A = f.comp (incl hAU) := by
  obtain ⟨W,hW,hAW,hWU⟩ := normal_exists_closure_subset hA hU hAU
  have hW' : W ⊆ U := subset_closure.trans hWU
  obtain ⟨M,hM⟩ := exists_lift_extension isClosed_closure (hWU.trans hUV) L
  let g := d.comp (quotient.comp M)
  have he : g.restrict W = ((d.comp (quotient.comp L)).comp (incl hUV)).comp (incl hW') := by
    ext x
    exact congrArg (fun r : ℝ ↦ d (quotient r))
      (congrArg (fun G : C(closure W,ℝ) ↦ G ⟨x, subset_closure x.2⟩) hM)
  have H' : (g.restrict W).Homotopic (f.comp (incl hW')) := by
    rw [he]
    exact H.symm.comp (ContinuousMap.Homotopic.refl _)
  obtain ⟨k,hk⟩ := exists_extension_of_collar_homotopy hA hW hAW g (f.comp (incl hW')) H'
  exact ⟨k, hk⟩

variable {P : Paint} {p : ℂ}

/-- The checked leaf fold, restricted to a map meeting the local tests. -/
theorem homotopic_to_triangle_fold (T : TriangleReduction P p) (f : C(X,globalSkeleton))
    (hceil : ∀ x i, 0 < (f x).val i → i ∈ P.labels p)
    (hcut : ∀ x i j, ({i,j} : Finset Label) ∈ rootMenu P p → ¬ (0 < (f x).val i ∧ 0 < (f x).val j)) :
    f.Homotopic ((includeTriangle T.embed).comp ((projectTriangle T.project).comp f)) := by
  have h := T.homotopic_inclusion.comp (ContinuousMap.Homotopic.refl (liftLocalMap P p f hceil hcut))
  simpa only [ContinuousMap.comp_assoc, include_liftLocalMap P p f hceil hcut] using h

/-- A map on the collar can be a genuine triangle with a leaf: the lift is
only of the projected triangle, while the extension matches the unfolded map. -/
theorem exists_extension_of_triangle_fold [NormalSpace X] {A U V : Set X}
    (T : TriangleReduction P p) (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) (hUV : U ⊆ V)
    (f : C(V,globalSkeleton)) (L : C(V,ℝ))
    (hL : quotient.comp L = triangleCircleMap.comp ((projectTriangle T.project).comp f))
    (hceil : ∀ x : U, ∀ i, 0 < (f (incl hUV x)).val i → i ∈ P.labels p)
    (hcut : ∀ x : U, ∀ i j, ({i,j} : Finset Label) ∈ rootMenu P p →
      ¬ (0 < (f (incl hUV x)).val i ∧ 0 < (f (incl hUV x)).val j)) :
    ∃ g : C(X,globalSkeleton), g.restrict A = f.comp (incl (hAU.trans hUV)) := by
  let d : C(Torus,globalSkeleton) := (includeTriangle T.embed).comp ⟨triangleCircle.symm, triangleCircle.symm.continuous⟩
  have he : (d.comp (quotient.comp L)).comp (incl hUV) =
      (includeTriangle T.embed).comp ((projectTriangle T.project).comp (f.comp (incl hUV))) := by
    rw [hL]
    apply ContinuousMap.ext
    intro x
    change includeTriangle T.embed (triangleCircle.symm (triangleCircle _)) = _
    rw [triangleCircle.symm_apply_apply]
    rfl
  have H := homotopic_to_triangle_fold T (f.comp (incl hUV)) hceil hcut
  rw [← he] at H
  exact exists_extension_of_fold_and_lift hA hU hAU hUV (f.comp (incl hUV)) d L H

end
end HN.Winding
