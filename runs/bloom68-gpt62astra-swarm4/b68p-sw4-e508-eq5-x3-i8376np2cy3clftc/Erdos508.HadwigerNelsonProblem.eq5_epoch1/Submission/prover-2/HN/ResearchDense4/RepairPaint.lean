import Submission.HN.ResearchDense4.Base
import Mathlib.Topology.LocallyFinite

/-! Simultaneous relabeling in separated, locally finite open patches. In a solid
patch we initially paint only the old dense open cores; regularization fills the patch. -/
namespace HN4.Chart
open Set

structure Patches (ι : Type) where
  G : ι → Set Plane
  opened : ∀ i, IsOpen (G i)
  finiteNear : LocallyFinite (fun i => closure (G i))
  separated : Pairwise (fun i j => Disjoint (closure (G i)) (closure (G j)))
  rename : ι → Label → Label

namespace Patches
variable {ι : Type} (P : Patches ι) (C : Chart)

def outside : Set Plane := (⋃ i, closure (P.G i))ᶜ

def localCore (i : ι) (j : Label) : Set Plane := ⋃ k : {k // P.rename i k = j}, C.U k.1

def paint (j : Label) : Set Plane := (P.outside ∩ C.U j) ∪ ⋃ i, P.G i ∩ P.localCore C i j

theorem open_paint (j : Label) : IsOpen (P.paint C j) :=
  ((P.finiteNear.isClosed_iUnion (fun _ => isClosed_closure)).isOpen_compl.inter (C.opened _)).union
    (isOpen_iUnion fun i => (P.opened i).inter (isOpen_iUnion fun k => C.opened k.val))

lemma index_eq {i k : ι} {x : Plane} (hi : x ∈ closure (P.G i)) (hk : x ∈ closure (P.G k)) : i = k :=
  by_contra fun hn => disjoint_left.mp (P.separated hn) hi hk

private lemma not_out {i : ι} {x : Plane} (hi : x ∈ closure (P.G i)) : x ∉ P.outside :=
  fun ho => ho (mem_iUnion.mpr ⟨i,hi⟩)

theorem disjoint_paint : Pairwise fun j k => Disjoint (P.paint C j) (P.paint C k) := by
  intro j k hjk
  apply disjoint_left.mpr
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact disjoint_left.mp (C.disj _ _ hjk) hx.2 hy.2
  · obtain ⟨i,hi,_⟩ := mem_iUnion.mp hy
    exact P.not_out (subset_closure hi) hx.1
  · obtain ⟨i,hi,_⟩ := mem_iUnion.mp hx
    exact P.not_out (subset_closure hi) hy.1
  · obtain ⟨i,hi,hx⟩ := mem_iUnion.mp hx
    obtain ⟨k',hk,hy⟩ := mem_iUnion.mp hy
    obtain rfl := P.index_eq (subset_closure hi) (subset_closure hk)
    obtain ⟨⟨a,ha⟩,hx⟩ := mem_iUnion.mp hx
    obtain ⟨⟨b,hb⟩,hy⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (C.disj a b (fun h => hjk (ha.symm.trans (h ▸ hb)))) hx hy

theorem dense_paint : Dense (⋃ j, P.paint C j) := by
  let S := P.outside ∪ ⋃ i, P.G i
  have hs : Dense S := by
    intro x
    by_cases hx : x ∈ P.outside
    · exact subset_closure (Or.inl hx)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (not_not.mp hx : x ∈ ⋃ i, closure (P.G i))
      exact closure_mono ((subset_iUnion P.G i).trans subset_union_right) hi
  apply (hs.inter_of_isOpen_right C.dense (isOpen_iUnion C.opened)).mono
  rintro x ⟨hS,hC⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hC
  rcases hS with ho | hi
  · exact mem_iUnion.mpr ⟨k,Or.inl ⟨ho,hk⟩⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨P.rename i k,Or.inr (mem_iUnion.mpr ⟨i,hi,mem_iUnion.mpr ⟨⟨k,rfl⟩,hk⟩⟩)⟩

/-- No contribution from a patch can appear from infinity. At a point inside `G i`
the outside contributes nothing; on its frontier only it and the old list can occur. -/
theorem closure_paint {j : Label} {x : Plane} (h : x ∈ closure (P.paint C j)) :
    (x ∈ closure P.outside ∧ j ∈ C.L x) ∨
      ∃ i, x ∈ closure (P.G i) ∧ j ∈ (C.L x).image (P.rename i) := by
  classical
  rw [paint, closure_union] at h
  rcases h with ho | hi
  · exact Or.inl ⟨closure_mono inter_subset_left ho,C.mem_L.mpr (closure_mono inter_subset_right ho)⟩
  · have lf : LocallyFinite (fun i => P.G i ∩ P.localCore C i j) :=
      P.finiteNear.subset fun _ => inter_subset_left.trans subset_closure
    rw [lf.closure_iUnion] at hi
    obtain ⟨i,hi⟩ := mem_iUnion.mp hi
    have hloc := closure_mono (inter_subset_right : P.G i ∩ P.localCore C i j ⊆ _) hi
    rw [localCore,closure_iUnion_of_finite] at hloc
    obtain ⟨k,hk⟩ := mem_iUnion.mp hloc
    exact Or.inr ⟨i,closure_mono inter_subset_left hi,Finset.mem_image.mpr ⟨k.1,C.mem_L.mpr hk,k.2⟩⟩

theorem inside_not_closure_outside {i : ι} {x : Plane} (h : x ∈ P.G i) :
    x ∉ closure P.outside := by
  have sub : P.outside ⊆ (P.G i)ᶜ := fun _ ho hi => P.not_out (subset_closure hi) ho
  exact fun hx => (P.opened i).isClosed_compl.closure_subset (closure_mono sub hx) h

end Patches
end HN4.Chart
