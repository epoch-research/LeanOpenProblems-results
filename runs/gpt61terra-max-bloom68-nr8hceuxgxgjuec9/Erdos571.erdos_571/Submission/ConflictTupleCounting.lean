import Submission.ThetaFamilyCoarseUpper
import Submission.VertexEdgeConflict

/-!
# Bounded-coordinate fibers for locally conflicting tuples

This is the finite union-bound mechanism used below to select a clean copy
inside a large biclique.  It bounds a set of tuples by fixing all but one
coordinate; it does not assert any global bound on an edge's conflicts.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictTuple

/-- If every fiber in coordinate `j` has at most `q` allowed values, then
at most `q*N^(m-1)` tuples satisfy the predicate. -/
theorem card_filter_le_of_update_fiber (m N q : ℕ) (j : Fin m)
    (P : (Fin m → Fin N) → Prop)
    (hfiber : ∀ f : Fin m → Fin N,
      ((univ : Finset (Fin N)).filter fun x => P (Function.update f j x)).card ≤ q) :
    ((univ : Finset (Fin m → Fin N)).filter P).card ≤ q * N^(m-1) := by
  classical
  let S := (univ : Finset (Fin m → Fin N)).filter P
  let res : (Fin m → Fin N) → ({i : Fin m // i ≠ j} → Fin N) := fun f i => f i
  have hf (r : {i : Fin m // i ≠ j} → Fin N) (hr : r ∈ S.image res) :
      ((S.filter fun f => res f = r)).card ≤ q := by
    obtain ⟨g, hg, hgr⟩ := Finset.mem_image.mp hr
    let F := S.filter fun f => res f = r
    let B := (univ : Finset (Fin N)).filter fun x => P (Function.update g j x)
    have hmap : Set.MapsTo (fun f : Fin m → Fin N => f j) F B := by
      intro f hf
      have hf' := Finset.mem_filter.mp hf
      have hP : P f := (Finset.mem_filter.mp hf'.1).2
      have hres : res f = res g := hf'.2.trans hgr.symm
      have heq : Function.update g j (f j) = f := by
        funext i
        by_cases hi : i = j
        · subst i
          simp
        · have hgi := congrFun hres ⟨i,hi⟩
          simpa [res, Function.update_of_ne hi] using hgi.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [heq] using hP⟩
    have hinj : Set.InjOn (fun f : Fin m → Fin N => f j) F := by
      intro f hf f' hf' hval
      have hres : res f = res f' :=
        (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hf').2.symm
      funext i
      by_cases hi : i = j
      · subst i
        exact hval
      · exact congrFun hres ⟨i,hi⟩
    exact (Finset.card_le_card_of_injOn _ hmap hinj).trans (hfiber g)
  have hcount := Finset.card_le_mul_card_image S q hf
  have himage : (S.image res).card ≤ N^(m-1) := by
    calc
      _ ≤ Fintype.card ({i : Fin m // i ≠ j} → Fin N) := Finset.card_le_univ _
      _ = N^(m-1) := by
        simp only [Fintype.card_fun, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, Fintype.card_fin]
  exact hcount.trans (Nat.mul_le_mul_left q himage)

section LocalPullback

open E571EdgeConflict E571VertexEdgeConflict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An injectively indexed set of neighbors contains at most `qV` vertices
conflicting with a prescribed vertex. -/
theorem card_vertex_filter_le (RV : V → V → Prop) (qV : ℕ)
    (hV : LocallyVertexBounded G RV qV) (z v : V) (N : ℕ) (f : Fin N → V)
    (hinj : Function.Injective f) (hneigh : ∀ i, G.Adj v (f i)) :
    ((univ : Finset (Fin N)).filter fun i => RV z (f i)).card ≤ qV := by
  classical
  let S := (univ : Finset (Fin N)).filter fun i => RV z (f i)
  have hsub : S.image f ⊆ (G.neighborFinset v).filter (RV z) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr (hneigh i),
      (Finset.mem_filter.mp hi).2⟩
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ ((G.neighborFinset v).filter (RV z)).card := Finset.card_le_card hsub
    _ ≤ qV := hV z v

/-- An injectively indexed set of neighbors contains at most `qE` new
incident edges conflicting with one prescribed physical host edge. -/
theorem card_edge_filter_le (RE : Sym2 V → Sym2 V → Prop) (qE : ℕ)
    (hE : LocallyBounded G RE qE) (e : Sym2 V) (he : e ∈ G.edgeSet)
    (v : V) (N : ℕ) (f : Fin N → V)
    (hinj : Function.Injective f) (hneigh : ∀ i, G.Adj v (f i)) :
    ((univ : Finset (Fin N)).filter fun i => RE e s(v,f i)).card ≤ qE := by
  classical
  let S := (univ : Finset (Fin N)).filter fun i => RE e s(v,f i)
  have hsub : S.image f ⊆ (G.neighborFinset v).filter (fun w => RE e s(v,w)) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr (hneigh i),
      (Finset.mem_filter.mp hi).2⟩
  calc
    S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ ((G.neighborFinset v).filter fun w => RE e s(v,w)).card := Finset.card_le_card hsub
    _ ≤ qE := hE e he v

end LocalPullback
end E571ConflictTuple
