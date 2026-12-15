import Submission.VertexEdgeConflict

/-!
# Pulling local conflicts back along graph copies

A graph copy carries vertex and physical-edge conflict relations back to
its domain.  Injectivity of the copy ensures that a local neighbor bound
remains valid, and a jointly clean copy in the pulled-back graph pushes
forward to a jointly clean copy in the original host.  In particular this
applies to induced support subgraphs, without assuming any global bound
on conflict classes.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictCopyPullback

open E571EdgeConflict E571VertexEdgeConflict

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable (H : SimpleGraph U) (G : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel G.Adj]
variable (i : H.Copy G)

/-- Pull back vertex conflicts along an injective graph copy. -/
def vertexRel (RV : V → V → Prop) (a b : U) : Prop := RV (i a) (i b)

/-- Pull back conflicts of physical undirected edges along the same copy. -/
def edgeRel (RE : Sym2 V → Sym2 V → Prop) (e f : Sym2 U) : Prop :=
  RE (Sym2.map (fun x : U => i x) e) (Sym2.map (fun x : U => i x) f)

/-- An edge of the copied graph maps to a physical edge of the host. -/
theorem copy_map_edge_mem {e : Sym2 U} (he : e ∈ H.edgeSet) :
    Sym2.map (fun x : U => i x) e ∈ G.edgeSet := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [H.mem_edgeSet] at he
    rw [Sym2.map_mk, G.mem_edgeSet]
    exact i.toHom.map_adj he

/-- A locally bounded vertex relation remains locally bounded on the
copied graph. -/
theorem vertexRel_locally_bounded (RV : V → V → Prop) (q : ℕ)
    (hlocal : LocallyVertexBounded G RV q) : LocallyVertexBounded H (vertexRel H G i RV) q := by
  classical
  intro a x
  let A : Finset U := (H.neighborFinset x).filter (vertexRel H G i RV a)
  let B : Finset V := (G.neighborFinset (i x)).filter (RV (i a))
  have hmap : Set.MapsTo (fun u : U => i u) A B := by
    intro u hu
    obtain ⟨hnear, hrel⟩ := Finset.mem_filter.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨(G.mem_neighborFinset (i x) (i u)).mpr (i.toHom.map_adj
      ((H.mem_neighborFinset x u).mp hnear)), ?_⟩
    exact hrel
  have hinj : Set.InjOn (fun u : U => i u) A := fun _ _ _ _ heq => i.injective heq
  have hc : A.card ≤ B.card := Finset.card_le_card_of_injOn _ hmap hinj
  exact hc.trans (hlocal (i a) (i x))

/-- A locally bounded physical-edge relation remains locally bounded on the
copied graph. -/
theorem edgeRel_locally_bounded (RE : Sym2 V → Sym2 V → Prop) (q : ℕ)
    (hlocal : LocallyBounded G RE q) : LocallyBounded H (edgeRel H G i RE) q := by
  classical
  intro e he x
  let e' := Sym2.map (fun u : U => i u) e
  let A : Finset U := (H.neighborFinset x).filter fun u => edgeRel H G i RE e s(x,u)
  let B : Finset V := (G.neighborFinset (i x)).filter fun v => RE e' s(i x,v)
  have hmap : Set.MapsTo (fun u : U => i u) A B := by
    intro u hu
    obtain ⟨hnear, hrel⟩ := Finset.mem_filter.mp hu
    apply Finset.mem_filter.mpr
    refine ⟨(G.mem_neighborFinset (i x) (i u)).mpr (i.toHom.map_adj
      ((H.mem_neighborFinset x u).mp hnear)), ?_⟩
    simpa only [edgeRel, Sym2.map_mk] using hrel
  have hinj : Set.InjOn (fun u : U => i u) A := fun _ _ _ _ heq => i.injective heq
  have hc : A.card ≤ B.card := Finset.card_le_card_of_injOn _ hmap hinj
  exact hc.trans (hlocal e' (copy_map_edge_mem H G i he) (i x))

/-- Symmetry is preserved by pullback. -/
theorem vertexRel_symm (RV : V → V → Prop) (hsym : Std.Symm RV) :
    Std.Symm (vertexRel H G i RV) := ⟨fun _ _ h => hsym.symm _ _ h⟩

/-- Symmetry of physical-edge conflicts is preserved by pullback. -/
theorem edgeRel_symm (RE : Sym2 V → Sym2 V → Prop) (hsym : Std.Symm RE) :
    Std.Symm (edgeRel H G i RE) := ⟨fun _ _ h => hsym.symm _ _ h⟩

/-- Push a jointly clean copy through the host copy. -/
theorem jointCleanCopy_push {W : Type*} (F : SimpleGraph W)
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hcopy : JointCleanCopy H (vertexRel H G i RV) (edgeRel H G i RE) F) :
    JointCleanCopy G RV RE F := by
  obtain ⟨f, hv, he⟩ := hcopy
  refine ⟨i.comp f, ?_, ?_⟩
  · intro a b hab hrel
    exact hv a b hab hrel
  · intro a b c d hab hcd hne hrel
    have hne' : s(f a,f b) ≠ s(f c,f d) := by
      intro heq
      apply hne
      have h := congrArg (Sym2.map (fun u : U => i u)) heq
      simpa only [Sym2.map_mk, SimpleGraph.Copy.comp_apply] using h
    apply he a b c d hab hcd hne'
    simpa only [edgeRel, Sym2.map_mk, SimpleGraph.Copy.comp_apply] using hrel

end E571ConflictCopyPullback
