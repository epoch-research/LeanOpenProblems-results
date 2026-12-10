import Submission.StarWindowExecutionHost
import Submission.StarWindowHostInitialization

/-! # Finite physical path tables and reference embeddings -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution
open SimpleGraph StarWindowLocal StarWindowRouting StarWindowHost
variable {V W I H : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

/-- A finite table of actual positive paths, including the empty table. -/
structure PhysicalPaths (G : SimpleGraph V) where
  size : ℕ
  paths : PathSystem G (Fin size)

namespace PhysicalPaths
variable (P : PhysicalPaths G)
abbrev graph : SimpleGraph V := P.paths.graph
def terminals : Finset V := Finset.univ.biUnion fun i => (P.paths.path i).endpoints

lemma mem_terminals (v : V) : v ∈ P.terminals ↔ ∃ i b, P.paths.endpoint i b = v := by
  simp only [terminals, Finset.mem_biUnion, Finset.mem_univ, true_and,
    PositivePath.endpoints, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i,h | h⟩
    · exact ⟨i,false,h.symm⟩
    · exact ⟨i,true,h.symm⟩
  · rintro ⟨i,b,h⟩
    cases b
    · exact ⟨i,Or.inl h.symm⟩
    · exact ⟨i,Or.inr h.symm⟩

/-- Enumeration changes only the finite index, never an ambient label. -/
def ofSystem [Fintype I] (Q : PathSystem G I) : PhysicalPaths G :=
  ⟨Fintype.card I, Q.reindex (Fintype.equivFin I).symm (Fintype.equivFin I).symm.injective⟩

lemma ofSystem_edges [Fintype I] (Q : PathSystem G I) (e : Sym2 V) :
    e ∈ (ofSystem Q).graph.edgeSet ↔ ∃ i, e ∈ (Q.path i).walk.edges :=
  ((ofSystem Q).paths.graph_edges e).trans (Q.reindex_edges (Fintype.equivFin I).symm e)

lemma ofSystem_terminals [Fintype I] (Q : PathSystem G I) (v : V) :
    v ∈ (ofSystem Q).terminals ↔ ∃ i b, Q.endpoint i b = v := by
  rw [(ofSystem Q).mem_terminals]
  constructor
  · rintro ⟨i,b,h⟩; exact ⟨(Fintype.equivFin I).symm i,b,h⟩
  · rintro ⟨i,b,h⟩
    refine ⟨Fintype.equivFin I i,b,?_⟩
    simpa only [ofSystem, PathSystem.reindex, PathSystem.endpoint,
      Equiv.symm_apply_apply] using h

/-- No fake singleton path is used in the empty case. -/
def empty : PhysicalPaths G := ⟨0, ⟨Fin.elim0, fun i => i.elim0⟩⟩
@[simp] lemma empty_terminals : (empty (G := G)).terminals = ∅ := by simp [empty,terminals]
@[simp] lemma empty_graph : (empty (G := G)).graph = ⊥ := by
  ext v w
  constructor
  · rintro ⟨i,_⟩; exact i.elim0
  · intro h; exact h.elim

lemma empty_of_terminals (h : P.terminals = ∅) : P.size = 0 := by
  by_contra hn
  let i : Fin P.size := ⟨0,Nat.pos_of_ne_zero hn⟩
  have hi := (P.mem_terminals (P.paths.path i).first).mpr ⟨i,false,rfl⟩
  simpa only [h,Finset.notMem_empty] using hi
end PhysicalPaths

/-- Map literal paths along an injective graph copy. -/
def mapSystem {R : SimpleGraph W} (C : GraphCopy R G) (P : PathSystem R I) : PathSystem G I where
  path i := {
    first := C.hom (P.path i).first
    last := C.hom (P.path i).last
    walk := (P.path i).walk.map C.hom
    simple := (P.path i).simple.map C.injective
    distinct := fun h => (P.path i).distinct (C.injective h) }
  disjoint := by
    intro i j hij v hi hj
    obtain ⟨a,ha,hav⟩ := List.mem_map.mp (by simpa only [Walk.support_map] using hi)
    obtain ⟨b,hb,hbv⟩ := List.mem_map.mp (by simpa only [Walk.support_map] using hj)
    have he := C.injective (hav.trans hbv.symm)
    exact P.disjoint hij ha (he.symm ▸ hb)

lemma mapSystem_endpoint {R : SimpleGraph W} (C : GraphCopy R G) (P : PathSystem R I)
    (i : I) (b : Bool) : (mapSystem C P).endpoint i b = C.hom (P.endpoint i b) := by
  cases b <;> rfl

lemma mapSystem_support {R : SimpleGraph W} (C : GraphCopy R G) (P : PathSystem R I)
    (i : I) (v : V) : v ∈ ((mapSystem C P).path i).walk.support ↔
      ∃ w ∈ (P.path i).walk.support, C.hom w = v := by
  simp only [mapSystem, Walk.support_map, List.mem_map]

lemma mapSystem_edges {R : SimpleGraph W} (C : GraphCopy R G) (P : PathSystem R I)
    (i : I) (e : Sym2 V) : e ∈ ((mapSystem C P).path i).walk.edges ↔
      ∃ a b, s(a,b) ∈ (P.path i).walk.edges ∧ e = s(C.hom a,C.hom b) := by
  simp only [mapSystem, Walk.edges_map, List.mem_map]
  constructor
  · rintro ⟨e,he,heq⟩
    induction e using Sym2.ind with | _ a b => exact ⟨a,b,he,heq.symm⟩
  · rintro ⟨a,b,he,heq⟩
    exact ⟨s(a,b),he,heq.symm⟩

section Free
variable [Fintype W] [DecidableEq W] {R J : SimpleGraph W}
variable [DecidableRel R.Adj] [DecidableRel J.Adj]
variable (C : GraphCopy R G) {T D : Finset W} {o : FreeOutcome R}
variable (ho : FreeValid (J := J) T D o)

def freePhysicalPaths : PhysicalPaths G := PhysicalPaths.ofSystem (mapSystem C ho.pathSystem)

lemma freePhysicalPaths_terminals : (freePhysicalPaths C ho).terminals = T.image C.hom := by
  ext v
  rw [freePhysicalPaths, PhysicalPaths.ofSystem_terminals]
  constructor
  · rintro ⟨i,b,h⟩
    rw [mapSystem_endpoint] at h
    exact Finset.mem_image.mpr ⟨ho.pathSystem.endpoint i b,
      (ho.pathSystem_endpoints _).mp ⟨i,b,rfl⟩,h⟩
  · intro hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,b,hi⟩ := (ho.pathSystem_endpoints w).mpr hw
    exact ⟨i,b,(mapSystem_endpoint C ho.pathSystem i b).trans (congrArg C.hom hi)⟩

lemma freePhysicalPaths_inside : (freePhysicalPaths C ho).graph.edgeSet ⊆ C.subgraph.edgeSet := by
  intro e he
  obtain ⟨i,hi⟩ := (PhysicalPaths.ofSystem_edges _ e).mp he
  obtain ⟨a,b,hab,rfl⟩ := (mapSystem_edges C ho.pathSystem i e).mp hi
  exact ⟨a,b,(ho.pathSystem.path i).walk.adj_of_mem_edges hab,rfl,rfl⟩

lemma freePhysicalPaths_avoids : ∀ i v,
    v ∈ ((freePhysicalPaths C ho).paths.path i).walk.support → v ∉ D.image C.hom := by
  intro i v hv hd
  obtain ⟨w,hw,hwv⟩ := (mapSystem_support C ho.pathSystem ((Fintype.equivFin o).symm i) v).mp hv
  obtain ⟨d,hd,hdv⟩ := Finset.mem_image.mp hd
  have he := C.injective (hwv.trans hdv.symm)
  exact ho.avoids _ ((Fintype.equivFin o).symm i).property w hw (he.symm ▸ hd)
end Free

/-- Disjoint references allow the per-host finite tables to be physically
united, even though DIFFERENT colors may still collide tentatively. -/
def unionSystem [Fintype H] (P : H → PhysicalPaths G)
    (hdis : ∀ h k, h ≠ k → ∀ i j,
      List.Disjoint ((P h).paths.path i).walk.support ((P k).paths.path j).walk.support) :
    PathSystem G (Σ h, Fin (P h).size) where
  path i := (P i.1).paths.path i.2
  disjoint := by
    rintro ⟨h,i⟩ ⟨k,j⟩ hne
    by_cases he : h = k
    · subst k
      exact (P h).paths.disjoint (fun he => hne (Sigma.ext rfl (heq_of_eq he)))
    · exact hdis h k he i j
end StarWindowExecution
