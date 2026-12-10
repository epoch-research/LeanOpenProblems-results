import Submission.StarWindowExecutionPaths
import Submission.StarWindowHostRelease

/-!
# Extract the new connector paths from an actual local cycle

The local law's output is already one physical simple cycle. Removing the
mandatory outside paths from that cycle constructs, rather than assumes,
the next reference path table with exactly the old terminal set.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSchedule
open SimpleGraph StarWindowLocal StarWindowHost StarWindowRouting StarWindowExecution
variable {V W I : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable [Fintype I] [DecidableEq I] {R J : SimpleGraph W}
variable [DecidableRel R.Adj] [DecidableRel J.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (C : GraphCopy R G) (P : PathSystem G I) {T D : Finset W}
variable (O : StarWindowClosureLaw.Outside (T := T) (D := D) C P)
variable {o : ClosureOutcome G W} (ho : ClosureValid (J := J) C P D o)

/-- A singleton physical cycle is a per-color cycle family. -/
def singleCycle (B : G.Subgraph) (hB : PhysicalGraph.IsCycle B.coe) : CycleFamily G where
  pieces := {B}
  cycles := by intro K hK; exact Finset.mem_singleton.mp hK ▸ hB
  disjoint := by
    intro A hA B hB hne
    exact (hne ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm)).elim

include O ho in
/-- Pointwise inverse of local closure: the NEW connector-only edge ledger
is again a family of disjoint positive actual paths. -/
theorem exists_connector_paths : ∃ B : PhysicalPaths G,
    B.terminals = T.image C.hom ∧
    (∀ e, e ∈ B.graph.edgeSet ↔ e ∈ C.edgeImage o.2) ∧
    (∀ j v, v ∈ (B.paths.path j).walk.support → v ∉ D.image C.hom) := by
  by_cases hi : Nonempty I
  · letI := hi
    let F := singleCycle o.1 (ho.cycle hi)
    have hused : ∀ i e, e ∈ (P.path i).walk.edges → F.Used e := by
      intro i e he
      exact ⟨o.1,Finset.mem_singleton_self _,(ho.exact_edges e).mpr (Or.inl ⟨i,he⟩)⟩
    have htouch : F.Touched P.graph.edgeSet o.1 := by
      obtain ⟨i⟩ := hi
      let e := s((P.path i).first,(P.path i).walk.snd)
      have he : e ∈ (P.path i).walk.edges := Walk.mk_start_snd_mem_edges (P.path i).not_nil
      exact ⟨e,(ho.exact_edges e).mpr (Or.inl ⟨i,he⟩),(P.graph_edges e).mpr ⟨i,he⟩⟩
    let B := PhysicalPaths.ofSystem (F.extract P.graph.edgeSet).paths
    have hedges (e : Sym2 V) : e ∈ B.graph.edgeSet ↔ e ∈ C.edgeImage o.2 := by
      rw [PhysicalPaths.ofSystem_edges,(F.extract P.graph.edgeSet).exact_edges]
      constructor
      · rintro ⟨K,hK,he,hn⟩
        have hK' : K = o.1 := Finset.mem_singleton.mp ((F.mem_touched _ _).mp hK).1
        subst K
        rcases (ho.exact_edges e).mp he with ⟨i,hi⟩ | hc
        · exact (hn ((P.graph_edges e).mpr ⟨i,hi⟩)).elim
        · exact hc
      · intro he
        refine ⟨o.1,(F.mem_touched _ _).mpr ⟨Finset.mem_singleton_self _,htouch⟩,
          (ho.exact_edges e).mpr (Or.inr he),?_⟩
        intro hp
        obtain ⟨i,hi⟩ := (P.graph_edges e).mp hp
        exact O.edges_avoid i e hi (ho.reference_edges he)
    refine ⟨B,?_,hedges,?_⟩
    · ext v
      rw [PhysicalPaths.ofSystem_terminals,F.extract_connector_endpoints P hused]
      simpa only [Prod.exists] using (StarWindowClosureLaw.endpoints_complete C P O v).symm
    · intro j v hv hd
      obtain ⟨e,he,hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
        (B.paths.path j).not_nil).mp hv
      have he' := (hedges e).mp ((B.paths.graph_edges e).mpr ⟨j,he⟩)
      obtain ⟨a,b,hab,rfl⟩ := he'
      rcases Sym2.mem_iff.mp hve with hv | hv
      · exact (ho.avoids a b hab).1 ((C.image_mem_iff D a).mp (hv ▸ hd))
      · exact (ho.avoids a b hab).2 ((C.image_mem_iff D b).mp (hv ▸ hd))
  · letI : IsEmpty I := not_nonempty_iff.mp hi
    have ho' := ho.empty inferInstance
    have hT : T.image C.hom = ∅ := by
      rw [← O.terminals]
      simp
    refine ⟨PhysicalPaths.empty,by simp [hT],?_,?_⟩
    · intro e
      rw [PhysicalPaths.empty_graph,ho']
      simp [GraphCopy.edgeImage]
    · intro j; exact j.elim0
end StarWindowSchedule
