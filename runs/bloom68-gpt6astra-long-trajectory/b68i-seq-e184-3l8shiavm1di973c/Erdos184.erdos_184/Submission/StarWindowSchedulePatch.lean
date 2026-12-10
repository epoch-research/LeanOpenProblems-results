import Submission.StarWindowScheduleHost
import Submission.StarWindowScheduleClosure
import Submission.StarWindowSweepAssembly

/-! # Actual color replacement and regeneration of its connector path table -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution.Prepared.Configuration
open SimpleGraph StarWindowPreprocess StarWindowLocal StarWindowHost StarWindowRouting StarWindowSweep
open StarWindowCutoff StarWindowColor StarWindowParityColor StarWindowSchedule
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable {C : Candidate G Ω P D gates} (A : Configuration C) (i : C.Hosts) (c : Colors C)

/-- Physical outputs of a supported local draw. No field is a hypothesis of
the construction below; relation and ledgers are proved from actual surgery. -/
structure ColorPatch (o : ClosureOutcome G (C.Ref i)) where
  owned : OwnedColor (paths C c)
  connector : PhysicalPaths G
  terminals : connector.terminals = (terminals C i c).image (copy C i).hom
  edges : ∀ e, e ∈ connector.graph.edgeSet ↔ e ∈ (copy C i).edgeImage o.2
  inside : connector.graph.edgeSet ⊆ (copy C i).subgraph.edgeSet
  avoids : ∀ j v, v ∈ (connector.paths.path j).walk.support → v ∉ (shadows C i c).image (copy C i).hom
  ledger : ∀ e, owned.family.Used e ↔
    ((A.color c).family.Used e ∧ e ∉ (A.old i c).graph.edgeSet) ∨ e ∈ connector.graph.edgeSet
  relation : owned.relation = visit (endpointHosts (paths C c) (home C)) (A.color c).relation i

/-- The empty extracted system means no original endpoint at this host,
not a license to discard untouched shadow-only cycles. -/
lemma no_endpoint_of_empty [IsEmpty (A.OutsideIndex i c)] :
    ∀ j b, endpointHosts (paths C c) (home C) j b ≠ i := by
  intro j b hj
  have ht : (paths C c).endpoint j b ∈ (terminals C i c).image (copy C i).hom := by
    rw [terminal_image C i c,hostTerminals_mem]
    exact ⟨j,Finset.mem_univ _,b,hj,rfl⟩
  obtain ⟨k,_,_⟩ := (A.release_endpoints i c _).mpr ht
  exact isEmptyElim k

lemma old_graph_empty_of_outside_empty [IsEmpty (A.OutsideIndex i c)] : (A.old i c).graph = ⊥ := by
  ext v w
  constructor
  · intro hvw
    obtain ⟨j,hj⟩ := ((A.old i c).paths.graph_edges s(v,w)).mp hvw
    have ht : ((A.old i c).paths.path j).first ∈ (terminals C i c).image (copy C i).hom := by
      rw [← A.connectors.endpoints i c,(A.old i c).mem_terminals]
      exact ⟨j,false,rfl⟩
    obtain ⟨k,_,_⟩ := (A.release_endpoints i c _).mpr ht
    exact isEmptyElim k
  · intro h; exact h.elim

/-- Supported S* outcomes give actual surgery AND an actual next connector
path decomposition. This is not an assumed successful geometric visit. -/
theorem exists_colorPatch (o : ClosureOutcome G (C.Ref i))
    (hv : ClosureValid (J := (⊥ : SimpleGraph (C.Ref i))) (copy C i)
      (A.outsidePaths i c) (visitShadows C i c) o) : Nonempty (A.ColorPatch i c o) := by
  obtain ⟨B,hB,hBE,hBD⟩ := exists_connector_paths (copy C i) (A.outsidePaths i c) (A.visit_outside i c) hv
  have hinside : B.graph.edgeSet ⊆ (copy C i).subgraph.edgeSet := fun e he => hv.reference_edges ((hBE e).mp he)
  have havoid : ∀ j v, v ∈ (B.paths.path j).walk.support → v ∉ (shadows C i c).image (copy C i).hom := by
    by_cases hc : c ∈ active (m C) D.q i
    · simpa only [visitShadows,if_pos hc] using hBD
    · have he := hv.empty (A.outside_empty_of_inactive i c hc)
      intro j v hj
      have hedge := Walk.mk_start_snd_mem_edges (B.paths.path j).not_nil
      have hx := (hBE _).mp ((B.paths.graph_edges _).mpr ⟨j,hedge⟩)
      simp [he,GraphCopy.edgeImage] at hx
  by_cases hn : Nonempty (A.OutsideIndex i c)
  · letI := hn
    have hc : c ∈ active (m C) D.q i := by
      by_contra hc
      exact (A.outside_empty_of_inactive i c hc).false (Classical.choice hn)
    have hv' : ClosureValid (J := (⊥ : SimpleGraph (C.Ref i))) (copy C i)
        (A.outsidePaths i c) (shadows C i c) o := by simpa only [visitShadows,if_pos hc] using hv
    let patch := hv'.connectorCycle
    let next := (A.color c).replaceOwned (A.release i c) patch
      ((terminals C i c).image (copy C i).hom) (A.release_terminal_set i c)
      (A.release_frozen i c) (A.original_not_released i c)
    refine ⟨⟨next,B,hB,hBE,hinside,havoid,?_,?_⟩⟩
    · intro e
      exact ((A.color c).family.replaceWith_edges (A.release i c) patch _
        (A.release_terminal_set i c) (A.release_frozen i c) e).trans
        (or_congr_right (hBE e).symm)
    · exact (A.color c).replaceOwned_relation (A.release i c) patch _
        (A.release_terminal_set i c) (A.release_frozen i c) (A.original_not_released i c)
        (endpointHosts (paths C c) (home C)) i (A.connector_incidence i c)
  · letI : IsEmpty (A.OutsideIndex i c) := not_nonempty_iff.mp hn
    have he := hv.empty inferInstance
    refine ⟨⟨A.color c,B,hB,hBE,hinside,havoid,?_,?_⟩⟩
    · intro e
      rw [hBE e,A.old_graph_empty_of_outside_empty i c,he]
      simp [GraphCopy.edgeImage]
    · exact (VisitGeometry.idle (R := (copy C i).subgraph) (A.no_endpoint_of_empty i c)).execute_relation
end StarWindowExecution.Prepared.Configuration
