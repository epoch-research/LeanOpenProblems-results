import Submission.StarWindowExecutionInitialization
import Submission.StarWindowHostRelease

/-!
# Release the actual active-reference connectors of an owned configuration

The residual path system is extracted from touched cycles. Full-color masks
cover every unreleased reference vertex, including untouched shadow cycles.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution.Prepared.Configuration
open SimpleGraph StarWindowLocal StarWindowHost StarWindowRouting StarWindowSweep
open StarWindowPreprocess StarWindowCutoff StarWindowParityColor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable {C : Candidate G Ω P D gates} (A : Configuration C)

abbrev old (i : C.Hosts) (c : Colors C) := A.connectors.table i c
abbrev OutsideIndex (i : C.Hosts) (c : Colors C) := PositiveComponent ((A.color c).family.residual (A.old i c).graph.edgeSet)
def release (i : C.Hosts) (c : Colors C) := (A.color c).family.extract (A.old i c).graph.edgeSet
def outsidePaths (i : C.Hosts) (c : Colors C) : PathSystem G (A.OutsideIndex i c) := (A.release i c).paths

lemma old_used (i : C.Hosts) (c : Colors C) (j : Fin (A.old i c).size) (e : Sym2 V)
    (he : e ∈ ((A.old i c).paths.path j).walk.edges) : (A.color c).family.Used e :=
  (A.exact_edges c e).mpr (Or.inr ⟨i,((A.old i c).paths.graph_edges e).mpr ⟨j,he⟩⟩)

lemma original_not_released (i : C.Hosts) (c : Colors C) (j : ColorIndex C c) (e : Sym2 V)
    (he : e ∈ ((paths C c).path j).walk.edges) : e ∉ (A.old i c).graph.edgeSet :=
  fun hc => mandatory_avoids C i c j e he (A.connectors.inside i c hc)

lemma old_exhausts (i : C.Hosts) (c : Colors C) (B : G.Subgraph)
    (hB : B ∈ (A.color c).family.pieces) (e : Sym2 V) (he : e ∈ B.edgeSet)
    (hr : e ∈ (copy C i).subgraph.edgeSet) : e ∈ (A.old i c).graph.edgeSet := by
  rcases (A.exact_edges c e).mp ⟨B,hB,he⟩ with hm | ⟨k,hk⟩
  · obtain ⟨j,hj⟩ := ((paths C c).graph_edges e).mp hm
    exact (mandatory_avoids C i c j e hj hr).elim
  · by_cases hki : k = i
    · exact hki ▸ hk
    · induction e using Sym2.ind with | _ v w =>
        exact (Set.disjoint_left.mp (copies_disjoint C hki)
          ((copy C k).subgraph.edge_vert (A.connectors.inside k c hk))
          ((copy C i).subgraph.edge_vert hr)).elim

lemma release_endpoints (i : C.Hosts) (c : Colors C) (v : V) :
    (∃ j b, (A.outsidePaths i c).endpoint j b = v) ↔
      v ∈ (terminals C i c).image (copy C i).hom := by
  change (∃ j b, ((A.color c).family.extract (A.old i c).graph.edgeSet).paths.endpoint j b = v) ↔ _
  rw [(A.color c).family.extract_connector_endpoints (A.old i c).paths (A.old_used i c),
    ← (A.old i c).mem_terminals,A.connectors.endpoints]

lemma release_terminal_set (i : C.Hosts) (c : Colors C) :
    (Finset.univ.biUnion fun j => ((A.outsidePaths i c).path j).endpoints) =
      (terminals C i c).image (copy C i).hom := by
  ext v
  rw [← A.release_endpoints i c v]
  constructor
  · rintro hv
    obtain ⟨j,_,hv⟩ := Finset.mem_biUnion.mp hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · exact ⟨j,false,hv.symm⟩
    · exact ⟨j,true,(Finset.mem_singleton.mp hv).symm⟩
  · rintro ⟨j,b,hj⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_univ _,?_⟩
    cases b
    · exact Finset.mem_insert.mpr (Or.inl hj.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hj.symm))

lemma release_frozen (i : C.Hosts) (c : Colors C) :
    (A.release i c).FrozenMask (copy C i).subgraph
      ((terminals C i c).image (copy C i).hom) ((shadows C i c).image (copy C i).hom) := by
  intro B hB e he hnot v hve hvr
  rcases (A.exact_edges c e).mp ⟨B,hB,he⟩ with hm | ⟨k,hk⟩
  · obtain ⟨j,hj⟩ := ((paths C c).graph_edges e).mp hm
    obtain ⟨w,rfl⟩ := (copy_verts C i v).mp hvr
    have hv := ((paths C c).path j).walk.mem_support_of_mem_edges hj hve
    rcases Finset.mem_union.mp (mandatory_mask C i c j w hv) with ht | hd
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w,ht,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,hd,rfl⟩)
  · by_cases hki : k = i
    · exact (hnot (hki ▸ hk)).elim
    · exact (Set.disjoint_left.mp (copies_disjoint C hki)
        (Subgraph.mem_verts_of_mem_edge (A.connectors.inside k c hk) hve) hvr).elim

lemma release_outside (i : C.Hosts) (c : Colors C)
    (hc : c ∈ StarWindowColor.active (m C) D.q i) :
    StarWindowClosureLaw.Outside (T := terminals C i c) (D := shadows C i c)
      (copy C i) (A.outsidePaths i c) where
  terminals := A.release_terminal_set i c
  terminal_reference := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
    exact (copy C i).mem_subgraph w
  terminal_shadow_disjoint := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    obtain ⟨x,hx,hxv⟩ := Finset.mem_image.mp hv
    obtain ⟨y,hy,hyv⟩ := Finset.mem_image.mp hd
    have he := (copy C i).injective (hxv.trans hyv.symm)
    exact Finset.disjoint_left.mp (diet C i c hc).disjoint hx (he.symm ▸ hy)
  edges_avoid := (A.release i c).avoids_active _ (A.old_exhausts i c)
  interiors_masked := (A.release i c).interiors_masked _ _ _
    (A.release_terminal_set i c) (A.release_frozen i c)

/-- An inactive private color has no extracted path. Its untouched shadow
cycles remain literally owned and need not satisfy an active local diet. -/
lemma outside_empty_of_inactive (i : C.Hosts) (c : Colors C)
    (hc : c ∉ StarWindowColor.active (m C) D.q i) : IsEmpty (A.OutsideIndex i c) := by
  refine ⟨fun j => ?_⟩
  have ht := (A.release_endpoints i c ((A.outsidePaths i c).path j).first).mp ⟨j,false,rfl⟩
  rw [inactive_no_endpoints C i c hc,Finset.image_empty] at ht
  exact Finset.notMem_empty _ ht

/-- Touched incidence is computed from released EDGE paths, never shadows. -/
lemma connector_incidence (i : C.Hosts) (c : Colors C) :
    (A.color c).ConnectorIncidence (released := (A.old i c).graph.edgeSet)
      (endpointHosts (paths C c) (home C)) i := by
  have he : (A.old i c).graph.edgeSet = {e | ∃ j, e ∈ ((A.old i c).paths.path j).walk.edges} := by
    ext e; exact (A.old i c).paths.graph_edges e
  rw [he]
  apply (A.color c).connectorIncidence_of_paths _ i (A.old i c).paths (A.old_used i c)
  intro v
  rw [← (A.old i c).mem_terminals,A.connectors.endpoints,terminal_image C i c,hostTerminals_mem]
  simp only [Finset.mem_univ,true_and,endpointHosts]
  aesop
end StarWindowExecution.Prepared.Configuration
