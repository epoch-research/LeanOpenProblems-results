import Submission.StarWindowExecutionCandidate
import Submission.StarWindowHostLabels

/-!
# Actual FREE initialization of every retained color

The table of connector paths is selected from positive outcomes of the
proved FREE laws. Different references are vertex-disjoint. Different colors
are deliberately allowed to reuse reference edges at this tentative stage.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 0
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowExecution.Prepared
open SimpleGraph StarWindow StarWindowPreprocess StarWindowLocal StarWindowHost
open StarWindowRouting StarWindowSweep StarWindowCutoff StarWindowParityColor
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {Ω P : Finset V} {D : ScaleData} {gates : Gates D}
variable (C : Candidate G Ω P D gates)

lemma home_mem_reference (i : C.Hosts) {v : V} (hv : v ∈ (copy C i).subgraph.verts) : home C v = i := by
  obtain ⟨w,rfl⟩ := (copy_verts C i v).mp hv
  exact home_reference C i w

/-- This is a physical path table, not an assumed initialized cycle family. -/
structure ConnectorTable where
  table : C.Hosts → Colors C → PhysicalPaths G
  endpoints : ∀ i c, (table i c).terminals = (terminals C i c).image (copy C i).hom
  inside : ∀ i c, (table i c).graph.edgeSet ⊆ (copy C i).subgraph.edgeSet
  avoids : ∀ i c j v, v ∈ ((table i c).paths.path j).walk.support →
    v ∉ (shadows C i c).image (copy C i).hom

/-- All actual FREE inputs, including terminal evenness, have been supplied
from the original candidate. No supplied law or physical matching is used. -/
theorem exists_connectorTable (hN : Ω.card = D.N) : Nonempty (ConnectorTable C) := by
  have hex (i : C.Hosts) (c : Colors C) : ∃ B : PhysicalPaths G,
      B.terminals = (terminals C i c).image (copy C i).hom ∧
      B.graph.edgeSet ⊆ (copy C i).subgraph.edgeSet ∧
      ∀ j v, v ∈ (B.paths.path j).walk.support → v ∉ (shadows C i c).image (copy C i).hom := by
    by_cases hc : c ∈ StarWindowColor.active (m C) D.q i
    · letI : DecidableRel (⊥ : SimpleGraph (C.Ref i)).Adj := fun _ _ => Classical.propDecidable _
      have hJ : ∀ f, energy (⊥ : SimpleGraph (C.Ref i)) f ≤ (1/8 : ℝ) * energy (C.R i) f := by
        intro f
        have he : energy (⊥ : SimpleGraph (C.Ref i)) f = 0 := by simp [energy,starEnergy,edgeEnergy]
        rw [he]
        exact mul_nonneg (by norm_num) (energy_nonneg _ f)
      let L := StarWindowFreeLaw.freeLaw (localData C hN i c hc ⊥ hJ) (terminals_even C i c)
      obtain ⟨o,ho⟩ := L.law.exists_pos
      let hv := L.supported o ho
      exact ⟨freePhysicalPaths (copy C i) hv,freePhysicalPaths_terminals _ _,
        freePhysicalPaths_inside _ _,freePhysicalPaths_avoids _ _⟩
    · refine ⟨PhysicalPaths.empty,?_,?_,?_⟩
      · rw [PhysicalPaths.empty_terminals,inactive_no_endpoints C i c hc,Finset.image_empty]
      · rw [PhysicalPaths.empty_graph,SimpleGraph.edgeSet_bot]
        exact Set.empty_subset _
      · intro j; exact j.elim0
  choose B hend hinside havoid using hex
  exact ⟨⟨B,hend,hinside,havoid⟩⟩

namespace ConnectorTable
variable {C} (B : ConnectorTable C)

lemma support_reference (i : C.Hosts) (c : Colors C) (j : Fin (B.table i c).size)
    {v : V} (hv : v ∈ ((B.table i c).paths.path j).walk.support) : v ∈ (copy C i).subgraph.verts := by
  obtain ⟨e,he,hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    ((B.table i c).paths.path j).not_nil).mp hv
  exact Subgraph.mem_verts_of_mem_edge (B.inside i c (((B.table i c).paths.graph_edges e).mpr ⟨j,he⟩)) hve

lemma cross_host_disjoint (c : Colors C) (i k : C.Hosts) (hik : i ≠ k)
    (j : Fin (B.table i c).size) (l : Fin (B.table k c).size) :
    List.Disjoint ((B.table i c).paths.path j).walk.support ((B.table k c).paths.path l).walk.support := by
  intro v hv hw
  exact Set.disjoint_left.mp (copies_disjoint C hik) (B.support_reference i c j hv) (B.support_reference k c l hw)

/-- The real connector union for ONE color; no disjointness between colors. -/
def unionPaths (c : Colors C) : PathSystem G (Σ i, Fin (B.table i c).size) :=
  unionSystem (fun i => B.table i c) (B.cross_host_disjoint c)

lemma union_edges (c : Colors C) (e : Sym2 V) :
    e ∈ (B.unionPaths c).graph.edgeSet ↔ ∃ i, e ∈ (B.table i c).graph.edgeSet := by
  rw [(B.unionPaths c).graph_edges]
  constructor
  · rintro ⟨⟨i,j⟩,he⟩
    exact ⟨i,((B.table i c).paths.graph_edges e).mpr ⟨j,he⟩⟩
  · rintro ⟨i,he⟩
    obtain ⟨j,hj⟩ := ((B.table i c).paths.graph_edges e).mp he
    exact ⟨⟨i,j⟩,hj⟩

lemma union_endpoints (c : Colors C) : SameEndpoints (paths C c) (B.unionPaths c) := by
  intro v
  constructor
  · rintro ⟨j,b,hj⟩
    let i := home C v
    have ht : v ∈ (terminals C i c).image (copy C i).hom := by
      rw [terminal_image C i c,hostTerminals_mem]
      exact ⟨j,Finset.mem_univ _,b,by rw [hj],hj⟩
    rw [← B.endpoints i c,(B.table i c).mem_terminals] at ht
    obtain ⟨k,d,hk⟩ := ht
    exact ⟨⟨i,k⟩,d,hk⟩
  · rintro ⟨⟨i,j⟩,b,hj⟩
    have ht : v ∈ (B.table i c).terminals := (PhysicalPaths.mem_terminals _ v).mpr ⟨j,b,hj⟩
    rw [B.endpoints i c] at ht
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp ht
    obtain ⟨k,d,hk⟩ := (terminal_mem C i c w).mp hw
    exact ⟨k,d,hk.trans hwv⟩

lemma union_intersections (c : Colors C) : OnlyEndpointIntersections (paths C c) (B.unionPaths c) := by
  rintro j ⟨i,k⟩ v hv hw
  obtain ⟨w,rfl⟩ := (copy_verts C i v).mp (B.support_reference i c k hw)
  have hm := mandatory_mask C i c j w hv
  rcases Finset.mem_union.mp hm with ht | hd
  · obtain ⟨l,b,hl⟩ := (terminal_mem C i c w).mp ht
    have hlj : l = j := by
      by_contra hne
      exact (paths C c).disjoint hne ((paths C c).endpoint_mem l b) (hl.symm ▸ hv)
    exact ⟨b,hlj ▸ hl⟩
  · exact (B.avoids i c k w.val.val hw (Finset.mem_image.mpr ⟨w,hd,rfl⟩)).elim

lemma union_avoids (c : Colors C) : Disjoint (paths C c).graph.edgeSet (B.unionPaths c).graph.edgeSet := by
  apply Set.disjoint_left.mpr
  intro e he hc
  obtain ⟨j,hj⟩ := ((paths C c).graph_edges e).mp he
  obtain ⟨i,hi⟩ := (B.union_edges c e).mp hc
  exact mandatory_avoids C i c j e hj (B.inside i c hi)

lemma union_same_host (c : Colors C) (j : Σ i, Fin (B.table i c).size) :
    home C ((B.unionPaths c).path j).first = home C ((B.unionPaths c).path j).last := by
  exact (home_mem_reference C j.1 (B.support_reference j.1 c j.2
    ((B.table j.1 c).paths.path j.2).walk.start_mem_support)).trans
    (home_mem_reference C j.1 (B.support_reference j.1 c j.2
      ((B.table j.1 c).paths.path j.2).walk.end_mem_support)).symm
end ConnectorTable

/-- Actual tentative cycles and their full physical edge ledger. This type
allows cross-color reference-edge collisions before a host is finalized. -/
structure Configuration where
  connectors : ConnectorTable C
  color : ∀ c : Colors C, OwnedColor (paths C c)
  exact_edges : ∀ c e, (color c).family.Used e ↔
    e ∈ (paths C c).graph.edgeSet ∨ ∃ i, e ∈ (connectors.table i c).graph.edgeSet

/-- Constructed OWNED cycles from actual token-free FREE outcomes at every
host/color. No ambient deletion is performed at the planning stage. -/
theorem exists_initialized_configuration (hN : Ω.card = D.N) :
    ∃ A : Configuration C, ∀ c, (A.color c).relation ≤ endpointSetoid (endpointHosts (paths C c) (home C)) := by
  obtain ⟨B⟩ := exists_connectorTable C hN
  have hex (c : Colors C) := exists_initialized_owned (paths C c) (B.unionPaths c)
    (B.union_endpoints c) (B.union_intersections c) (B.union_avoids c)
  choose A hA using hex
  refine ⟨⟨B,A,fun c e => (hA c e).trans (or_congr_right (B.union_edges c e))⟩,?_⟩
  intro c
  exact initialized_no_cross (paths C c) (B.unionPaths c) (home C) (A c) (hA c)
    (B.union_endpoints c) (B.union_intersections c) (B.union_same_host c)
end StarWindowExecution.Prepared
