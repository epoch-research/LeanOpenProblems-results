import Submission.StarWindowClosureLawOutside

/-!
# The constructed adaptive bridges close all actual mandatory HP chains

The cycle is the literal ordered concatenation from `ClosingBridges`, whose
fields are now proved from the supported joint law, not supplied as input.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowClosureLaw
open SimpleGraph PhysicalGraph StarWindowRouting StarWindowInduced StarWindowLocal PhysicalEdgeExpansion
open PhysicalPathCover StarWindowBridge StarWindowBridgeSchedule
variable {V A I : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable [Fintype I] [DecidableEq I] [Nonempty I]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {G : SimpleGraph A} [DecidableRel G.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable (C : GraphCopy R G) (P : PathSystem G I) (O : Outside (T := T) (D := D) C P)
variable {Q : Reservoirs R J T D d g}
variable (L : HPLaw (k := k) Q (endpointEquiv C P O) P.matching)
variable (h : LocalData R J T D N d gamma g k) (z : L.Realization h)

/-- Actual HP chains, cyclically enumerated without relabeling any vertex. -/
def chains : PathSystem G (Fin ((L.order z.val.1).n + 1)) :=
  (PathSystem.ofHP (composites C P O Q) z.val.1.val.1).reindex
    (L.order z.val.1).order (L.order z.val.1).order.injective

/-- Map the actual current-reference bridge, changing only endpoint proofs. -/
def closingWalk (i : Fin ((L.order z.val.1).n + 1)) :
    G.Walk ((chains C P O L h z).path i).last
      ((chains C P O L h z).path (finRotate _ i)).first :=
  ((L.bridgePath h z i).val.map C.currentHom).copy
    (composite_branch C P O Q (.inl (rightLabel z.val.1.val.1 (L.order z.val.1).order i))).symm
    (composite_branch C P O Q (.inl (leftLabel z.val.1.val.1 (L.order z.val.1).order (finRotate _ i)))).symm

lemma closing_interior (i : Fin ((L.order z.val.1).n + 1)) {v : A}
    (hv : v ∈ PhysicalEdgeExpansion.interior (closingWalk C P O L h z i)) :
    ∃ u ∈ pathInterior (L.bridgePath h z i), C.hom u = v :=
  interior_copy_map C.currentHom (L.bridgePath h z i) _ _ hv

/-- Constructed closing geometry: no actual `ClosingBridges` are assumed. -/
def closingBridges : ClosingBridges (chains C P O L h z) where
  walk := closingWalk C P O L h z
  simple i := by
    rw [closingWalk, Walk.isPath_copy]
    exact (L.bridgePath h z i).property.map C.injective
  length i := by
    simp only [closingWalk, Walk.length_copy, Walk.length_map]
    exact typedPath_length ((L.good h z).paths i i.isLt)
  avoids := by
    intro i j v hv hp
    obtain ⟨u, hu, rfl⟩ := closing_interior C P O L h z i hv
    exact hp_avoids_right C P O Q z.val.1.val.1 ((L.order z.val.1).order j)
      ⟨u, L.bridgePath_bulk h z i hu⟩ hp
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hv hw
    obtain ⟨u, hu, rfl⟩ := closing_interior C P O L h z i hv
    obtain ⟨w, hw, hwu⟩ := closing_interior C P O L h z j hw
    have he : w = u := C.injective hwu
    subst w
    rw [L.bridgePath_interior] at hu hw
    exact Finset.disjoint_left.mp ((L.good h z).disjoint hij) hu hw

lemma closingWalk_edges (i : Fin ((L.order z.val.1).n + 1)) (edge : Sym2 A) :
    edge ∈ (closingWalk C P O L h z i).edges ↔
      ∃ a b, s(a,b) ∈ alphabetEdges (R \ J) (z.val.2 i) ∧ edge = s(C.hom a, C.hom b) := by
  rw [closingWalk, Walk.edges_copy, Walk.edges_map, L.bridgePath_edges, List.mem_map]
  constructor
  · rintro ⟨e, he, hf⟩
    induction e using Sym2.ind with | _ a b => exact ⟨a,b,he,hf.symm⟩
  · rintro ⟨a,b,he,hf⟩
    exact ⟨s(a,b),he,hf.symm⟩

/-- Exact retention of EVERY mandatory path, all selected HP spokes, and all
actual closing edges. The cycle contains no fake token/holding edge. -/
theorem cycle_edges (edge : Sym2 A) :
    edge ∈ (closingBridges C P O L h z).cycleWalk.edges ↔
      (∃ i, edge ∈ (P.path i).walk.edges) ∨
        ∃ a b, (L.connectorGraph z.val).Adj a b ∧ edge = s(C.hom a, C.hom b) := by
  rw [hp_cycle_edges (composites C P O Q) z.val.1.val.1 (L.order z.val.1).order
    (closingBridges C P O L h z), composite_edges]
  constructor
  · rintro (hold | ⟨t,u,ht,he⟩ | ⟨i,hi⟩)
    · exact Or.inl hold
    · rw [composite_branch, composite_branch] at he
      exact Or.inr ⟨endpointEquiv C P O t, u,
        Or.inl ⟨t,u,ht,rfl⟩, he⟩
    · obtain ⟨a,b,hab,he⟩ := (closingWalk_edges C P O L h z i edge).mp hi
      exact Or.inr ⟨a,b,Or.inr ⟨i,hab⟩,he⟩
  · rintro (hold | ⟨a,b,he,hab⟩)
    · exact Or.inl hold
    · rcases he with ⟨t,u,ht,htu⟩ | ⟨i,hi⟩
      · apply Or.inr
        apply Or.inl
        refine ⟨t,u,ht,?_⟩
        rw [composite_branch, composite_branch]
        exact hab.trans (congrArg (Sym2.map C.hom) htu)
      · exact Or.inr (Or.inr ⟨i, (closingWalk_edges C P O L h z i edge).mpr ⟨a,b,hi,hab⟩⟩)

/-- Fixed finite ambient-subgraph outcome, with its exact reference connector graph. -/
def outcome : ClosureOutcome G V :=
  ⟨(closingBridges C P O L h z).cycleWalk.toSubgraph, L.connectorGraph z.val⟩

/-- Every realized outcome is an ACTUAL vertex-simple cycle and satisfies
all ledger, degree, unused-edge and whole-frozen-shadow requirements. -/
theorem outcome_valid : ClosureValid (J := J) C P D (outcome C P O L h z) where
  cycle := fun _ => walk_isCycle_toSubgraph (closingBridges C P O L h z).cycleWalk_isCycle
  empty := fun hi => (hi.false (Classical.choice (inferInstance : Nonempty I))).elim
  exact_edges := by
    intro edge
    rw [show (outcome C P O L h z).1 = (closingBridges C P O L h z).cycleWalk.toSubgraph from rfl,
      Walk.mem_edges_toSubgraph]
    exact cycle_edges C P O L h z edge
  unused := L.connectorGraph_le z.val
  avoids := fun a b he => L.connector_avoids h z he
  degree := L.connector_degree h z

/-- Full literal support retention follows as well as edge retention. -/
theorem retains_support (i : I) {v : A} (hv : v ∈ (P.path i).walk.support) :
    v ∈ (outcome C P O L h z).1.verts := by
  obtain ⟨edge, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (P.path i).not_nil).mp hv
  exact Subgraph.mem_verts_of_mem_edge
    ((outcome_valid C P O L h z).exact_edges edge |>.mpr (Or.inl ⟨i,he⟩)) hve

end StarWindowClosureLaw
