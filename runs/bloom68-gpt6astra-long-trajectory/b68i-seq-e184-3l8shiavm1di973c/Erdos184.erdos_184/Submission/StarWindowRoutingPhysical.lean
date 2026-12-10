import Submission.StarWindowRoutingMarginals
import Submission.StarWindowHostConnectors
import Submission.StarWindowHostPathDegree

/-!
# Token-free physical connectors of every realized joint outcome

The connector graph is literally the edge union of the old FREE construction,
now fed by the CONSTRUCTED adaptive bridge history. Its maximum degree two,
endpoint set, and full frozen-shadow avoidance are conclusions.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
set_option maxHeartbeats 0
open scoped BigOperators Classical
noncomputable section
namespace StarWindowRouting
open SimpleGraph StarWindowInduced StarWindowLocal PhysicalEdgeExpansion
open PhysicalPathCover PhysicalPathCover.Mixed FiniteLaw StarWindowBridgeSchedule
open StarWindowBridge StarWindowFiniteKernel
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
variable {R J : SimpleGraph V} [DecidableRel R.Adj] [DecidableRel J.Adj]
variable {T D : Finset V} {N d gamma g : ℝ} {k : ℕ}
variable {Q : Reservoirs R J T D d g} {e : E ≃ Vertex T} {M : Matching E}
namespace HPLaw
variable (L : HPLaw (k := k) Q e M) (h : LocalData R J T D N d gamma g k)
variable (z : L.Realization h)

/-- A supported alphabet path with its actual exposed endpoints restored. -/
def bridgePath (i : Fin ((L.order z.val.1).n + 1)) :
    (R \ J).Path (Q.branch e (.inl (rightLabel z.val.1.val.1 (L.order z.val.1).order i)))
      (Q.branch e (.inl (leftLabel z.val.1.val.1 (L.order z.val.1).order (finRotate _ i)))) :=
  typedPath ((L.good h z).paths i i.isLt)

lemma bridgePath_edges (i : Fin ((L.order z.val.1).n + 1)) :
    (L.bridgePath h z i).val.edges = alphabetEdges (R \ J) (z.val.2 i) :=
  typedPath_edges ((L.good h z).paths i i.isLt)
lemma bridgePath_interior (i : Fin ((L.order z.val.1).n + 1)) :
    pathInterior (L.bridgePath h z i) = alphabetInterior (R \ J) (z.val.2 i) :=
  typedPath_interior ((L.good h z).paths i i.isLt)
lemma bridgePath_bulk (i : Fin ((L.order z.val.1).n + 1)) {v : V}
    (hv : v ∈ pathInterior (L.bridgePath h z i)) : v ∈ Q.right := by
  rw [L.bridgePath_interior] at hv
  exact ((L.good h z).paths i i.isLt).interior v hv

/-- All the geometric bridge fields are derived from the adaptive law. -/
def freeBridges : FreeBridges (G := R \ J) z.val.1.val.1 (Q.branch e) (L.order z.val.1).order where
  walk i := (L.bridgePath h z i).val
  simple i := (L.bridgePath h z i).property
  length i := typedPath_length ((L.good h z).paths i i.isLt)
  avoids i x hx := Q.branch_avoids_bulk e x (L.bridgePath_bulk h z i
    ((bridge_interior_iff (L.bridgePath h z i) _).mpr hx))
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hv hw
    have hv' := (bridge_interior_iff (L.bridgePath h z i) v).mpr hv
    have hw' := (bridge_interior_iff (L.bridgePath h z j) v).mpr hw
    rw [L.bridgePath_interior] at hv' hw'
    exact Finset.disjoint_left.mp ((L.good h z).disjoint hij) hv' hw'

abbrev PathIndex := z.val.1.val.1.used ⊕ Fin ((L.order z.val.1).n + 1)

/-- Actual positive disjoint reference-current paths. Abstract tokens are gone. -/
def paths : PathSystem (R \ J) (L.PathIndex h z) :=
  freeSystem z.val.1.val.1 (Q.branch e) (L.order z.val.1).order (Q.branch_spoke e) (L.freeBridges h z)

lemma paths_edges (a b : V) :
    (∃ i, s(a,b) ∈ ((L.paths h z).path i).walk.edges) ↔ L.newEdge z.val a b := by
  rw [paths, free_edges]
  change (hpEdge (Q := Q) (e := e) z.val.1.val.1 a b ∨
    ∃ i, s(a,b) ∈ (L.bridgePath h z i).val.edges) ↔ _
  simp only [L.bridgePath_edges, newEdge, ever]

lemma paths_graph : (L.paths h z).graph = L.connectorGraph z.val := by
  ext a b
  exact ((L.paths h z).graph_edges s(a,b)).trans (L.paths_edges h z a b)

lemma paths_endpoints (v : V) : (∃ i b, (L.paths h z).endpoint i b = v) ↔ v ∈ T := by
  rw [paths, free_endpoints_iff]
  change (∃ t : E, (e t).val = v) ↔ v ∈ T
  constructor
  · rintro ⟨t, rfl⟩; exact (e t).property
  · intro hv
    exact ⟨e.symm ⟨v,hv⟩, congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)⟩

lemma paths_avoid (i : L.PathIndex h z) {v : V}
    (hv : v ∈ ((L.paths h z).path i).walk.support) : v ∉ D := by
  apply free_avoids z.val.1.val.1 (Q.branch e) (L.order z.val.1).order (Q.branch_spoke e)
    (L.freeBridges h z) (D : Set V) (Q.branch_avoids e h) ?_ i hv
  intro j
  apply Set.disjoint_left.mpr
  intro v hv hvD
  exact (Q.right_out (L.bridgePath_bulk h z j
    ((bridge_interior_iff (L.bridgePath h z j) v).mpr hv))).2 hvD

/-- Whole connector degree bound, derived from actual disjoint positive paths. -/
theorem connector_degree (v : V) : (L.connectorGraph z.val).degree v ≤ 2 := by
  rw [← L.paths_graph h z]
  exact (L.paths h z).degree_le_two v

/-- The entire frozen D is avoided, not only the touched mandatory interiors. -/
theorem connector_avoids {a b : V} (he : (L.connectorGraph z.val).Adj a b) : a ∉ D ∧ b ∉ D := by
  obtain ⟨i, hi⟩ := (L.paths_edges h z a b).mpr he
  exact ⟨L.paths_avoid h z i (((L.paths h z).path i).walk.fst_mem_support_of_mem_edges hi),
    L.paths_avoid h z i (((L.paths h z).path i).walk.snd_mem_support_of_mem_edges hi)⟩

end HPLaw
end StarWindowRouting
