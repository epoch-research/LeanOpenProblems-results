import Submission.StarWindowHostConnectors
import Submission.StarWindowLocalComposite

/-!
# HP-compatible physical host replacement

A `ConnectorCycle` is an OUTPUT certificate for an already assembled actual
cycle and its connector edges. `ofHP` constructs it from mandatory paths,
actual helper spokes, and actual closing bridges. There is no theorem here
claiming an unconditional local connector exists. The host operation keeps
all untouched cycles and puts all touched unreleased material on that ONE
cycle, including when the HP state joins several outside paths first.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowLocal
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {G : SimpleGraph V} (P : PathSystem G I) (R : G.Subgraph) (D : Finset V)

/-- A finite geometric OUTPUT of local assembly, never a routing oracle.
`edges` is the exact connector ledger, disjointness of the whole resulting
cycle is encoded by the actual `Walk.IsCycle` proof in `cycle`. -/
structure ConnectorCycle where
  cycle : CycleWalk G
  edges : Set (Sym2 V)
  exact_edges : ∀ e, e ∈ cycle.walk.edges ↔ (∃ i, e ∈ (P.path i).walk.edges) ∨ e ∈ edges
  new_vertices : ∀ e ∈ edges, ∀ v ∈ e, v ∈ R.verts ∧ v ∉ D

namespace ConnectorCycle
variable {P R D}
variable [DecidableEq I] {U : Type*} [Fintype U] [DecidableEq U]
variable (helper : U ↪ V) (hhelper : ∀ u i, helper u ∉ (P.path i).walk.support)
variable (A : (I × Bool) → U → Prop)
variable (spoke : ∀ t u, A t u → G.Adj (P.endpoint t.1 t.2) (helper u))
variable (s : PhysicalPathCover.State P.matching A) {n : ℕ}
variable (order : Fin (n + 1) ≃ s.representatives)
variable (bridges : ClosingBridges
  ((PathSystem.ofHP (P.compositeFamily helper hhelper A spoke) s).reindex order order.injective))

/-- The physical local HP construction now plugs into host surgery without
falsely declaring its helper spokes to be old outside material. -/
def ofHP
    (hbranch : ∀ x, (P.branchEmbedding helper hhelper) x ∈ R.verts ∧
      (P.branchEmbedding helper hhelper) x ∉ D)
    (hbridge : ∀ i v, v ∈ (bridges.walk i).support → v ∈ R.verts ∧ v ∉ D) :
    ConnectorCycle P R D where
  cycle := bridges.cycle
  edges := {e | (∃ t u, t ∈ s.val u ∧
      e = s(P.endpoint t.1 t.2, helper u)) ∨ ∃ i, e ∈ (bridges.walk i).edges}
  exact_edges := by
    intro e
    change e ∈ bridges.cycleWalk.edges ↔ _
    rw [hp_cycle_edges (P.compositeFamily helper hhelper A spoke) s order bridges e,
      P.compositeFamily_edges helper hhelper A spoke e]
    rfl
  new_vertices := by
    intro e he v hv
    rcases he with ⟨t, u, _, rfl⟩ | ⟨i, hi⟩
    · rcases Sym2.mem_iff.mp hv with h | h
      · subst v; exact hbranch (.inl t)
      · subst v; exact hbranch (.inr u)
    · exact hbridge i v ((bridges.walk i).mem_support_of_mem_edges hi hv)

lemma ofHP_reference_edges
    (hbranch : ∀ x, (P.branchEmbedding helper hhelper) x ∈ R.verts ∧
      (P.branchEmbedding helper hhelper) x ∉ D)
    (hbridge : ∀ i v, v ∈ (bridges.walk i).support → v ∈ R.verts ∧ v ∉ D)
    (hspokeR : ∀ t u, A t u → R.Adj (P.endpoint t.1 t.2) (helper u))
    (hbridgeR : ∀ i e, e ∈ (bridges.walk i).edges → e ∈ R.edgeSet) :
    (ofHP helper hhelper A spoke s order bridges hbranch hbridge).edges ⊆ R.edgeSet := by
  rintro e (⟨t, u, ht, rfl⟩ | ⟨i, hi⟩)
  · exact hspokeR t u (s.property.incidence u t ht)
  · exact hbridgeR i e hi
end ConnectorCycle

namespace CycleFamily
variable {P R D} (F : CycleFamily G) {released : Set (Sym2 V)}
variable (Q : F.Release released I) (C : ConnectorCycle Q.paths R D) (T : Finset V)
variable (hT : (Finset.univ.biUnion fun i => (Q.paths.path i).endpoints) = T)
variable (hmask : Q.FrozenMask R T D)

include hT hmask in
lemma connectorCycle_untouched {B : G.Subgraph} (hB : B ∈ F.untouched released) :
    Disjoint C.cycle.walk.toSubgraph.verts B.verts := by
  apply Set.disjoint_left.mpr
  intro v hv hvB
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil C.cycle.simple.not_nil).mp
    (C.cycle.walk.mem_verts_toSubgraph.mp hv)
  rcases (C.exact_edges e).mp he with ⟨i, hi⟩ | hi
  · exact Q.disjoint_untouched i hB ((Q.paths.path i).walk.mem_support_of_mem_edges hi hve) hvB
  · have hc := C.new_vertices e hi v hve
    exact hc.2 (Q.untouched_shadow R T D hT hmask hB hvB hc.1)

/-- One actual-cycle replacement, allowing the local HP stage before closure. -/
def replaceWith : CycleFamily G where
  pieces := F.replaced released C.cycle.walk.toSubgraph
  cycles := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact walk_isCycle_toSubgraph C.cycle.simple
    · exact F.cycles B (F.mem_untouched _ _ |>.mp hB).1
  disjoint := by
    intro B hB B' hB' hne
    rcases Finset.mem_insert.mp hB with rfl | hB <;> rcases Finset.mem_insert.mp hB' with rfl | hB'
    · exact (hne rfl).elim
    · exact F.connectorCycle_untouched Q C T hT hmask hB'
    · exact (F.connectorCycle_untouched Q C T hT hmask hB).symm
    · exact F.disjoint (F.mem_untouched _ _ |>.mp hB).1 (F.mem_untouched _ _ |>.mp hB').1 hne

lemma replaceWith_edges (e : Sym2 V) : (F.replaceWith Q C T hT hmask).Used e ↔
    (F.Used e ∧ e ∉ released) ∨ e ∈ C.edges := by
  apply F.replaced_edges
  intro e
  rw [Walk.mem_edges_toSubgraph, C.exact_edges, Q.exact_edges]

include hT hmask in
lemma connectorCycle_not_untouched : C.cycle.walk.toSubgraph ∉ F.untouched released := by
  intro h
  exact Set.disjoint_left.mp (F.connectorCycle_untouched Q C T hT hmask h)
    C.cycle.walk.start_mem_verts_toSubgraph C.cycle.walk.start_mem_verts_toSubgraph

lemma replaceWith_card : (F.replaceWith Q C T hT hmask).pieces.card =
    F.pieces.card - (F.touched released).card + 1 := by
  change (insert C.cycle.walk.toSubgraph (F.untouched released)).card = _
  rw [Finset.card_insert_of_notMem (F.connectorCycle_not_untouched Q C T hT hmask)]
  have hsplit := Finset.card_filter_add_card_filter_not (s := F.pieces) (F.Touched released)
  change (F.touched released).card + (F.untouched released).card = F.pieces.card at hsplit
  omega
end CycleFamily
end StarWindowHost

namespace StarWindowSweep.OwnedColor
open StarWindowHost
variable {V I J H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype J] [Nonempty J] [Fintype H] [DecidableEq H] {G : SimpleGraph V}
variable {P : PathSystem G I} (A : OwnedColor P) {released : Set (Sym2 V)}
variable (Q : A.family.Release released J) {R : G.Subgraph} {D : Finset V}
variable (C : ConnectorCycle Q.paths R D) (T : Finset V)
variable (hT : (Finset.univ.biUnion fun i => (Q.paths.path i).endpoints) = T)
variable (hmask : Q.FrozenMask R T D)
variable (hmaterial : ∀ i e, e ∈ (P.path i).walk.edges → e ∉ released)

def patchOwner (i : I) : G.Subgraph :=
  if A.family.Touched released (A.owner i) then C.cycle.walk.toSubgraph else A.owner i

include Q in
lemma patch_touched_owner : ∃ i, A.family.Touched released (A.owner i) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have he := Walk.mk_start_snd_mem_edges (Q.paths.path j).not_nil
  obtain ⟨B, hB, _, _⟩ := (Q.exact_edges _).mp ⟨j, he⟩
  obtain ⟨i, hi⟩ := A.onto B (A.family.mem_touched _ _ |>.mp hB).1
  exact ⟨i, hi.symm ▸ (A.family.mem_touched _ _ |>.mp hB).2⟩

/-- Original path ownership survives the HP-compatible geometric replacement. -/
def replaceOwned : OwnedColor P where
  family := A.family.replaceWith Q C T hT hmask
  owner := A.patchOwner Q C
  owner_mem := by
    intro i
    by_cases hi : A.family.Touched released (A.owner i)
    · exact Finset.mem_insert.mpr (Or.inl (if_pos hi))
    · apply Finset.mem_insert.mpr
      exact Or.inr (by
        change (if A.family.Touched released (A.owner i) then _ else _) ∈ _
        rw [if_neg hi]
        exact (A.family.mem_untouched _ _).mpr ⟨A.owner_mem i, hi⟩)
  onto := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · obtain ⟨i, hi⟩ := A.patch_touched_owner Q
      exact ⟨i, if_pos hi⟩
    · obtain ⟨i, hi⟩ := A.onto B (A.family.mem_untouched _ _ |>.mp hB).1
      refine ⟨i, ?_⟩
      change (if A.family.Touched released (A.owner i) then _ else _) = _
      rw [hi, if_neg (A.family.mem_untouched _ _ |>.mp hB).2]
  retains := by
    intro i e he
    change e ∈ (if A.family.Touched released (A.owner i) then C.cycle.walk.toSubgraph else A.owner i).edgeSet
    split_ifs with hi
    · rw [Walk.mem_edges_toSubgraph]
      exact (C.exact_edges e).mpr (Or.inl ((Q.exact_edges e).mpr
        ⟨A.owner i, (A.family.mem_touched _ _).mpr ⟨A.owner_mem i, hi⟩, A.retains i e he, hmaterial i e he⟩))
    · exact A.retains i e he

include hT hmask in
lemma patchOwner_eq (i j : I) : A.patchOwner Q C i = A.patchOwner Q C j ↔
    A.owner i = A.owner j ∨ (A.family.Touched released (A.owner i) ∧ A.family.Touched released (A.owner j)) := by
  have hn := A.family.connectorCycle_not_untouched Q C T hT hmask
  by_cases hi : A.family.Touched released (A.owner i) <;>
    by_cases hj : A.family.Touched released (A.owner j)
  · simp [patchOwner, hi, hj]
  · have he : A.owner i ≠ A.owner j := fun h => hj (h ▸ hi)
    have hc : C.cycle.walk.toSubgraph ≠ A.owner j := fun h =>
      hn (h.symm ▸ (A.family.mem_untouched _ _).mpr ⟨A.owner_mem j, hj⟩)
    simp [patchOwner, hi, hj, he, hc]
  · have he : A.owner i ≠ A.owner j := fun h => hi (h.symm ▸ hj)
    have hc : A.owner i ≠ C.cycle.walk.toSubgraph := fun h =>
      hn (h ▸ (A.family.mem_untouched _ _).mpr ⟨A.owner_mem i, hi⟩)
    simp [patchOwner, hi, hj, he, hc]
  · simp [patchOwner, hi, hj]

/-- All touched classes merge, and NO other classes merge. Connector incidence
is supplied by the already-proved actual-path endpoint theorem. -/
theorem replaceOwned_relation (ends : I → Bool → H) (host : H)
    (hinc : A.ConnectorIncidence (released := released) ends host) :
    (A.replaceOwned Q C T hT hmask hmaterial).relation = visit ends A.relation host := by
  apply Setoid.ext
  intro i j
  change A.patchOwner Q C i = A.patchOwner Q C j ↔ _
  rw [A.patchOwner_eq Q C T hT hmask i j,
    A.touched_owner_iff ends host hinc i, A.touched_owner_iff ends host hinc j]
  rfl

/-- Per-reference edge ownership is unchanged after a different host is
processed, even if those old connector edges lie in current outside paths. -/
theorem replaceOwned_other_reference (E : Set (Sym2 V))
    (hrel : Disjoint released E) (hnew : Disjoint C.edges E) {e : Sym2 V} (he : e ∈ E) :
    (A.replaceOwned Q C T hT hmask hmaterial).family.Used e ↔ A.family.Used e := by
  rw [show (A.replaceOwned Q C T hT hmask hmaterial).family = A.family.replaceWith Q C T hT hmask from rfl,
    CycleFamily.replaceWith_edges]
  have hr : e ∉ released := fun h => Set.disjoint_left.mp hrel h he
  have hk : e ∉ C.edges := fun h => Set.disjoint_left.mp hnew h he
  simp [hr, hk]
end StarWindowSweep.OwnedColor
