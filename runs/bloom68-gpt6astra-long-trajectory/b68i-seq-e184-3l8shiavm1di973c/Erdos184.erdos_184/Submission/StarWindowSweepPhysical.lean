import Submission.StarWindowSweepQuotient
import Submission.StarWindowHostExtraction

/-!
# Physical material ownership through a host merger

The owner table names ACTUAL cycle subgraphs and retains every edge of each
positive original path. It is surjective, so connector-only cycles cannot
inflate the count. The constructed geometric merger induces exactly the
abstract `visit` equivalence, not an unrelated combinatorial partition.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowLocal StarWindowHost
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {V I H : Type*} [Fintype V] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
variable {G : SimpleGraph V} (P : PathSystem G I)

/-- Actual per-original-path ownership of one color's tentative cycles. -/
structure OwnedColor where
  family : CycleFamily G
  owner : I → G.Subgraph
  owner_mem : ∀ i, owner i ∈ family.pieces
  onto : ∀ C ∈ family.pieces, ∃ i, owner i = C
  retains : ∀ i e, e ∈ (P.path i).walk.edges → e ∈ (owner i).edgeSet

namespace OwnedColor
variable {P} (A : OwnedColor P)

def relation : Setoid I := Setoid.ker A.owner

def ownerIndex (i : I) : A.family.pieces := ⟨A.owner i, A.owner_mem i⟩

lemma ownerIndex_onto : Function.Surjective A.ownerIndex := by
  intro C
  obtain ⟨i, hi⟩ := A.onto C.val C.property
  exact ⟨i, Subtype.ext hi⟩

lemma material_used (i : I) {e : Sym2 V} (he : e ∈ (P.path i).walk.edges) : A.family.Used e :=
  ⟨A.owner i, A.owner_mem i, A.retains i e he⟩

/-- A physical cycle owner is unique, rather than a freely chosen quotient label. -/
lemma unique_material_owner (i : I) {C : G.Subgraph} (hC : C ∈ A.family.pieces)
    (h : ∀ e ∈ (P.path i).walk.edges, e ∈ C.edgeSet) : C = A.owner i := by
  let e := s((P.path i).first, (P.path i).walk.snd)
  have he : e ∈ (P.path i).walk.edges := Walk.mk_start_snd_mem_edges (P.path i).not_nil
  exact A.family.edge_owner hC (A.owner_mem i) (h e he) (A.retains i e he)

variable [DecidableEq V] {n : ℕ} {released : Set (Sym2 V)}
variable (Q : A.family.Release released (Fin (n + 1))) (B : ClosingBridges Q.paths)
variable (R : G.Subgraph) (T D : Finset V)
variable (hT : (Finset.univ.biUnion fun i => (Q.paths.path i).endpoints) = T)
variable (hmask : Q.FrozenMask R T D)
variable (hconnector : ∀ i v, v ∈ (B.walk i).support → v ∈ R.verts ∧ v ∉ D)
variable (hmaterial : ∀ i e, e ∈ (P.path i).walk.edges → e ∉ released)

def nextOwner (i : I) : G.Subgraph :=
  if A.family.Touched released (A.owner i) then B.cycleWalk.toSubgraph else A.owner i

include hT hmask hconnector in
lemma new_not_untouched : B.cycleWalk.toSubgraph ∉ A.family.untouched released := by
  intro h
  exact Set.disjoint_left.mp
    (A.family.new_cycle_untouched Q B R T D hT hmask hconnector h)
    B.cycleWalk.start_mem_verts_toSubgraph B.cycleWalk.start_mem_verts_toSubgraph

include Q in
lemma some_touched_owner : ∃ i, A.family.Touched released (A.owner i) := by
  let i : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  have he := Walk.mk_start_snd_mem_edges (Q.paths.path i).not_nil
  obtain ⟨C, hC, _, _⟩ := (Q.exact_edges _).mp ⟨i, he⟩
  obtain ⟨j, hj⟩ := A.onto C (A.family.mem_touched _ _ |>.mp hC).1
  exact ⟨j, hj.symm ▸ (A.family.mem_touched _ _ |>.mp hC).2⟩

/-- Constructed next physical ownership state. All untouched cycles remain
literal objects; all touched material goes to the one new simple cycle. -/
def mergeOwned : OwnedColor P where
  family := A.family.merge Q B R T D hT hmask hconnector
  owner := A.nextOwner Q B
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
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · obtain ⟨i, hi⟩ := A.some_touched_owner Q
      exact ⟨i, if_pos hi⟩
    · obtain ⟨i, hi⟩ := A.onto C (A.family.mem_untouched _ _ |>.mp hC).1
      refine ⟨i, ?_⟩
      change (if A.family.Touched released (A.owner i) then _ else _) = _
      rw [hi, if_neg (A.family.mem_untouched _ _ |>.mp hC).2]
  retains := by
    intro i e he
    change e ∈ (if A.family.Touched released (A.owner i) then B.cycleWalk.toSubgraph else A.owner i).edgeSet
    split_ifs with hi
    · rw [Walk.mem_edges_toSubgraph]
      exact A.family.merge_touched_material Q B
        ((A.family.mem_touched _ _).mpr ⟨A.owner_mem i, hi⟩) (A.retains i e he) (hmaterial i e he)
    · exact A.retains i e he

include hT hmask hconnector in
lemma nextOwner_eq (i j : I) : A.nextOwner Q B i = A.nextOwner Q B j ↔
    A.owner i = A.owner j ∨
      (A.family.Touched released (A.owner i) ∧ A.family.Touched released (A.owner j)) := by
  have hn := A.new_not_untouched Q B R T D hT hmask hconnector
  by_cases hi : A.family.Touched released (A.owner i) <;>
    by_cases hj : A.family.Touched released (A.owner j)
  · simp [nextOwner, hi, hj]
  · have hne : A.owner i ≠ A.owner j := fun h => hj (h ▸ hi)
    have hnew : B.cycleWalk.toSubgraph ≠ A.owner j := by
      intro h
      exact hn (h.symm ▸ (A.family.mem_untouched _ _).mpr ⟨A.owner_mem j, hj⟩)
    simp [nextOwner, hi, hj, hne, hnew]
  · have hne : A.owner i ≠ A.owner j := fun h => hi (h.symm ▸ hj)
    have hnew : A.owner i ≠ B.cycleWalk.toSubgraph := by
      intro h
      exact hn (h ▸ (A.family.mem_untouched _ _).mpr ⟨A.owner_mem i, hi⟩)
    simp [nextOwner, hi, hj, hne, hnew]
  · simp [nextOwner, hi, hj]

variable (ends : I → Bool → H) (host : H)
/-- This incidence certificate is about RELEASED CONNECTORS, never shadows.
It is an explicit geometric premise, not a claim from a matrix tail. -/
def ConnectorIncidence : Prop := ∀ C ∈ A.family.pieces,
  A.family.Touched released C ↔ ∃ i b, A.owner i = C ∧ ends i b = host

lemma touched_owner_iff (hinc : A.ConnectorIncidence (released := released) ends host) (i : I) :
    A.family.Touched released (A.owner i) ↔ ClassTouches ends A.relation host i := by
  rw [hinc (A.owner i) (A.owner_mem i)]
  constructor
  · rintro ⟨j, b, hj, hb⟩; exact ⟨j, hj.symm, b, hb⟩
  · rintro ⟨j, hij, b, hb⟩; exact ⟨j, b, hij.symm, hb⟩

/-- The physical merger realizes EXACTLY the endpoint-host class merger. -/
theorem mergeOwned_relation (hinc : A.ConnectorIncidence (released := released) ends host) :
    (A.mergeOwned Q B R T D hT hmask hconnector hmaterial).relation = visit ends A.relation host := by
  apply Setoid.ext
  intro i j
  change A.nextOwner Q B i = A.nextOwner Q B j ↔ _
  rw [A.nextOwner_eq Q B R T D hT hmask hconnector i j,
    A.touched_owner_iff ends host hinc i, A.touched_owner_iff ends host hinc j]
  rfl

/-- Physical edge ownership in every other reference is unchanged. -/
theorem mergeOwned_other_reference (E : Set (Sym2 V))
    (hrel : released ⊆ R.edgeSet)
    (hnew : ∀ i e, e ∈ (B.walk i).edges → e ∈ R.edgeSet)
    (hdis : Disjoint R.edgeSet E) {e : Sym2 V} (he : e ∈ E) :
    (A.mergeOwned Q B R T D hT hmask hconnector hmaterial).family.Used e ↔ A.family.Used e := by
  change (A.family.merge Q B R T D hT hmask hconnector).Used e ↔ A.family.Used e
  rw [CycleFamily.merge_exact_edges]
  have hr : e ∉ released := fun h => Set.disjoint_left.mp hdis (hrel h) he
  have hn : ¬∃ i, e ∈ (B.walk i).edges := by
    rintro ⟨i, hi⟩
    exact Set.disjoint_left.mp hdis (hnew i e hi) he
  simp [hr, hn]
end OwnedColor

/-- An actual finite sequence of physical states whose transitions were
verified by `mergeOwned_relation` inherits the full host-major invariant. -/
theorem run_relation (ends : I → Bool → H) (hosts : List H)
    (run : Fin (hosts.length + 1) → OwnedColor P)
    (hstep : ∀ i : Fin hosts.length,
      (run i.succ).relation = visit ends (run i.castSucc).relation (hosts.get i)) :
    (run (Fin.last hosts.length)).relation = sweep ends (run 0).relation hosts := by
  induction hosts with
  | nil => rfl
  | cons h hs ih =>
    let tailRun : Fin (hs.length + 1) → OwnedColor P := fun i => run i.succ
    have ht : ∀ i : Fin hs.length, (tailRun i.succ).relation =
        visit ends (tailRun i.castSucc).relation (hs.get i) := by
      intro i
      exact hstep i.succ
    have he := ih tailRun ht
    have hfirst : (run (Fin.succ 0)).relation = visit ends (run 0).relation h := by
      simpa using hstep (0 : Fin (h :: hs).length)
    change (run (Fin.last (h :: hs).length)).relation =
      sweep ends (visit ends (run 0).relation h) hs
    rw [← hfirst]
    exact he

/-- Final cycles are exactly retained quotient components after a complete
verified geometric sweep; no unconditional routing/packing oracle is claimed. -/
theorem run_physical_cycle_count (ends : I → Bool → H) (hosts : List H)
    (run : Fin (hosts.length + 1) → OwnedColor P)
    (hstep : ∀ i : Fin hosts.length,
      (run i.succ).relation = visit ends (run i.castSucc).relation (hosts.get i))
    (hstart : (run 0).relation ≤ endpointSetoid ends) (hall : ∀ h, h ∈ hosts) :
    (run (Fin.last hosts.length)).family.pieces.card = (retainedComponents ends).card := by
  have hr := run_relation P ends hosts run hstep
  rw [sweep_eq_endpointSetoid ends (run 0).relation hosts hstart hall] at hr
  let A := run (Fin.last hosts.length)
  apply physical_cycle_count ends A.family A.ownerIndex A.ownerIndex_onto
  intro i j
  rw [Subtype.ext_iff]
  change A.relation.r i j ↔ _
  rw [show A.relation = endpointSetoid ends from hr]
end StarWindowSweep
