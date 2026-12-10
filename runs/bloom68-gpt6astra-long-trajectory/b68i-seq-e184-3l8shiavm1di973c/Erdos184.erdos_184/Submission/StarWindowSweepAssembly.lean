import Submission.StarWindowHostReplacement
import Submission.StarWindowHostRelease

/-!
# Deterministic host-major assembly from explicit geometric visit tables

No target state, merger relation, quotient count, or packing conclusion is a
field of the input. An active table contains the OLD actual connector paths,
the frozen ENTIRE-color shadow mask, actual HP helpers/spokes/state, and
actual taboo-respecting closing bridges. The physical next state and exact
host class merger are constructed. A finite table of such visits constructs
the final state. Existence of this table from original scale hypotheses is
NOT claimed: the probabilistic local S* integration must still supply it.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph PhysicalPathCover SelectiveScaffold StarWindowLocal StarWindowHost
open scoped BigOperators Classical
noncomputable section
namespace StarWindowSweep
variable {V I H : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable [Fintype H] [DecidableEq H] {G : SimpleGraph V} {P : PathSystem G I}

abbrev OutsideIndex (A : OwnedColor P) {m : ℕ} (old : PathSystem G (Fin m)) :=
  PositiveComponent (A.family.residual old.graph.edgeSet)

def outsidePaths (A : OwnedColor P) {m : ℕ} (old : PathSystem G (Fin m)) :
    PathSystem G (OutsideIndex A old) := (A.family.extract old.graph.edgeSet).paths

def outsideTerminals (A : OwnedColor P) {m : ℕ} (old : PathSystem G (Fin m)) : Finset V :=
  Finset.univ.biUnion fun i => ((outsidePaths A old).path i).endpoints

/-- An explicit already-geometric active visit. In particular, `closing` is
a table of ACTUAL ambient paths, not an existence/mixing oracle. The frozen
mask controls the ENTIRE color's unreleased edges, including untouched cycles. -/
structure ActiveGeometry (ends : I → Bool → H) (host : H) (R : G.Subgraph) (A : OwnedColor P) where
  oldCount : ℕ
  old : PathSystem G (Fin oldCount)
  old_used : ∀ i e, e ∈ (old.path i).walk.edges → A.family.Used e
  old_endpoints : ∀ v, (∃ i b, old.endpoint i b = v) ↔
    ∃ i b, P.endpoint i b = v ∧ ends i b = host
  old_inside : ∀ i e, e ∈ (old.path i).walk.edges → e ∈ R.edgeSet
  old_exhausts : ∀ C ∈ A.family.pieces, ∀ e ∈ C.edgeSet, e ∈ R.edgeSet → e ∈ old.graph.edgeSet
  active : ∃ i b, ends i b = host
  original_not_released : ∀ i e, e ∈ (P.path i).walk.edges → e ∉ old.graph.edgeSet
  shadow : Finset V
  frozen : (A.family.extract old.graph.edgeSet).FrozenMask R (outsideTerminals A old) shadow
  helperCount : ℕ
  helper : Fin helperCount ↪ V
  helper_avoids : ∀ u i, helper u ∉ ((outsidePaths A old).path i).walk.support
  incidence : (OutsideIndex A old × Bool) → Fin helperCount → Prop
  spoke : ∀ t u, incidence t u → R.Adj ((outsidePaths A old).endpoint t.1 t.2) (helper u)
  hp : State (outsidePaths A old).matching incidence
  chains : ℕ
  order : Fin (chains + 1) ≃ hp.representatives
  closing : ClosingBridges ((PathSystem.ofHP
    ((outsidePaths A old).compositeFamily helper helper_avoids incidence
      (fun t u ht => R.adj_sub (spoke t u ht))) hp).reindex order order.injective)
  branch_mask : ∀ x, ((outsidePaths A old).branchEmbedding helper helper_avoids) x ∈ R.verts ∧
    ((outsidePaths A old).branchEmbedding helper helper_avoids) x ∉ shadow
  closing_mask : ∀ i v, v ∈ (closing.walk i).support → v ∈ R.verts ∧ v ∉ shadow
  closing_inside : ∀ i e, e ∈ (closing.walk i).edges → e ∈ R.edgeSet

namespace ActiveGeometry
variable {ends : I → Bool → H} {host : H} {R : G.Subgraph} {A : OwnedColor P}
variable (L : ActiveGeometry ends host R A)

/-- Touched is derived from released connector EDGES, not a shadow test. -/
lemma connector_incidence : A.ConnectorIncidence (released := L.old.graph.edgeSet) ends host := by
  have h := A.connectorIncidence_of_paths ends host L.old L.old_used L.old_endpoints
  have he : L.old.graph.edgeSet = {e | ∃ j, e ∈ (L.old.path j).walk.edges} := by
    ext e; exact L.old.graph_edges e
  rwa [he]

lemma outside_nonempty : Nonempty (OutsideIndex A L.old) := by
  obtain ⟨i, b, hi⟩ := L.active
  have ht := (L.connector_incidence (A.owner i) (A.owner_mem i)).mpr ⟨i, b, rfl, hi⟩
  exact A.extract_nonempty_of_touched L.old.graph.edgeSet L.original_not_released
    ⟨A.owner i, (A.family.mem_touched _ _).mpr ⟨A.owner_mem i, ht⟩⟩

/-- Current outside paths avoid ONLY the active reference's edges. -/
lemma outside_avoids_active (i : OutsideIndex A L.old) {e : Sym2 V}
    (he : e ∈ ((outsidePaths A L.old).path i).walk.edges) : e ∉ R.edgeSet :=
  (A.family.extract L.old.graph.edgeSet).avoids_active R L.old_exhausts i he

lemma outside_endpoints (v : V) : (∃ i b, (outsidePaths A L.old).endpoint i b = v) ↔
    ∃ i b, P.endpoint i b = v ∧ ends i b = host :=
  (A.family.extract_connector_endpoints L.old L.old_used v).trans (L.old_endpoints v)

/-- Local HP assembly produces the actual replacement certificate. -/
def patch : ConnectorCycle (outsidePaths A L.old) R L.shadow :=
  ConnectorCycle.ofHP L.helper L.helper_avoids L.incidence
    (fun t u ht => R.adj_sub (L.spoke t u ht)) L.hp L.order L.closing L.branch_mask L.closing_mask

lemma patch_inside : L.patch.edges ⊆ R.edgeSet :=
  ConnectorCycle.ofHP_reference_edges L.helper L.helper_avoids L.incidence
    (fun t u ht => R.adj_sub (L.spoke t u ht)) L.hp L.order L.closing L.branch_mask L.closing_mask
    L.spoke L.closing_inside

/-- Computed next physical state; no next state is supplied as an input. -/
def execute : OwnedColor P := by
  letI : Nonempty (OutsideIndex A L.old) := L.outside_nonempty
  exact A.replaceOwned (A.family.extract L.old.graph.edgeSet) L.patch (outsideTerminals A L.old)
    rfl L.frozen L.original_not_released

theorem execute_relation : L.execute.relation = visit ends A.relation host := by
  letI : Nonempty (OutsideIndex A L.old) := L.outside_nonempty
  exact A.replaceOwned_relation (A.family.extract L.old.graph.edgeSet) L.patch (outsideTerminals A L.old)
    rfl L.frozen L.original_not_released ends host L.connector_incidence

theorem execute_edges (e : Sym2 V) : L.execute.family.Used e ↔
    (A.family.Used e ∧ e ∉ L.old.graph.edgeSet) ∨ e ∈ L.patch.edges :=
  A.family.replaceWith_edges (A.family.extract L.old.graph.edgeSet) L.patch
    (outsideTerminals A L.old) rfl L.frozen e

/-- Finalized ownership in a different reference survives this visit. -/
theorem execute_other_reference (E : Set (Sym2 V)) (hdis : Disjoint R.edgeSet E)
    {e : Sym2 V} (he : e ∈ E) : L.execute.family.Used e ↔ A.family.Used e := by
  rw [L.execute_edges]
  have hn : e ∉ L.old.graph.edgeSet := by
    intro h
    obtain ⟨i, hi⟩ := (L.old.graph_edges e).mp h
    exact Set.disjoint_left.mp hdis (L.old_inside i e hi) he
  have hk : e ∉ L.patch.edges := fun h => Set.disjoint_left.mp hdis (L.patch_inside h) he
  simp [hn, hk]
end ActiveGeometry

/-- Empty hosts leave the actual color unchanged. Active hosts carry explicit
physical geometry. Neither case assumes a desired target-state invariant. -/
inductive VisitGeometry (ends : I → Bool → H) (host : H) (R : G.Subgraph) (A : OwnedColor P)
  | idle (noEndpoint : ∀ i b, ends i b ≠ host)
  | active (data : ActiveGeometry ends host R A)

namespace VisitGeometry
variable {ends : I → Bool → H} {host : H} {R : G.Subgraph} {A : OwnedColor P}

def execute : VisitGeometry ends host R A → OwnedColor P
  | .idle _ => A
  | .active L => L.execute

theorem execute_relation (L : VisitGeometry ends host R A) :
    L.execute.relation = visit ends A.relation host := by
  cases L with
  | active L => exact L.execute_relation
  | idle hn =>
    apply Setoid.ext
    intro i j
    change A.relation.r i j ↔ A.relation.r i j ∨ _
    have ht (i : I) : ¬ClassTouches ends A.relation host i := by
      rintro ⟨j, _, b, h⟩; exact hn j b h
    simp only [ht, false_and, or_false]

theorem execute_other_reference (L : VisitGeometry ends host R A)
    (E : Set (Sym2 V)) (hdis : Disjoint R.edgeSet E) {e : Sym2 V} (he : e ∈ E) :
    L.execute.family.Used e ↔ A.family.Used e := by
  cases L with
  | idle _ => rfl
  | active L => exact L.execute_other_reference E hdis he
end VisitGeometry

/-- An actual finite table of geometric choices. Supplying this table is an
EXPLICIT conditional premise until local probabilistic S* is integrated.
There are no quotient/equality/merger conclusion fields in the table. -/
inductive GeometricSchedule (ends : I → Bool → H) (reference : H → G.Subgraph) :
    OwnedColor P → List H → Type _
  | nil (A : OwnedColor P) : GeometricSchedule ends reference A []
  | cons {A : OwnedColor P} {host : H} {hosts : List H}
      (step : VisitGeometry ends host (reference host) A)
      (rest : GeometricSchedule ends reference step.execute hosts) :
      GeometricSchedule ends reference A (host :: hosts)

namespace GeometricSchedule
variable {ends : I → Bool → H} {reference : H → G.Subgraph}
variable {A : OwnedColor P} {hosts : List H}

def final : {A : OwnedColor P} → {hosts : List H} → GeometricSchedule ends reference A hosts → OwnedColor P
  | _, _, .nil A => A
  | _, _, .cons _ rest => final rest

/-- The complete physical sweep only merges, and its exact equivalence is
computed from the ORIGINAL endpoint-host incidences. -/
theorem final_relation (S : GeometricSchedule ends reference A hosts) :
    S.final.relation = sweep ends A.relation hosts := by
  induction S with
  | nil A => rfl
  | @cons A host hosts step rest ih =>
    change rest.final.relation = sweep ends (visit ends A.relation host) hosts
    rw [ih, step.execute_relation]

/-- Final ACTUAL simple cycles are exactly the positive retained endpoint-host
quotient components. Shadow vertices cannot create an extra merger. -/
theorem final_cycle_count (S : GeometricSchedule ends reference A hosts)
    (hstart : A.relation ≤ endpointSetoid ends) (hall : ∀ h, h ∈ hosts) :
    S.final.family.pieces.card = (retainedComponents ends).card := by
  have hr := S.final_relation
  rw [sweep_eq_endpointSetoid ends A.relation hosts hstart hall] at hr
  apply physical_cycle_count ends S.final.family S.final.ownerIndex S.final.ownerIndex_onto
  intro i j
  rw [Subtype.ext_iff]
  change S.final.relation.r i j ↔ _
  rw [hr]

/-- Every original mandatory edge still has its actual final cycle owner. -/
theorem final_retains (S : GeometricSchedule ends reference A hosts) (i : I)
    {e : Sym2 V} (he : e ∈ (P.path i).walk.edges) : e ∈ (S.final.owner i).edgeSet :=
  S.final.retains i e he

/-- The shared-color bill is r, irrespective of the size Q of the full palette. -/
theorem final_count_le_hosts (S : GeometricSchedule ends reference A hosts)
    (hstart : A.relation ≤ endpointSetoid ends) (hall : ∀ h, h ∈ hosts) :
    S.final.family.pieces.card ≤ Fintype.card H := by
  rw [S.final_cycle_count hstart hall, ← quotient_card]
  exact quotient_card_le_hosts ends

/-- One private color contributes at most one cycle. Combined with the
separate palette theorem this gives 16 sum(m_i)+q*r, never Q*r. -/
theorem final_private_count_le_one (S : GeometricSchedule ends reference A hosts)
    (hstart : A.relation ≤ endpointSetoid ends) (hall : ∀ h, h ∈ hosts)
    (host : H) (hprivate : ∀ i b, ends i b = host) : S.final.family.pieces.card ≤ 1 := by
  rw [S.final_cycle_count hstart hall, ← quotient_card]
  exact private_quotient_card_le_one ends host hprivate

/-- A finalized reference edge retains its owner-color status throughout all
remaining disjoint-reference visits, even while used as an outside edge. -/
theorem final_other_reference (S : GeometricSchedule ends reference A hosts)
    (E : Set (Sym2 V)) (hdis : ∀ h ∈ hosts, Disjoint (reference h).edgeSet E)
    {e : Sym2 V} (he : e ∈ E) : S.final.family.Used e ↔ A.family.Used e := by
  induction S with
  | nil _ => rfl
  | @cons A host hosts step rest ih =>
    exact (ih (fun h hh => hdis h (List.mem_cons_of_mem _ hh))).trans
      (step.execute_other_reference E (hdis host List.mem_cons_self) he)
end GeometricSchedule
end StarWindowSweep
