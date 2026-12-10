import Submission.StarWindowLocalHP
import Submission.StarWindowCompletion

/-!
# Physical host surgery: release, retain untouched cycles, and merge

All pieces are actual ambient simple-cycle subgraphs.  Vertex-disjointness is
per color ONLY; there is intentionally no cross-color disjointness field.
A touched cycle contains a released EDGE, not just a host shadow vertex.
The full-color residual mask includes every untouched cycle.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph PhysicalGraph SelectiveScaffold StarWindowLocal
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHost
variable {V I : Type*} [Fintype V] {G : SimpleGraph V}

/-- One color's tentative physical cycles. Other colors may reuse connectors. -/
structure CycleFamily (G : SimpleGraph V) where
  pieces : Finset G.Subgraph
  cycles : ∀ C ∈ pieces, PhysicalGraph.IsCycle C.coe
  disjoint : Set.PairwiseDisjoint (pieces : Set G.Subgraph) Subgraph.verts

namespace CycleFamily
variable (F : CycleFamily G)

def Used (e : Sym2 V) : Prop := ∃ C ∈ F.pieces, e ∈ C.edgeSet

def Touched (_F : CycleFamily G) (released : Set (Sym2 V)) (C : G.Subgraph) : Prop :=
  ∃ e ∈ C.edgeSet, e ∈ released

def touched (released : Set (Sym2 V)) : Finset G.Subgraph := F.pieces.filter (F.Touched released)
def untouched (released : Set (Sym2 V)) : Finset G.Subgraph := F.pieces.filter fun C => ¬F.Touched released C

@[simp] lemma mem_touched (released : Set (Sym2 V)) (C : G.Subgraph) :
    C ∈ F.touched released ↔ C ∈ F.pieces ∧ F.Touched released C := by simp [touched]
@[simp] lemma mem_untouched (released : Set (Sym2 V)) (C : G.Subgraph) :
    C ∈ F.untouched released ↔ C ∈ F.pieces ∧ ¬F.Touched released C := by simp [untouched]

lemma vertex_owner {C B : G.Subgraph} (hC : C ∈ F.pieces) (hB : B ∈ F.pieces)
    {v : V} (hvC : v ∈ C.verts) (hvB : v ∈ B.verts) : C = B := by
  by_contra h
  exact Set.disjoint_left.mp (F.disjoint hC hB h) hvC hvB

lemma edge_owner {C B : G.Subgraph} (hC : C ∈ F.pieces) (hB : B ∈ F.pieces)
    {e : Sym2 V} (heC : e ∈ C.edgeSet) (heB : e ∈ B.edgeSet) : C = B := by
  induction e using Sym2.ind with | _ v w =>
    exact F.vertex_owner hC hB (C.edge_vert heC) (B.edge_vert heB)

lemma edges_disjoint : Set.PairwiseDisjoint (F.pieces : Set G.Subgraph) Subgraph.edgeSet := by
  intro C hC B hB hne
  exact Set.disjoint_left.mpr fun _ heC heB => hne (F.edge_owner hC hB heC heB)

lemma cycle_incident {C : G.Subgraph} (hC : C ∈ F.pieces) {v : V} (hv : v ∈ C.verts) :
    ∃ e ∈ C.edgeSet, v ∈ e := by
  have hd : 0 < C.coe.degree ⟨v, hv⟩ := by
    have hh : C.coe.degree ⟨v, hv⟩ = 2 := by
      convert (F.cycles C hC).2 ⟨v, hv⟩ using 1 <;> congr!
    omega
  obtain ⟨w, hw⟩ := (C.coe.degree_pos_iff_exists_adj ⟨v, hv⟩).mp hd
  exact ⟨s(v, w.val), hw, by simp⟩

lemma untouched_edge {released : Set (Sym2 V)} {C : G.Subgraph}
    (hC : C ∈ F.untouched released) {e : Sym2 V} (he : e ∈ C.edgeSet) : e ∉ released :=
  fun hr => (F.mem_untouched released C).mp hC |>.2 ⟨e, he, hr⟩

lemma touched_ne_untouched {released : Set (Sym2 V)} {C B : G.Subgraph}
    (hC : C ∈ F.touched released) (hB : B ∈ F.untouched released) : C ≠ B := by
  intro h
  subst B
  exact (F.mem_untouched released C).mp hB |>.2 ((F.mem_touched released C).mp hC).2

/-- Literal current outside paths after releasing connectors. The exact edge
identity is an explicit geometric input here; an independent extractor can
construct it. No bridge/cycle/local-existence conclusion is a field. -/
structure Release (released : Set (Sym2 V)) (I : Type*) where
  paths : PathSystem G I
  exact_edges : ∀ e, (∃ i, e ∈ (paths.path i).walk.edges) ↔
    ∃ C ∈ F.touched released, e ∈ C.edgeSet ∧ e ∉ released

namespace Release
variable {F} {released : Set (Sym2 V)} (Q : F.Release released I)

lemma support_old (i : I) {v : V} (hv : v ∈ (Q.paths.path i).walk.support) :
    ∃ C ∈ F.touched released, v ∈ C.verts := by
  obtain ⟨e, he, hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Q.paths.path i).not_nil).mp hv
  obtain ⟨C, hC, heC, _⟩ := (Q.exact_edges e).mp ⟨i, he⟩
  exact ⟨C, hC, Subgraph.mem_verts_of_mem_edge heC hv⟩

lemma disjoint_untouched (i : I) {C : G.Subgraph} (hC : C ∈ F.untouched released)
    {v : V} (hv : v ∈ (Q.paths.path i).walk.support) : v ∉ C.verts := by
  intro hvC
  obtain ⟨B, hB, hvB⟩ := Q.support_old i hv
  exact F.touched_ne_untouched hB hC (F.vertex_owner (F.mem_touched _ _ |>.mp hB).1
    (F.mem_untouched _ _ |>.mp hC).1 hvB hvC)

/-- Active-reference avoidance, with no false assertion about other hosts. -/
lemma avoids_active (R : G.Subgraph)
    (hrelease : ∀ C ∈ F.pieces, ∀ e ∈ C.edgeSet, e ∈ R.edgeSet → e ∈ released)
    (i : I) {e : Sym2 V} (he : e ∈ (Q.paths.path i).walk.edges) : e ∉ R.edgeSet := by
  obtain ⟨C, hC, heC, hnot⟩ := (Q.exact_edges e).mp ⟨i, he⟩
  exact fun heR => hnot (hrelease C (F.mem_touched _ _ |>.mp hC).1 e heC heR)

variable [DecidableEq V] [Fintype I]

/-- Frozen residual-shadow input is for the ENTIRE color, not just touched
cycles. Active connector interiors are released and are not frozen shadows. -/
def FrozenMask (_Q : F.Release released I) (R : G.Subgraph) (T D : Finset V) : Prop :=
  ∀ C ∈ F.pieces, ∀ e ∈ C.edgeSet, e ∉ released → ∀ v ∈ e,
    v ∈ R.verts → v ∈ T ∪ D

lemma terminal_old (T : Finset V)
    (hT : (Finset.univ.biUnion fun i => (Q.paths.path i).endpoints) = T)
    {v : V} (hv : v ∈ T) : ∃ i, v ∈ (Q.paths.path i).walk.support := by
  rw [← hT, Finset.mem_biUnion] at hv
  obtain ⟨i, _, hi⟩ := hv
  exact ⟨i, List.mem_toFinset.mp ((Q.paths.path i).endpoints_subset hi)⟩

/-- A shadow-only untouched cycle stays owned and is fully forbidden to new
connectors, even though it contributes no active terminal. -/
lemma untouched_shadow (R : G.Subgraph) (T D : Finset V)
    (hT : (Finset.univ.biUnion fun i => (Q.paths.path i).endpoints) = T)
    (hmask : Q.FrozenMask R T D) {C : G.Subgraph} (hC : C ∈ F.untouched released)
    {v : V} (hv : v ∈ C.verts) (hvR : v ∈ R.verts) : v ∈ D := by
  obtain ⟨e, he, hve⟩ := F.cycle_incident (F.mem_untouched _ _ |>.mp hC).1 hv
  have hm := hmask C (F.mem_untouched _ _ |>.mp hC).1 e he (F.untouched_edge hC he) v hve hvR
  rcases Finset.mem_union.mp hm with ht | hd
  · obtain ⟨i, hi⟩ := Q.terminal_old T hT ht
    exact (Q.disjoint_untouched i hC hi hv).elim
  · exact hd

/-- The fixed complete-color mask also covers every current outside interior. -/
lemma interiors_masked (R : G.Subgraph) (T D : Finset V)
    (hT : (Finset.univ.biUnion fun i => (Q.paths.path i).endpoints) = T)
    (hmask : Q.FrozenMask R T D) (i : I) {v : V}
    (hv : v ∈ (Q.paths.path i).interior) (hvR : v ∈ R.verts) : v ∈ D := by
  obtain ⟨hvs, hvend⟩ := Finset.mem_sdiff.mp hv
  have hvs' := List.mem_toFinset.mp hvs
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Q.paths.path i).not_nil).mp hvs'
  obtain ⟨C, hC, heC, hnot⟩ := (Q.exact_edges e).mp ⟨i, he⟩
  have hm := hmask C (F.mem_touched _ _ |>.mp hC).1 e heC hnot v hve hvR
  rcases Finset.mem_union.mp hm with ht | hd
  · rw [← hT, Finset.mem_biUnion] at ht
    obtain ⟨j, _, hj⟩ := ht
    have hjs := List.mem_toFinset.mp ((Q.paths.path j).endpoints_subset hj)
    have hij : i = j := by
      by_contra h
      exact Q.paths.disjoint h hvs' hjs
    exact (hvend (hij ▸ hj)).elim
  · exact hd
end Release

/-- Merge all touched cycles into one actual cycle. Exact physical-edge
replacement is exposed explicitly, rather than hidden as a packing oracle. -/
def replaced (released : Set (Sym2 V)) (C : G.Subgraph) : Finset G.Subgraph :=
  insert C (F.untouched released)

lemma replaced_edges (released K : Set (Sym2 V)) (C : G.Subgraph)
    (hex : ∀ e, e ∈ C.edgeSet ↔
      (∃ B ∈ F.touched released, e ∈ B.edgeSet ∧ e ∉ released) ∨ e ∈ K) (e : Sym2 V) :
    (∃ B ∈ F.replaced released C, e ∈ B.edgeSet) ↔
      (F.Used e ∧ e ∉ released) ∨ e ∈ K := by
  simp only [replaced, Finset.mem_insert]
  constructor
  · rintro ⟨B, rfl | hB, he⟩
    · rcases (hex e).mp he with ⟨B, hB, he, hn⟩ | he
      · exact Or.inl ⟨⟨B, (F.mem_touched _ _ |>.mp hB).1, he⟩, hn⟩
      · exact Or.inr he
    · exact Or.inl ⟨⟨B, (F.mem_untouched _ _ |>.mp hB).1, he⟩, F.untouched_edge hB he⟩
  · rintro (⟨⟨B, hB, he⟩, hn⟩ | he)
    · by_cases ht : F.Touched released B
      · exact ⟨C, Or.inl rfl, (hex e).mpr (Or.inl ⟨B, (F.mem_touched _ _).mpr ⟨hB, ht⟩, he, hn⟩)⟩
      · exact ⟨B, Or.inr ((F.mem_untouched _ _).mpr ⟨hB, ht⟩), he⟩
    · exact ⟨C, Or.inl rfl, (hex e).mpr (Or.inr he)⟩

/-- Later hosts cannot change finalized ownership in any disjoint reference. -/
lemma replaced_preserves_other_reference (released K E : Set (Sym2 V)) (C : G.Subgraph)
    (hex : ∀ e, e ∈ C.edgeSet ↔
      (∃ B ∈ F.touched released, e ∈ B.edgeSet ∧ e ∉ released) ∨ e ∈ K)
    (hrel : Disjoint released E) (hnew : Disjoint K E) {e : Sym2 V} (he : e ∈ E) :
    (∃ B ∈ F.replaced released C, e ∈ B.edgeSet) ↔ F.Used e := by
  rw [F.replaced_edges released K C hex e]
  have hr : e ∉ released := fun h => Set.disjoint_left.mp hrel h he
  have hk : e ∉ K := fun h => Set.disjoint_left.mp hnew h he
  simp [hr, hk]

/-- Every unremoved old piece is retained literally. Shadows do not touch it. -/
lemma untouched_retained (released : Set (Sym2 V)) (C : G.Subgraph)
    {B : G.Subgraph} (hB : B ∈ F.untouched released) : B ∈ F.replaced released C :=
  Finset.mem_insert_of_mem hB

section LocalReplacement
variable [DecidableEq V] {n : ℕ} {released : Set (Sym2 V)}
variable (Q : F.Release released (Fin (n + 1))) (B : ClosingBridges Q.paths)
variable (R : G.Subgraph) (T D : Finset V)
variable (hT : (Finset.univ.biUnion fun i => (Q.paths.path i).endpoints) = T)
variable (hmask : Q.FrozenMask R T D)
variable (hconnector : ∀ i v, v ∈ (B.walk i).support → v ∈ R.verts ∧ v ∉ D)

include hT hmask hconnector in
lemma new_cycle_untouched {C : G.Subgraph} (hC : C ∈ F.untouched released) :
    Disjoint B.cycleWalk.toSubgraph.verts C.verts := by
  apply Set.disjoint_left.mpr
  intro v hv hvC
  have hv' := B.cycleWalk.mem_verts_toSubgraph.mp hv
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil B.cycleWalk_isCycle.not_nil).mp hv'
  rcases (B.cycleWalk_edges e).mp he with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Q.disjoint_untouched i hC ((Q.paths.path i).walk.mem_support_of_mem_edges hi hve) hvC
  · have hc := hconnector i v ((B.walk i).mem_support_of_mem_edges hi hve)
    exact hc.2 (Q.untouched_shadow R T D hT hmask hC hvC hc.1)

/-- Constructed physical merger. Only the supplied geometric closing walks
are an input; the replacement IsCycle and disjointness are theorems. -/
def merge : CycleFamily G where
  pieces := F.replaced released B.cycleWalk.toSubgraph
  cycles := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC
    · exact walk_isCycle_toSubgraph B.cycleWalk_isCycle
    · exact F.cycles C (F.mem_untouched _ _ |>.mp hC).1
  disjoint := by
    intro C hC C' hC' hne
    rcases Finset.mem_insert.mp hC with rfl | hC <;>
      rcases Finset.mem_insert.mp hC' with rfl | hC'
    · exact (hne rfl).elim
    · exact new_cycle_untouched F Q B R T D hT hmask hconnector hC'
    · exact (new_cycle_untouched F Q B R T D hT hmask hconnector hC).symm
    · exact F.disjoint (F.mem_untouched _ _ |>.mp hC).1 (F.mem_untouched _ _ |>.mp hC').1 hne

lemma merge_exact_edges (e : Sym2 V) :
    (merge F Q B R T D hT hmask hconnector).Used e ↔
      (F.Used e ∧ e ∉ released) ∨ ∃ i, e ∈ (B.walk i).edges := by
  apply F.replaced_edges released {e | ∃ i, e ∈ (B.walk i).edges} B.cycleWalk.toSubgraph
  intro e
  rw [Walk.mem_edges_toSubgraph, B.cycleWalk_edges, Q.exact_edges]
  rfl

/-- Merging never loses any unreleased mandatory edge. -/
lemma merge_retains {e : Sym2 V} (he : F.Used e) (hn : e ∉ released) :
    (merge F Q B R T D hT hmask hconnector).Used e :=
  (merge_exact_edges F Q B R T D hT hmask hconnector e).mpr (Or.inl ⟨he, hn⟩)

/-- All touched mandatory material is on ONE actual simple cycle. -/
lemma merge_touched_material {C : G.Subgraph} (hC : C ∈ F.touched released)
    {e : Sym2 V} (he : e ∈ C.edgeSet) (hn : e ∉ released) : e ∈ B.cycleWalk.edges := by
  exact (B.cycleWalk_edges e).mpr (Or.inl ((Q.exact_edges e).mpr ⟨C, hC, he, hn⟩))

/-- Replacement removes k touched cycles and inserts one, not k new cycles. -/
lemma merge_card : (merge F Q B R T D hT hmask hconnector).pieces.card =
    F.pieces.card - (F.touched released).card + 1 := by
  have hnot : B.cycleWalk.toSubgraph ∉ F.untouched released := by
    intro h
    exact Set.disjoint_left.mp (new_cycle_untouched F Q B R T D hT hmask hconnector h)
      B.cycleWalk.start_mem_verts_toSubgraph B.cycleWalk.start_mem_verts_toSubgraph
  change (insert B.cycleWalk.toSubgraph (F.untouched released)).card = _
  rw [Finset.card_insert_of_notMem hnot]
  have hsplit := Finset.card_filter_add_card_filter_not (s := F.pieces) (F.Touched released)
  change (F.touched released).card + (F.untouched released).card = F.pieces.card at hsplit
  omega
end LocalReplacement
end CycleFamily
end StarWindowHost
