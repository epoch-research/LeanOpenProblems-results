import Submission.TokenStore
import Submission.TokenPath
import Submission.TerminalCleanup
import Submission.GlobalDecomposition26
import Submission.ColoredLift.Assembly
import Submission.ColoredLift.Transport

/-!
# Assemble the actual output graph of a valid path-token store

A good emitted batch supplies one genuine cycle on its own vertex support.
The immutable resource ledger, not an assumed final graph decomposition,
proves that these cycles and an explicitly supplied stored-token cleanup are
edge-disjoint and cover exactly the created resources. Optional parity edges
are added only under an explicit original-edge disjointness hypothesis.

The native-piece wrappers use `GlobalDecomposition26.liftResidual`: their
footprints cover the assembled partial graph, and need not cover all of `G`.
Equality instances may be supplied classically. Raw cycle and finite-edge
interfaces also respect the caller's adjacency decisions and edge enumerations.
There is no online construction, grouped-store cleanup, or nonempty-token
assumption in this module.
-/

namespace TokenOutputAssembly5

open SimpleGraph

universe uV uT uI

variable {V : Type uV} {T : Type uT} {I : Type uI}
  [DecidableEq V] {G : SimpleGraph V} {l : ℕ}

open scoped Classical in
/-- The actual original graph consisting of the resources of a finite token set.
The intersection with `G` loses no edges, by `PathData.resources_subset_edgeSet`. -/
def resourceGraph (D : TokenPath.PathData G T l) (A : Finset T) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x, y) ∈ A.biUnion D.resources
  symm.symm x y h := ⟨h.1.symm, by simpa only [Sym2.eq_swap] using h.2⟩
  loopless.irrefl x h := G.loopless.irrefl x h.1

open scoped Classical in
/-- All represented edges remain in the original graph. -/
theorem resourceGraph_le (D : TokenPath.PathData G T l) (A : Finset T) :
    resourceGraph D A ≤ G := fun _ _ h => h.1

open scoped Classical in
/-- Exact original-edge identity, including the empty token set. -/
@[simp] theorem edgeSet_resourceGraph (D : TokenPath.PathData G T l) (A : Finset T) :
    (resourceGraph D A).edgeSet = (↑(A.biUnion D.resources) : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    change (G.Adj x y ∧ s(x, y) ∈ A.biUnion D.resources) ↔
      s(x, y) ∈ A.biUnion D.resources
    constructor
    · exact And.right
    · intro he
      obtain ⟨t, _, hte⟩ := Finset.mem_biUnion.mp he
      exact ⟨D.resources_subset_edgeSet t hte, he⟩

open scoped Classical in
@[simp] theorem resourceGraph_empty (D : TokenPath.PathData G T l) :
    resourceGraph D ∅ = ⊥ := by
  apply edgeSet_injective
  simp

open scoped Classical in
@[simp] theorem resourceGraph_union [DecidableEq T]
    (D : TokenPath.PathData G T l) (A B : Finset T) :
    resourceGraph D (A ∪ B) = resourceGraph D A ⊔ resourceGraph D B := by
  apply edgeSet_injective
  simp only [edgeSet_resourceGraph, edgeSet_sup, Finset.union_biUnion, Finset.coe_union]

open scoped Classical in
/-- Disjointness here is of original edges, not of token keys or vertices. -/
theorem resourceGraph_disjoint (D : TokenPath.PathData G T l) {A B : Finset T}
    (h : Disjoint (A.biUnion D.resources) (B.biUnion D.resources)) :
    Disjoint (resourceGraph D A) (resourceGraph D B) := by
  apply disjoint_edgeSet.mp
  simpa only [edgeSet_resourceGraph] using Finset.disjoint_coe.mpr h

variable [Fintype V]

open scoped Classical in
@[simp] theorem edgeFinset_resourceGraph (D : TokenPath.PathData G T l) (A : Finset T) :
    (resourceGraph D A).edgeFinset = A.biUnion D.resources := by
  apply Finset.coe_injective
  rw [coe_edgeFinset, edgeSet_resourceGraph]

-- The implication is intentional: it totalizes the cycle map without `Nonempty T`.
set_option linter.style.existsImplication false in
open scoped Classical in
private theorem exists_batchCycle (D : TokenPath.PathData G T l) (B : Finset T) :
    ∃ C : G.Subgraph, TokenPath.GoodBatch D B →
      (C.coe.Connected ∧ C.coe.IsRegularOfDegree 2) ∧
        C.edgeSet = (↑(B.biUnion D.resources) : Set (Sym2 V)) := by
  by_cases hB : TokenPath.GoodBatch D B
  · obtain ⟨C, hc, he⟩ := hB.exists_cycle
    exact ⟨C, fun _ => ⟨⟨hc.1, TokenPath.regular_of_regular hc.2⟩, he⟩⟩
  · exact ⟨⊥, fun h => (hB h).elim⟩

open scoped Classical in
/-- Choose a genuine original cycle whenever the batch is good. The conditional
specification is inhabited using bottom, so no token type needs to be inhabited. -/
noncomputable def batchCycle (D : TokenPath.PathData G T l) (B : Finset T) : G.Subgraph :=
  Classical.choose (exists_batchCycle D B)

open scoped Classical in
/-- A good batch's chosen cycle has precisely its immutable original resources. -/
theorem batchCycle_spec [DecidableRel G.Adj] (D : TokenPath.PathData G T l) {B : Finset T}
    (hB : TokenPath.GoodBatch D B) :
    ((batchCycle D B).coe.Connected ∧ (batchCycle D B).coe.IsRegularOfDegree 2) ∧
      (batchCycle D B).edgeSet = (↑(B.biUnion D.resources) : Set (Sym2 V)) := by
  obtain ⟨hc, he⟩ := Classical.choose_spec (exists_batchCycle D B) hB
  exact ⟨⟨hc.1, TokenPath.regular_of_regular hc.2⟩, he⟩

open scoped Classical in
/-- Rebase the cycle onto the actual resource graph, without adding ambient
isolates to the cycle piece. -/
theorem goodBatch_hasDecomposition (D : TokenPath.PathData G T l) {B : Finset T}
    (hB : TokenPath.GoodBatch D B) :
    ColoredLift.HasDecomposition (resourceGraph D B) 1 := by
  have hC := batchCycle_spec D hB
  exact TerminalCleanup.hasDecomposition_of_cycle hC.1
    ((edgeSet_resourceGraph D B).trans hC.2.symm)

open scoped Classical in
/-- The actual native original-graph cycles emitted by a state. -/
noncomputable def emittedCycles (D : TokenPath.PathData G T l) (state : TokenStore.State T) :
    Finset G.Subgraph := state.emitted.image (batchCycle D)

open scoped Classical in
/-- Mapping emitted batches to actual cycles cannot increase the count. -/
theorem emittedCycles_card_le (D : TokenPath.PathData G T l) (state : TokenStore.State T) :
    (emittedCycles D state).card ≤ state.emitted.card := Finset.card_image_le

variable [DecidableEq T] {source : T → I} {w : T → ℝ} {τ : ℝ}
  {state : TokenStore.State T}

open scoped Classical in
/-- Every emitted member is a genuine cycle on its own support. -/
theorem emittedCycles_cycle [DecidableRel G.Adj] (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state) :
    ∀ C ∈ emittedCycles D state, C.coe.Connected ∧ C.coe.IsRegularOfDegree 2 := by
  intro C hC
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  exact (batchCycle_spec D (hstate.batches_good B hB)).1

open scoped Classical in
/-- Emitted cycles are pairwise disjoint on actual original edges. This is
transported from `resource_ledger`, not assumed about auxiliary keys. -/
theorem emittedCycles_pairwise (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state) :
    (emittedCycles D state : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet := by
  intro C hC E hE hne
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hE
  change Disjoint (batchCycle D B).edgeSet (batchCycle D A).edgeSet
  rw [(batchCycle_spec D (hstate.batches_good B hB)).2,
    (batchCycle_spec D (hstate.batches_good A hA)).2]
  exact Finset.disjoint_coe.mpr (hstate.resource_ledger.2.2 hB hA
    (fun h => hne (congrArg (batchCycle D) h)))

open scoped Classical in
/-- The emitted native family has exactly the emitted original-edge footprint. -/
theorem emittedCycles_footprint (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state) :
    GlobalDecomposition26.footprint (emittedCycles D state) =
      state.emitted.biUnion (fun B => B.biUnion D.resources) := by
  ext e
  constructor
  · intro he
    obtain ⟨C, hC, heC⟩ := (GlobalDecomposition26.mem_footprint _ _).mp he
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    refine Finset.mem_biUnion.mpr ⟨B, hB, ?_⟩
    rw [(batchCycle_spec D (hstate.batches_good B hB)).2] at heC
    exact heC
  · intro he
    obtain ⟨B, hB, heB⟩ := Finset.mem_biUnion.mp he
    refine (GlobalDecomposition26.mem_footprint _ _).mpr
      ⟨batchCycle D B, Finset.mem_image_of_mem _ hB, ?_⟩
    rw [(batchCycle_spec D (hstate.batches_good B hB)).2]
    exact heB

open scoped Classical in
/-- Assemble any finite family of good batches with disjoint original resources.
Only finiteness of this family, not finiteness of the token type, is used. -/
theorem batches_hasDecomposition (D : TokenPath.PathData G T l) (S : Finset (Finset T))
    (hgood : ∀ B ∈ S, TokenPath.GoodBatch D B)
    (hdisj : (S : Set (Finset T)).PairwiseDisjoint (fun B => B.biUnion D.resources)) :
    ColoredLift.HasDecomposition (resourceGraph D (S.biUnion id)) S.card := by
  classical
  revert hgood hdisj
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simpa only [Finset.biUnion_empty, resourceGraph_empty, Finset.card_empty] using
      (show ColoredLift.HasDecomposition (⊥ : SimpleGraph V) 0 from
        ⟨∅, by simp, ⟨by simp, by simp⟩, by simp⟩)
  | @insert B S hnot ih =>
    intro hgood hdisj
    have hSgood : ∀ A ∈ S, TokenPath.GoodBatch D A :=
      fun A hA => hgood A (Finset.mem_insert_of_mem hA)
    have hSdisj : (S : Set (Finset T)).PairwiseDisjoint
        (fun A => A.biUnion D.resources) := hdisj.subset (by
      intro A hA
      exact Finset.mem_insert_of_mem hA)
    have hBS : Disjoint (B.biUnion D.resources) ((S.biUnion id).biUnion D.resources) := by
      rw [Finset.biUnion_biUnion]
      apply (Finset.disjoint_biUnion_right _ _ _).mpr
      intro A hA
      exact hdisj (Finset.mem_insert_self B S) (Finset.mem_insert_of_mem hA)
        (fun h => hnot (h ▸ hA))
    have hdecomp := (goodBatch_hasDecomposition D (hgood B (Finset.mem_insert_self B S))).union
      (ih hSgood hSdisj) le_sup_left le_sup_right (resourceGraph_disjoint D hBS) rfl
    simpa only [Finset.biUnion_insert, id_eq, resourceGraph_union,
      Finset.card_insert_of_notMem hnot, Nat.add_comm] using hdecomp

open scoped Classical in
/-- The emitted resource graph is decomposable with one piece per emitted batch. -/
theorem emitted_hasDecomposition (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state) :
    ColoredLift.HasDecomposition (resourceGraph D state.spent) state.emitted.card :=
  batches_hasDecomposition D state.emitted hstate.batches_good hstate.resource_ledger.2.2

open scoped Classical in
/-- Explicit stored-token cleanup and the actual resource ledger give an exact
created-resource decomposition. No final graph-sup identity is a hypothesis. -/
theorem created_hasDecomposition (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q : SimpleGraph V} {b : ℕ}
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b) :
    ColoredLift.HasDecomposition (resourceGraph D state.created) (state.emitted.card + b) := by
  classical
  have hledger := hstate.resource_ledger
  have hspent : state.spent.biUnion D.resources =
      state.emitted.biUnion (fun B => B.biUnion D.resources) := by
    simp only [TokenStore.State.spent, Finset.biUnion_biUnion, id_eq]
  have hdisj : Disjoint (resourceGraph D state.spent) Q := by
    apply disjoint_edgeSet.mp
    rw [edgeSet_resourceGraph, hQ, hspent]
    exact Finset.disjoint_coe.mpr hledger.2.1.symm
  have hsup : resourceGraph D state.spent ⊔ Q = resourceGraph D state.created := by
    apply edgeSet_injective
    rw [edgeSet_sup, edgeSet_resourceGraph, hQ, edgeSet_resourceGraph,
      hspent, hledger.1, Finset.coe_union, Set.union_comm]
  exact (emitted_hasDecomposition D hstate).union hcleanup
    (by rw [← hsup]; exact le_sup_left)
    (by rw [← hsup]; exact le_sup_right) hdisj hsup

open scoped Classical in
/-- Existential actual-graph interface to the output assembly. -/
theorem exists_created_decomposition (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q : SimpleGraph V} {b : ℕ}
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      H.edgeSet = (↑(state.created.biUnion D.resources) : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition H (state.emitted.card + b) :=
  ⟨resourceGraph D state.created, resourceGraph_le D state.created,
    edgeSet_resourceGraph D state.created, created_hasDecomposition D hstate hQ hcleanup⟩

open scoped Classical in
/-- Add any actually decomposed parity graph disjoint from the created resources.
Vertices may overlap arbitrarily. -/
theorem parity_created_hasDecomposition (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q P : SimpleGraph V} {b pb : ℕ}
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b)
    (hparity : ColoredLift.HasDecomposition P pb)
    (hdisj : Disjoint P.edgeSet (↑(state.created.biUnion D.resources) : Set (Sym2 V))) :
    ColoredLift.HasDecomposition (P ⊔ resourceGraph D state.created)
      (pb + state.emitted.card + b) := by
  have hd : Disjoint P (resourceGraph D state.created) := by
    apply disjoint_edgeSet.mp
    simpa only [edgeSet_resourceGraph] using hdisj
  simpa only [Nat.add_assoc] using hparity.union
    (created_hasDecomposition D hstate hQ hcleanup) le_sup_left le_sup_right hd rfl

open scoped Classical in
/-- Exact parity-plus-created edge ledger with an actual graph decomposition. -/
theorem exists_parity_created_decomposition (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q P : SimpleGraph V} {b pb : ℕ}
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b)
    (hparity : ColoredLift.HasDecomposition P pb)
    (hdisj : Disjoint P.edgeSet (↑(state.created.biUnion D.resources) : Set (Sym2 V))) :
    ∃ H : SimpleGraph V,
      H.edgeSet = P.edgeSet ∪ (↑(state.created.biUnion D.resources) : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition H (pb + state.emitted.card + b) := by
  refine ⟨P ⊔ resourceGraph D state.created, ?_,
    parity_created_hasDecomposition D hstate hQ hcleanup hparity hdisj⟩
  rw [edgeSet_sup, edgeSet_resourceGraph]

open scoped Classical in
/-- Singleton-edge parity cleanup needs no additional decomposition hypothesis. -/
theorem exists_parity_created_singleEdges (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q P : SimpleGraph V} {b : ℕ} [Fintype P.edgeSet]
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b)
    (hdisj : Disjoint P.edgeSet (↑(state.created.biUnion D.resources) : Set (Sym2 V))) :
    ∃ H : SimpleGraph V,
      H.edgeSet = P.edgeSet ∪ (↑(state.created.biUnion D.resources) : Set (Sym2 V)) ∧
      ColoredLift.HasDecomposition H (P.edgeFinset.card + state.emitted.card + b) := by
  have hparity : ColoredLift.HasDecomposition P P.edgeFinset.card := by
    simpa only [TerminalCleanup.edgeFinset_card_eq_ncard] using
      ColoredLift.hasDecomposition_singleEdges P
  exact exists_parity_created_decomposition D hstate hQ hcleanup hparity hdisj

open scoped Classical in
omit [DecidableEq V] in
/-- Promote a decomposition of a partial graph to native original-graph pieces.
Coverage is its actual footprint, not an assumption that the partial graph is `G`. -/
theorem exists_native_pieces {H : SimpleGraph V} {b : ℕ} [Fintype H.edgeSet] (hH : H ≤ G)
    (hd : ColoredLift.HasDecomposition H b) :
    ∃ F : Finset G.Subgraph,
      (∀ K ∈ F, GlobalDecomposition26.Good K.coe) ∧
      (F : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      GlobalDecomposition26.footprint F = H.edgeFinset ∧ F.card ≤ b := by
  classical
  obtain ⟨F, hgood, hdecomp, hcard⟩ := hd
  have hgood' : ∀ K ∈ F, GlobalDecomposition26.Good K.coe := by
    intro K hK
    rcases hgood K hK with hc | he
    · exact Or.inl ⟨hc.1, TokenPath.regular_of_regular hc.2⟩
    · right
      simpa only [TerminalCleanup.edgeFinset_card_eq_ncard] using he
  refine ⟨GlobalDecomposition26.liftResidual hH F,
    GlobalDecomposition26.liftResidual_good hH F hgood',
    GlobalDecomposition26.liftResidual_pairwise hH F hdecomp, ?_, ?_⟩
  · apply Finset.coe_injective
    simpa only [coe_edgeFinset] using congrArg
      (fun E : Finset (Sym2 V) => (E : Set (Sym2 V)))
      (GlobalDecomposition26.liftResidual_footprint hH F hdecomp)
  · simpa only [GlobalDecomposition26.liftResidual_card] using hcard

open scoped Classical in
/-- Native good pieces for exactly the created resources of a valid state. -/
theorem exists_created_pieces (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q : SimpleGraph V} {b : ℕ}
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b) :
    ∃ F : Finset G.Subgraph,
      (∀ K ∈ F, GlobalDecomposition26.Good K.coe) ∧
      (F : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      GlobalDecomposition26.footprint F = state.created.biUnion D.resources ∧
      F.card ≤ state.emitted.card + b := by
  simpa only [edgeFinset_resourceGraph] using exists_native_pieces
    (resourceGraph_le D state.created) (created_hasDecomposition D hstate hQ hcleanup)

open scoped Classical in
/-- Native good pieces for parity plus created resources, on any partial graph
of `G`. Only the parity graph needs a separate ambient-inclusion hypothesis. -/
theorem exists_parity_created_pieces (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q P : SimpleGraph V} {b pb : ℕ} [Fintype P.edgeSet]
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b)
    (hP : P ≤ G) (hparity : ColoredLift.HasDecomposition P pb)
    (hdisj : Disjoint P.edgeSet (↑(state.created.biUnion D.resources) : Set (Sym2 V))) :
    ∃ F : Finset G.Subgraph,
      (∀ K ∈ F, GlobalDecomposition26.Good K.coe) ∧
      (F : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      GlobalDecomposition26.footprint F = P.edgeFinset ∪ state.created.biUnion D.resources ∧
      F.card ≤ pb + state.emitted.card + b := by
  simpa only [edgeFinset_sup, edgeFinset_resourceGraph] using exists_native_pieces
    (sup_le hP (resourceGraph_le D state.created))
    (parity_created_hasDecomposition D hstate hQ hcleanup hparity hdisj)

open scoped Classical in
/-- Native-piece parity variant with the explicit singleton-edge cost. -/
theorem exists_parity_created_singleEdges_pieces (D : TokenPath.PathData G T l)
    (hstate : TokenStore.Valid source D.key D.resources (TokenPath.GoodBatch D) w τ state)
    {Q P : SimpleGraph V} {b : ℕ} [Fintype P.edgeSet]
    (hQ : Q.edgeSet = (↑(state.stored.biUnion D.resources) : Set (Sym2 V)))
    (hcleanup : ColoredLift.HasDecomposition Q b)
    (hP : P ≤ G)
    (hdisj : Disjoint P.edgeSet (↑(state.created.biUnion D.resources) : Set (Sym2 V))) :
    ∃ F : Finset G.Subgraph,
      (∀ K ∈ F, GlobalDecomposition26.Good K.coe) ∧
      (F : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      GlobalDecomposition26.footprint F = P.edgeFinset ∪ state.created.biUnion D.resources ∧
      F.card ≤ P.edgeFinset.card + state.emitted.card + b := by
  have hparity : ColoredLift.HasDecomposition P P.edgeFinset.card := by
    simpa only [TerminalCleanup.edgeFinset_card_eq_ncard] using
      ColoredLift.hasDecomposition_singleEdges P
  exact exists_parity_created_pieces D hstate hQ hcleanup hP hparity hdisj

end TokenOutputAssembly5
