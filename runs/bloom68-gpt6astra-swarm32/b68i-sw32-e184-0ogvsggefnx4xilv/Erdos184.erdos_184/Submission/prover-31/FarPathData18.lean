import Submission.TokenPath
import Submission.FarConfig18

/-!
# Actual four-edge far configurations as TokenPath data

This adapter uses the original vertex sequence of each `Config`; it does not
construct new tokens, select cycles, run an engine, or clean up a terminal
store. Metadata is exactly the existing `Config` metadata, so the generic
TokenGraphStep API and the FarFresh API can share one actual configuration type.
No finite source-index type or global terminal/internal partition is required.
-/

namespace FarInsertion18

open SimpleGraph

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace SourceData

variable (D : SourceData G I)

/-- The actual simple length-four path already certified by every configuration. -/
def pathData : TokenPath.PathData G (Config D) 4 where
  path := Config.path
  injective := Config.path_injective
  adjacent := Config.path_adj

/-- Function-level bridges also rewrite higher-order engine arguments. -/
@[simp] theorem pathData_path : D.pathData.path = Config.path := rfl

@[simp] theorem pathData_key : D.pathData.key = Config.key := rfl

/-- Both libraries use precisely the image of the four consecutive edges. -/
@[simp] theorem pathData_resources : D.pathData.resources = Config.resources := rfl

/-- Offset-indexed interiors and the strict interval of full path indices agree. -/
@[simp] theorem pathData_labels : D.pathData.labels = Config.labels := by
  funext q
  ext v
  rw [TokenPath.PathData.mem_labels]
  change (∃ j : Fin 5, 0 < j.val ∧ j.val < 4 ∧ q.path j = v) ↔
    v ∈ (q.labels : Set V)
  rw [← q.path_interior]
  rfl

@[simp] theorem pathData_first (q : Config D) : D.pathData.path q 0 = q.first := rfl

@[simp] theorem pathData_last (q : Config D) :
    D.pathData.path q (Fin.last 4) = q.last := rfl

/-- The intrinsic labels are the three original vertices of this source. -/
@[simp] theorem pathData_labels_source (q : Config D) :
    D.pathData.labels q = D.sourceLabels q.source := by
  rw [D.pathData_labels, q.labels_eq]

/-- The immutable physical footprint consists of the source middles and owned spokes. -/
theorem pathData_resources_eq (q : Config D) :
    D.pathData.resources q = D.sourceMiddles q.source ∪ {q.firstSpoke, q.lastSpoke} :=
  q.resources_eq

/-- All four edges avoid prior consumption, intrinsically in the configuration type. -/
theorem pathData_resources_disjoint_prior (q : Config D) :
    Disjoint (D.pathData.resources q) D.prior := q.resources_disjoint_prior

/-- Edge containment uses the caller's ambient adjacency decision procedure. -/
theorem pathData_resources_subset_edgeFinset [DecidableRel G.Adj] (q : Config D) :
    D.pathData.resources q ⊆ G.edgeFinset := q.resources_subset_edgeFinset

/-- This is the generic intrinsic good-batch predicate, not an extra certificate
or a caller-supplied output hypothesis. -/
abbrev actualGoodBatch (B : Finset (Config D)) : Prop := TokenPath.GoodBatch D.pathData B

open scoped Classical in
/-- A good batch has a genuine connected 2-regular witness with exactly its
original `Config.resources` union. Finite-neighborhood instances are transported
by TokenPath's audited unpacking lemma, not silently identified. -/
theorem actualGoodBatch.exists_cycle [DecidableRel G.Adj]
    {B : Finset (Config D)} (h : D.actualGoodBatch B) :
    ∃ H : G.Subgraph, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      H.edgeSet = (↑(B.biUnion Config.resources) : Set (Sym2 V)) := by
  simpa only [D.pathData_resources] using TokenPath.GoodBatch.exists_cycle h

open scoped Classical in
/-- Exact graph-facing meaning of the engine's intrinsic good-batch predicate. -/
theorem actualGoodBatch_iff [DecidableRel G.Adj] (B : Finset (Config D)) :
    D.actualGoodBatch B ↔
      ∃ H : G.Subgraph, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
        H.edgeSet = (↑(B.biUnion Config.resources) : Set (Sym2 V)) := by
  constructor
  · exact actualGoodBatch.exists_cycle D
  · rintro ⟨H, hH, he⟩
    exact ⟨H, ⟨hH.1, TokenPath.regular_of_regular hH.2⟩, he⟩

end SourceData

end FarInsertion18
