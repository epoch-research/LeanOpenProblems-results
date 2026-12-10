import Submission.EG.Interface
import Submission.EG.TransferPieces

/-! # From `EG.LinearPacking` to decompositions of finite simple graphs

Pull a packing back along the injective encoding of the ambient edges. At each
node of the packing the family is edge-disjoint and covers exactly the preimage
of that node's edges. Thus the root covers the whole graph, with the same bound.
-/

open SimpleGraph

namespace EG
namespace Transfer

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
private theorem family_of_packed (i : V ↪ ℕ) {E : Edges} {k : ℕ} (hp : Packed E k)
    (hs : E ⊆ labeledEdges i G) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧
      (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ H ∈ D, H.edgeSet) = edgeLabel i ⁻¹' (E : Set Edge) ∧ D.card ≤ k := by
  induction hp with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | piece hp =>
    obtain ⟨H, hH, hE⟩ := piece_subgraph i hs hp
    exact ⟨{H}, by simpa using hH, by simp, by simpa using hE, by simp⟩
  | @join E F k j _ _ hdis ihE ihF =>
    obtain ⟨A, hA, hdA, huA, hk⟩ := ihE (Finset.subset_union_left.trans hs)
    obtain ⟨B, hB, hdB, huB, hj⟩ := ihF (Finset.subset_union_right.trans hs)
    refine ⟨A ∪ B, ?_, ?_, ?_, (Finset.card_union_le A B).trans (Nat.add_le_add hk hj)⟩
    · intro H hH
      exact (Finset.mem_union.mp hH).elim (hA H) (hB H)
    · rw [Finset.coe_union]
      apply hdA.union hdB
      intro H hH J hJ _
      have hd := Disjoint.preimage (edgeLabel i) (Finset.disjoint_coe.mpr hdis)
      rw [← huA, ← huB] at hd
      exact hd.mono (Finset.subset_set_biUnion_of_mem hH) (Finset.subset_set_biUnion_of_mem hJ)
    · rw [Finset.set_biUnion_union, huA, huB, Finset.coe_union, Set.preimage_union]
  | mono _ hle ih =>
    obtain ⟨D, hD, hd, hu, hk⟩ := ih hs
    exact ⟨D, hD, hd, hu, hk.trans hle⟩

open scoped Classical in
/-- Pull back a packing of all encoded edges without increasing its budget. -/
theorem packed_decomposition (i : V ↪ ℕ) (G : SimpleGraph V) {k : ℕ}
    (hp : Packed (labeledEdges i G) k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, CycleOrEdge H.coe) ∧ IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, hD, hd, hu, hk⟩ := family_of_packed (G := G) i hp (fun _ he ↦ he)
  refine ⟨D, hD, ⟨hd, ?_⟩, hk⟩
  rw [hu, labeledEdges, Finset.coe_image, Set.preimage_image_eq _ (edgeLabel_injective i),
    G.coe_edgeFinset]

private theorem on_range (i : V ↪ ℕ) {n : ℕ} (hi : ∀ x, i x < n) (G : SimpleGraph V) :
    On (Finset.range n) (labeledEdges i G) := by
  classical
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  induction p using Sym2.ind with
  | h x y =>
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp hp
    exact ⟨Finset.mem_range.mpr ((min_le_left (i x) (i y)).trans_lt (hi x)),
      Finset.mem_range.mpr (max_lt (hi x) (hi y)), min_lt_max.mpr (i.injective.ne hxy.ne)⟩

open scoped Classical in
/-- The shape does not depend on which finite instances were synthesized
for the component's neighbor sets or its edge set. -/
theorem cycleOrEdge_iff {U : Type*} [Fintype U] (K : SimpleGraph U)
    {L : K.LocallyFinite} {T : Fintype K.edgeSet} :
    CycleOrEdge K ↔ (K.Connected ∧ @SimpleGraph.IsRegularOfDegree _ K L 2) ∨
      (@SimpleGraph.edgeFinset _ K T).card = 1 := by
  exact iff_of_eq (congrArg₂ (fun L T ↦ (K.Connected ∧ @SimpleGraph.IsRegularOfDegree _ K L 2) ∨
    (@SimpleGraph.edgeFinset _ K T).card = 1) (Subsingleton.elim _ L) (Subsingleton.elim _ T))

end Transfer

universe u

open scoped Classical in
/-- A linear packing bound gives the same bound on finite graph decompositions,
with the shape predicate instantiated on each component's own vertex type. -/
theorem transfer_uniform (h : LinearPacking) :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph, (∀ H ∈ D, Transfer.CycleOrEdge H.coe) ∧
        IsDecomposition G D ∧ D.card ≤ C * Fintype.card V := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  intro V _ _ G
  let i := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  have hi (x : V) : i x < Fintype.card V := ((Fintype.equivFin V) x).isLt
  have hp := hC (Transfer.on_range i hi G)
  rw [Finset.card_range] at hp
  exact Transfer.packed_decomposition i G hp

open scoped Classical in
/-- The linear decomposition bound with the graph properties stated explicitly. -/
theorem transfer (h : LinearPacking) :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
        IsDecomposition G D ∧ D.card ≤ C * Fintype.card V := by
  obtain ⟨C, hC⟩ := transfer_uniform.{u} h
  refine ⟨C, ?_⟩
  intro V _ _ G
  obtain ⟨D, hD, hd, hc⟩ := hC G
  exact ⟨D, fun H hH ↦ (Transfer.cycleOrEdge_iff H.coe).mp (hD H hH), hd, hc⟩

open Filter in
open scoped Classical in
/-- The real-valued `O(n)` formulation, taking the bounding function to be `C * n`. -/
theorem transfer_asymptotic (h : LinearPacking) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, Transfer.CycleOrEdge H.coe) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := transfer_uniform.{u} h
  refine ⟨fun n ↦ (C : ℝ) * (n : ℝ), Asymptotics.isBigO_const_mul_self _ _ _, ?_⟩
  intro V _ _ G
  obtain ⟨D, hD, hd, hc⟩ := hC G
  refine ⟨D, hD, hd, ?_⟩
  change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
  exact_mod_cast hc

end EG
