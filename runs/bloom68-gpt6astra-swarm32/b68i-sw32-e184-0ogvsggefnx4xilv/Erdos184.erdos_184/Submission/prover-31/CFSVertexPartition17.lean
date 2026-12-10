import Submission.CFSPartition
import Submission.SparseCutPartition21

/-!
# Gluing native packings over a vertex partition

For an actual `Finpartition univ`, packings of the original induced block graphs
combine into a native `Packing` of the original graph. Every removed cut edge is
retained in the residual. Local vertices and edges are embedded injectively;
finite images are only used with upper bounds, so duplicate pieces cause no
cardinality assumptions.

This is a conditional assembly lemma, not an existence assertion for an
order-based approximation.
-/

open scoped Classical BigOperators

set_option maxHeartbeats 800000

namespace CFSApproximation

open SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

namespace VertexPartition17

/-- Transport a packing across graph equality and the unique finite-type instance. -/
def transport {F₁ F₂ : Fintype V} {A B : SimpleGraph V}
    (h : A = B) (Q : @Packing V F₁ A) : @Packing V F₂ B := by
  cases Subsingleton.elim F₁ F₂
  cases h
  exact Q

omit [Fintype V] [DecidableEq V] in
@[simp] lemma transport_residual {F₁ F₂ : Fintype V} {A B : SimpleGraph V}
    (h : A = B) (Q : @Packing V F₁ A) :
    @Packing.residual V F₂ B (@transport V F₁ F₂ A B h Q) = @Packing.residual V F₁ A Q := by
  cases Subsingleton.elim F₁ F₂
  cases h
  rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma transport_card {F₁ F₂ : Fintype V} {A B : SimpleGraph V}
    (h : A = B) (Q : @Packing V F₁ A) :
    (@Packing.pieces V F₂ B (@transport V F₁ F₂ A B h Q)).card =
      (@Packing.pieces V F₁ A Q).card := by
  cases Subsingleton.elim F₁ F₂
  cases h
  rfl

/-- The actual induced block, now as a subgraph of the original graph. -/
def block (G : SimpleGraph V) (B : Finset V) : G.Subgraph :=
  (⊤ : G.Subgraph).induce (B : Set V)

omit [Fintype V] [DecidableEq V] in
@[simp] lemma block_coe (G : SimpleGraph V) (B : Finset V) :
    (block G B).coe = G.induce (B : Set V) :=
  (G.induce_eq_coe_induce_top (B : Set V)).symm

/-- View a packing of the literal induced graph as a packing of `block.coe`. -/
noncomputable def onBlock {G : SimpleGraph V} {B : Finset V}
    (Q : Packing (G.induce (B : Set V))) : Packing (block G B).coe :=
  transport (block_coe G B).symm Q

omit [DecidableEq V] in
@[simp] lemma onBlock_residual {G : SimpleGraph V} {B : Finset V}
    (Q : Packing (G.induce (B : Set V))) : (onBlock Q).residual = Q.residual :=
  transport_residual _ _

omit [DecidableEq V] in
@[simp] lemma onBlock_card {G : SimpleGraph V} {B : Finset V}
    (Q : Packing (G.induce (B : Set V))) : (onBlock Q).pieces.card = Q.pieces.card :=
  transport_card _ _

omit [Fintype V] in
lemma block_edgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    (block G B).edgeSet = (SparseCutPartition21.insideEdges G B : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with
  | _ v w => simp [block, SparseCutPartition21.mem_insideEdges]

/-- The cut graph is left wholly unpaid. -/
def cutGraph (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) :
    SimpleGraph V :=
  G \ ⨆ B : P.parts, (block G B.val).spanningCoe

lemma cutGraph_le (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V)) :
    cutGraph G P ≤ G := sdiff_le

lemma cutGraph_edgeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V)) :
    (cutGraph G P).edgeSet = (SparseCutPartition21.removedEdges G P : Set (Sym2 V)) := by
  ext e
  simp only [cutGraph, edgeSet_sdiff, edgeSet_iSup, Subgraph.edgeSet_spanningCoe,
    block_edgeSet, SparseCutPartition21.removedEdges, SparseCutPartition21.insideEdges_univ,
    Finset.coe_sdiff, coe_edgeFinset, Set.mem_sdiff, Set.mem_iUnion,
    Finset.mem_coe, Finset.mem_biUnion, Subtype.exists, exists_prop]

lemma block_pairwise (G : SimpleGraph V) (P : Finpartition (Finset.univ : Finset V))
    {B C : P.parts} (hBC : B ≠ C) :
    Disjoint (block G B.val).edgeSet (block G C.val).edgeSet := by
  rw [block_edgeSet, block_edgeSet, Finset.disjoint_coe]
  exact SparseCutPartition21.pairwiseDisjoint_insideEdges G P B.property C.property
    (fun h => hBC (Subtype.ext h))

lemma block_disjoint_cut (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) (B : P.parts) :
    Disjoint (block G B.val).edgeSet (cutGraph G P).edgeSet := by
  rw [cutGraph, edgeSet_sdiff, edgeSet_iSup]
  apply Set.disjoint_left.mpr
  intro e heB heC
  apply heC.2
  exact Set.mem_iUnion.mpr ⟨B, by simpa only [Subgraph.edgeSet_spanningCoe] using heB⟩

lemma cutGraph_union_blocks (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    (cutGraph G P).edgeSet ∪ (⋃ B : P.parts, (block G B.val).edgeSet) = G.edgeSet := by
  simp only [cutGraph, edgeSet_sdiff, edgeSet_iSup, Subgraph.edgeSet_spanningCoe]
  apply Set.sdiff_union_of_subset
  exact Set.iUnion_subset fun B => (block G B.val).edgeSet_subset

end VertexPartition17

namespace Packing

open VertexPartition17

/-- Glue native packings of the induced blocks of a genuine vertex partition.
The residual consists of all cut edges together with the embedded local residuals. -/
noncomputable def glueVertexPartition (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (Q : (B : P.parts) → Packing (G.induce (B.val : Set V))) : Packing G where
  residual := cutGraph G P ⊔ ⨆ B : P.parts, residualLift (onBlock (Q B))
  residual_le := sup_le (cutGraph_le G P) (iSup_le fun B =>
    (residualLift_le (onBlock (Q B))).trans (block G B.val).spanningCoe_le)
  pieces := Finset.univ.biUnion fun B : P.parts =>
    (onBlock (Q B)).pieces.image Subgraph.coeSubgraph
  good := by
    intro A hA
    obtain ⟨B, _, hA⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hA
    exact good_flatten ((onBlock (Q B)).good J hJ)
  pairwise := by
    intro A hA C hC hne
    obtain ⟨B, _, hAB⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨D, _, hCD⟩ := Finset.mem_biUnion.mp hC
    by_cases hBD : B = D
    · subst D
      exact local_pairwise (onBlock (Q B)) hAB hCD hne
    · obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hAB
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hCD
      exact (block_pairwise G P hBD).mono
        (flatten_edgeSet_subset A) (flatten_edgeSet_subset C)
  disjoint := by
    intro A hA
    obtain ⟨B, _, hAB⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨A, hLocal, rfl⟩ := Finset.mem_image.mp hAB
    apply Set.disjoint_left.mpr
    intro e heA heR
    simp only [edgeSet_sup, edgeSet_iSup, Set.mem_union, Set.mem_iUnion] at heR
    rcases heR with heCut | ⟨D, heD⟩
    · exact Set.disjoint_left.mp (block_disjoint_cut G P B)
        (flatten_edgeSet_subset A heA) heCut
    · by_cases hBD : B = D
      · subst D
        exact Set.disjoint_left.mp (local_disjoint (onBlock (Q B)) hLocal) heA heD
      · exact Set.disjoint_left.mp (block_pairwise G P hBD)
          (flatten_edgeSet_subset A heA) (residualLift_edgeSet_subset (onBlock (Q D)) heD)
  cover := by
    ext e
    constructor
    · rintro (heR | heA)
      · simp only [edgeSet_sup, edgeSet_iSup, Set.mem_union, Set.mem_iUnion] at heR
        rcases heR with heCut | ⟨B, heB⟩
        · exact edgeSet_mono (cutGraph_le G P) heCut
        · exact (block G B.val).edgeSet_subset
            (residualLift_edgeSet_subset (onBlock (Q B)) heB)
      · obtain ⟨A, _, heA⟩ := Set.mem_iUnion₂.mp heA
        exact A.edgeSet_subset heA
    · intro he
      rw [← cutGraph_union_blocks G P] at he
      rcases he with heCut | heB
      · left
        simp only [edgeSet_sup, edgeSet_iSup, Set.mem_union, Set.mem_iUnion]
        exact Or.inl heCut
      · obtain ⟨B, heB⟩ := Set.mem_iUnion.mp heB
        rw [← local_cover (onBlock (Q B))] at heB
        rcases heB with heR | heA
        · left
          simp only [edgeSet_sup, edgeSet_iSup, Set.mem_union, Set.mem_iUnion]
          exact Or.inr ⟨B, heR⟩
        · right
          obtain ⟨A, hA, heA⟩ := Set.mem_iUnion₂.mp heA
          exact Set.mem_iUnion₂.mpr ⟨Subgraph.coeSubgraph A,
            Finset.mem_biUnion.mpr ⟨B, Finset.mem_univ B, Finset.mem_image.mpr ⟨A, hA, rfl⟩⟩,
            heA⟩

/-- No multiplication by the number of blocks and no injectivity assumption on
finite images is needed for the paid-piece count. -/
lemma glueVertexPartition_card_le (G : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V))
    (Q : (B : P.parts) → Packing (G.induce (B.val : Set V))) :
    (glueVertexPartition G P Q).pieces.card ≤ ∑ B : P.parts, (Q B).pieces.card := by
  calc
    _ ≤ ∑ B : P.parts, ((onBlock (Q B)).pieces.image Subgraph.coeSubgraph).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ B : P.parts, (onBlock (Q B)).pieces.card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := by simp only [onBlock_card]

/-- The exact residual edge set: all removed cuts and all actual embedded local
residuals, with no invented edge and no deletion of any cut edge. -/
lemma glueVertexPartition_residual_edgeSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V))
    (Q : (B : P.parts) → Packing (G.induce (B.val : Set V))) :
    (glueVertexPartition G P Q).residual.edgeSet =
      (SparseCutPartition21.removedEdges G P : Set (Sym2 V)) ∪
        ⋃ B : P.parts,
          Sym2.map (Subtype.val : ↥(B.val : Set V) → V) '' (Q B).residual.edgeSet := by
  change (cutGraph G P ⊔ ⨆ B : P.parts, residualLift (onBlock (Q B))).edgeSet = _
  simp only [edgeSet_sup, edgeSet_iSup, cutGraph_edgeSet, residualLift_edgeSet,
    onBlock_residual]
  rfl

lemma removedEdges_subset_glueVertexPartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V))
    (Q : (B : P.parts) → Packing (G.induce (B.val : Set V))) :
    (SparseCutPartition21.removedEdges G P : Set (Sym2 V)) ⊆
      (glueVertexPartition G P Q).residual.edgeSet := by
  rw [glueVertexPartition_residual_edgeSet]
  exact Set.subset_union_left

lemma glueVertexPartition_residual_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V))
    (Q : (B : P.parts) → Packing (G.induce (B.val : Set V))) :
    (glueVertexPartition G P Q).residual.edgeFinset.card ≤
      (SparseCutPartition21.removedEdges G P).card +
        ∑ B : P.parts, (Q B).residual.edgeFinset.card := by
  rw [← edgeSet_ncard, glueVertexPartition_residual_edgeSet]
  calc
    _ ≤ (SparseCutPartition21.removedEdges G P : Set (Sym2 V)).ncard +
        (⋃ B : P.parts,
          Sym2.map (Subtype.val : ↥(B.val : Set V) → V) '' (Q B).residual.edgeSet).ncard :=
      Set.ncard_union_le _ _
    _ ≤ (SparseCutPartition21.removedEdges G P).card +
        ∑ B : P.parts,
          (Sym2.map (Subtype.val : ↥(B.val : Set V) → V) '' (Q B).residual.edgeSet).ncard := by
      rw [Set.ncard_coe_finset]
      exact Nat.add_le_add_left (Set.ncard_iUnion_le_of_fintype _) _
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro B _
      rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        edgeSet_ncard]

/-- Existential form of the conditional vertex-partition gluing interface. -/
theorem exists_glueVertexPartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset V))
    (Q : (B : P.parts) → Packing (G.induce (B.val : Set V))) :
    ∃ R : Packing G,
      R.pieces.card ≤ ∑ B : P.parts, (Q B).pieces.card ∧
      R.residual.edgeFinset.card ≤ (SparseCutPartition21.removedEdges G P).card +
        ∑ B : P.parts, (Q B).residual.edgeFinset.card :=
  ⟨glueVertexPartition G P Q, glueVertexPartition_card_le G P Q,
    glueVertexPartition_residual_card_le G P Q⟩

end Packing

/-- The actual induced-block vertex types sum to the original vertex count. -/
lemma sum_card_parts_univ (P : Finpartition (Finset.univ : Finset V)) :
    (∑ B : P.parts, Fintype.card (B.val : Set V)) = Fintype.card V := by
  simpa [Fintype.card_sigma] using Fintype.card_congr P.equivSigmaParts.symm

lemma sum_card_parts_univ_real (P : Finpartition (Finset.univ : Finset V)) :
    (∑ B : P.parts, (Fintype.card (B.val : Set V) : ℝ)) = (Fintype.card V : ℝ) := by
  exact_mod_cast sum_card_parts_univ P

/-- A vertex partition never increases the sum of squared block orders. -/
lemma sum_sq_card_parts_univ_le (P : Finpartition (Finset.univ : Finset V)) :
    (∑ B : P.parts, (Fintype.card (B.val : Set V) : ℝ) ^ 2) ≤
      (Fintype.card V : ℝ) ^ 2 := by
  calc
    _ ≤ (∑ B : P.parts, (Fintype.card (B.val : Set V) : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)
    _ = _ := by rw [sum_card_parts_univ_real]

end CFSApproximation
