import Submission.OwnedInitialStage19
import Submission.OwnedFinalLedger20

/-!
# The actual initial-stage family in the physical-footprint convention

This only converts the native partial family already proved by stage 19. The
reservoir and the original graph are unchanged. In particular this is not an
assertion of a decomposition of the whole original graph.
-/

namespace OwnedCanonicalLedger20

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {q : ℕ} {O : OwnedOrientation23.Ownership G}
  (R : OwnedReservoir.Reservoir q O) (k : ℕ)

open Classical in
/-- The exact original reserve / initial payment / eligible partition. -/
theorem initial_partition :
    OwnedFinalLedger20.Partition3 G.edgeFinset
      (OwnedInitialStage19.reserved R).edgeFinset
      (OwnedInitialStage19.paid R k).edgeFinset
      (OwnedInitialStage19.eligible R k).edgeFinset :=
  OwnedFinalLedger20.partition3_of_graphs _ _ _ _
    (OwnedInitialStage19.disjoint_reserved_paid R k)
    (OwnedInitialStage19.disjoint_reserved_eligible R k)
    (OwnedInitialStage19.disjoint_paid_eligible R k)
    (OwnedInitialStage19.partition R k)

open Classical in
/-- Stage 19's actual native singleton family, expressed using the final
assembler's goodness and physical footprint. The existing reservoir budget
alone pays for the bad original-degree vertices; no new budget is assumed. -/
theorem exists_initial_family_with_footprint :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, GlobalDecomposition26.Good H.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      GlobalDecomposition26.footprint D = (OwnedInitialStage19.paid R k).edgeFinset ∧
      D.card ≤ (OwnedSpokeScales.degreeBound k + 4) * Fintype.card V := by
  obtain ⟨D, hg, hd, hc, _, hb, _⟩ := OwnedInitialStage19.exists_initial_family R k
  refine ⟨D, fun H hH => Or.inr (hg H hH), hd, ?_, hb⟩
  apply Finset.coe_injective
  simpa only [GlobalDecomposition26.coe_footprint, SimpleGraph.coe_edgeFinset] using hc

open Classical in
/-- The same partial-family endpoint in the real-valued billing convention. -/
theorem exists_initial_family_with_footprint_real :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, GlobalDecomposition26.Good H.coe) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) ∧
      GlobalDecomposition26.footprint D = (OwnedInitialStage19.paid R k).edgeFinset ∧
      (D.card : ℝ) ≤ ((OwnedSpokeScales.degreeBound k : ℝ) + 4) *
        (Fintype.card V : ℝ) := by
  obtain ⟨D, hg, hd, hf, hb⟩ := exists_initial_family_with_footprint R k
  refine ⟨D, hg, hd, hf, ?_⟩
  exact_mod_cast hb

end OwnedCanonicalLedger20
