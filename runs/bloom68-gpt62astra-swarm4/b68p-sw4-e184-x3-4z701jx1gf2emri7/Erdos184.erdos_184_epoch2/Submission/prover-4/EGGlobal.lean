import Submission.BERound
import Submission.BESepSeparator
import Submission.BESplitBanks
import Submission.EGBackupLedger
import Submission.EGOracleComplete
import Submission.EGSpecBridge

/-! # From the bank estimates to the linear edge-decomposition theorem -/

namespace Erdos184

universe u

private theorem extraction_uniform : ∃ T₀ : ℕ, ∀ {V : Type u} [Fintype V], EG.Extracts V T₀ := by
  apply BackupExtraction.extracts_of_helpers
  · intro V _ E S k
    exact BagPeel.bag_of_separator BackupExtraction.hasSeparator E S k
  · exact @BackupExtraction.split_banks

open scoped Classical in
/-- Uniformly for finite graphs, the edge set can be partitioned into linearly many simple cycles
and singleton edges. -/
theorem linear_decomposition : ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition D ∧ D.card ≤ C * Fintype.card V := by
  classical
  obtain ⟨Ta, hA⟩ := extraction_uniform.{u}
  obtain ⟨Td, hD⟩ := DenseLocal.denseBound.{u}
  obtain ⟨Cc, Tc, hC⟩ := CompressDone.uniform.{u}
  obtain ⟨C, hb⟩ := EG.BackupLedger.linear_of_oracles @hA @hD @hC
  refine ⟨C, ?_⟩
  intro V _ G
  have hl : EG.Loopless G.edgeFinset := fun v hv ↦ G.loopless.irrefl v (SimpleGraph.mem_edgeFinset.mp hv)
  have hs : EG.Supported G.edgeFinset Finset.univ := fun _ _ _ _ ↦ Finset.mem_univ _
  have hc := hb Finset.univ G.edgeFinset hl hs
  rw [Finset.card_univ] at hc
  exact EG.admits_to_subgraphs G ((EG.cost_admits G.edgeFinset).mono hc)

end Erdos184
