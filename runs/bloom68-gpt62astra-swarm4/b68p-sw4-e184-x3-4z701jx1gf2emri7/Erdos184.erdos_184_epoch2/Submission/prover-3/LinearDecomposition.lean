import Submission.BERound
import Submission.BESepSeparator
import Submission.BESplitBanks
import Submission.EGBackupLedger
import Submission.EGBankDense
import Submission.EGSpecBridge
import Submission.CompressOracleBridge
import Submission.CompressCharge
import Submission.CompressSchedule

/-!
# Linear cycle decomposition

We track the minimum number of edge-disjoint cycles and singleton edges.  The dense-bank
bound, scale-by-scale extraction, and large-peak compression give the uniform estimate
through `BackupLedger.linear_of_oracles`.  This file combines those three results.
-/

namespace Erdos184.Local
open Finset

private theorem lift_of_dense {V : Type*} [Fintype V] {C T₀ : ℕ} (hD : DenseLocal V C T₀) :
    LiftEstimate V (16*C) (max T₀ 1024) := by
  classical
  intro T hT k b U R supp coreLoop loop rSupp exp size cores away mass weak p q0
  have ht : 1024 ≤ T := (le_max_right _ _).trans hT
  have h₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  let q : PulledPacking p.stars.R2 U p.owners.W p.f q0 := pullPacking
    (fun v h => loop v (p.stars.sub h)) (fun x y h => rSupp x y (p.stars.sub h))
    p.safe.edge_inj p.safe.no_loop (fun x _ y _ => p.safe.mates x y) q0
  obtain ⟨batch⟩ := schedulePulled (b := b) q ht p.owners.sub
    (fun i v hv => (card_le_card (route_neighbors_mono Subset.rfl (subset_univ U) v)).trans
      (p.stars.degree i v hv)) size exp
  exact routedPackingCharge hD h₀ ht supp coreLoop loop exp size cores away mass weak p q0 q batch

end Erdos184.Local

namespace Erdos184.LinearDecomposition
open EG Finset Filter SimpleGraph
universe u

private theorem extraction : ∃ Ta : ℕ, ∀ {V : Type u} [Fintype V], Extracts V Ta := by
  apply BackupExtraction.extracts_of_helpers
  · intro V _ E S k
    exact BagPeel.bag_of_separator BackupExtraction.hasSeparator E S k
  · exact @BackupExtraction.split_banks

/-- A uniform absolute linear bound on every supported finite loopless edge set. -/
theorem linear_cost :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (S : Finset V) (E : Edges V),
      Loopless E → Supported E S → cost E ≤ C * S.card := by
  obtain ⟨Ta,ha⟩ := extraction.{u}
  obtain ⟨Td,hd⟩ := DenseLocal.denseBound.{u}
  apply BackupLedger.linear_of_oracles ha hd
    (Cc := max 4 (16*48)) (Tc := max 1024 (max Td 1024))
  intro V _
  exact compresses_of_lift (Local.lift_of_dense (denseLocal_of_denseBound hd))

open scoped Classical in
/-- The cost bound, expressed as an actual decomposition of any finite simple graph. -/
theorem decomposition :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph,
          (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C,hC⟩ := linear_cost.{u}
  refine ⟨fun n ↦ (C : ℝ) * n, ?_, ?_⟩
  · exact (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left _
  · intro V _ _ G
    classical
    have hc := hC (univ : Finset V) G.edgeFinset
      (fun v hv ↦ G.loopless.irrefl v (mem_edgeFinset.mp hv)) (fun _ _ _ _ ↦ mem_univ _)
    rw [card_univ] at hc
    obtain ⟨D,hs,hp,hn⟩ := admits_to_subgraphs G ((cost_admits _).mono hc)
    refine ⟨D,hs,hp,?_⟩
    change (D.card : ℝ) ≤ (C : ℝ) * (Fintype.card V : ℝ)
    exact_mod_cast hn

end Erdos184.LinearDecomposition
