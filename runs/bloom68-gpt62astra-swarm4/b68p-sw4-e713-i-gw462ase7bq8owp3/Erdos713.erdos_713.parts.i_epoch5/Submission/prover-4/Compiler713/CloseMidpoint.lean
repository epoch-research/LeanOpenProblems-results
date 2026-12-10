import Submission.Compiler713.MidpointEndgame
import Submission.Compiler713.EndBridge
import Submission.Compiler713.ContractEnd

/-! Final adapter from the two finite graph endpoints to the analytic selector. -/
open E713.Cluster SimpleGraph Filter
open scoped Classical
namespace Compiler713.Bare

set_option exponentiation.threshold 4096

theorem fin_exclusion_of_end_data : FinMidpointExclusion endTau := by
  classical
  intro D hD
  obtain ⟨M, H⟩ := end_data_uniform_of_degrees.{0} D hD
  refine ⟨M, ?_⟩
  intro m G k free hm upper lower hk order peak
  obtain ⟨r, Y, bag, cross, rob, hr, he, hlo, hhi⟩ := H G k free
    (by simpa only [Fintype.card_fin] using hm)
    (by simpa only [nV, Fintype.card_fin] using upper)
    (by simpa only [nV, Fintype.card_fin] using lower) hk
    (by simpa only [nV, Fintype.card_fin, EndOrder] using order)
    (by simpa only [nV, Fintype.card_fin, volume] using peak)
  exact contract_dip G Y bag free cross rob k hr he hlo hhi

theorem not_all_pure_powers_at_midpoint :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
          (fun n ↦ c * (n : ℝ)^α)) :=
  disproof_of_midpoint_exclusion (τ := endTau) extremal_dyadic (by norm_num [endTau]) fin_exclusion_of_end_data
    singletonIso singleton_bipartite two_le_singleton_edges

end Compiler713.Bare
