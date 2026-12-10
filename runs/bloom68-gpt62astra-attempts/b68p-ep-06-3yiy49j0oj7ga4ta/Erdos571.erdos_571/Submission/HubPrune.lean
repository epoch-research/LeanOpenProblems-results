import Submission.HubPruneLight
import Submission.HubHeavy
import Submission.HubRichPlace

/-! Assembly only: the pruning proof in `HubPruneLight` takes heavy sparsity as
its argument. The separate heavy producer and reservoir placement now supply it. -/

namespace Hub

/-- A placement-free almost-regular bipartite graph retains many ordered
`m+3`-edge simple paths in a hereditary family with bounded short fibers. -/
theorem many_light {I E : Type} [Fintype I] [Fintype E] (D : Diagram I E) (m K : ℕ) :
    ∃ L d₀ c : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      d₀ ≤ d → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → G.IsBipartite →
      ¬ Nonempty (Placement G D m) → ∃ F : Family V, Valid F G ∧ Hered F ∧ Bounded F (m+2) L ∧
        Fintype.card V * d^(m+3) ≤ c*(F (m+3)).card := by
  apply many_light_of_heavy_sparse D m K
  intro j L C hj hjm
  obtain ⟨M,Δ₀,sparse⟩ := heavy_sparse_reservoir D m j L C hj hjm
  refine ⟨M,Δ₀,?_⟩
  intro V _ G _ Δ hΔ hg hb hn
  exact sparse G Δ hΔ hg hb (fun ⟨R⟩ => hn (R.placement hj hjm))

end Hub
