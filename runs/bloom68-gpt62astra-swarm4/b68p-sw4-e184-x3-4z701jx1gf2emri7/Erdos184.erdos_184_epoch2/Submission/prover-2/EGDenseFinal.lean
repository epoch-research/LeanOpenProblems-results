import Submission.BipCost
import Submission.BipPaths
import Submission.EGDenseMain
import Submission.EGPathInput

/-!
# A uniform linear cost bound for dense expanders
-/

namespace Erdos184.EG

universe u

open scoped Classical in
/-- A sufficiently expanding graph on at most `T ^ 100` vertices has cost at most
`48` times its number of vertices. -/
theorem dense_cost :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ T ^ 100 → EGRoute.Expands G (T ^ 95) →
      cost G.edgeFinset ≤ 48 * Fintype.card V := by
  obtain ⟨T₀, h⟩ := dense_cost_of_paths_bip.{u}
  refine ⟨T₀, ?_⟩
  intro T hT V _ G hn hex
  exact h T hT G hn hex
    (fun H ↦ pathBound_of_supported_paths H Erdos184.Bip.paths_of_edges)
    (bipBound_of_supported_cost G Erdos184.Bip.bip_cost)

end Erdos184.EG
