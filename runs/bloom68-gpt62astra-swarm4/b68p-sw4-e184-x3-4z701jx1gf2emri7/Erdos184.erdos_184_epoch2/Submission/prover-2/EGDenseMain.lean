import Submission.EGDenseOracle
import Submission.EGDenseAssemble

/-!
# Uniform dense-expander bound

This reduction is uniform in the ambient finite type. Its path-decomposition and bipartite
inputs are supplied by the purely combinatorial modules.
-/

namespace Erdos184.EG

universe u
open SimpleGraph

open scoped Classical in
theorem dense_cost_of_paths_bip :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      Fintype.card V ≤ T ^ 100 → EGRoute.Expands G (T ^ 95) →
      (∀ H : SimpleGraph V, PathBound H) → BipBound G → cost G.edgeFinset ≤ 48 * Fintype.card V := by
  obtain ⟨T₀, hT₀, horacle⟩ := EGRoute.exists_route_oracle.{u}
  refine ⟨T₀, ?_⟩
  intro T hT V _ G hn hex hp hb
  obtain ⟨c, hc⟩ := horacle T hT G hn hex
  exact Nat.sInf_le (s := {k | Admits G.edgeFinset k})
    (dense_assemble_48 G (hT₀.trans hT) hn c hc (hp _) hb)

end Erdos184.EG
