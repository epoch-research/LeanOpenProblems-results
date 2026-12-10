import Submission.EGSpecBridge
import Submission.EGDenseMain
import Submission.EGPathInput
import Submission.BipPaths
import Submission.BipCost

/-!
# A uniform cost bound for dense banks

The dense graph theorem uses a path partition and a bound for two-colored subgraphs.
`Bip.paths_of_edges` and `Bip.bip_cost` supply both. The bridge applies the resulting
bound on the support subtype at `W = T ^ 101`, preserving the coefficient `48`.
-/

namespace Erdos184.EG

universe u

/-- Above one uniform threshold, a dense bank on `S` has cost at most `48 * S.card`. -/
theorem denseBound_48 : ∃ T₀ : ℕ, ∀ {V : Type u} [Fintype V], DenseBound V 48 T₀ := by
  obtain ⟨W₀, hd⟩ := dense_cost_of_paths_bip.{u}
  refine ⟨max 2 W₀, ?_⟩
  intro V _
  apply denseBound_of_uniform_cost V
  intro W hW U _ G hn hex
  exact hd W hW G hn hex
    (fun H ↦ pathBound_of_supported_paths H Erdos184.Bip.paths_of_edges)
    (bipBound_of_supported_cost G Erdos184.Bip.bip_cost)

/-- The dense-bank oracle, with both constants chosen before the ambient finite type. -/
theorem exists_denseBound : ∃ C T₀ : ℕ, ∀ {V : Type u} [Fintype V], DenseBound V C T₀ :=
  ⟨48, denseBound_48.{u}⟩

end Erdos184.EG
