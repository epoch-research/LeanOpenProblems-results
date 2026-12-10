import Submission.EGOuter
import Submission.EGBagAssembly
import Submission.EGBanksDense

/-! # Final assembly with the contraction-and-lifting lemma -/
namespace Erdos184.EG

universe u

/-- It suffices to turn a uniform dense-bank bound into the uniform compression operation. -/
theorem graph_cost_of_compression
    (hc : ∃ C T₀ : ℕ, ∀ {U : Type u} [Fintype U], Compresses U C T₀) :
    ∃ K : ℕ, ∀ {U : Type u} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      open scoped Classical in cost G.edgeFinset ≤ K * Fintype.card U := by
  classical
  obtain ⟨C, Tc, hc⟩ := hc
  obtain ⟨Td, hd⟩ := denseBound_48.{u}
  obtain ⟨Te, he⟩ := extracts.{u}
  obtain ⟨K,hK⟩ := linear_cost_of_oracles hd hc he
  refine ⟨K, fun {U} _ _ G ↦ ?_⟩
  simpa only [Finset.card_univ] using hK Finset.univ G.edgeFinset (loopless_edgeFinset G)
    (supported_edgeFinset_univ G)

end Erdos184.EG
