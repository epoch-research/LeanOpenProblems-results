import Submission.CKCleanCore
import Submission.CKHeavy

/-! # Uniform clean path families in model-free near-regular graphs -/

open SimpleGraph
namespace Erdos571.CK
universe u v

theorem clean_ready {U : Type u} [Fintype U] (H : SimpleGraph U) (c : U → Bool)
    (l K : ℕ) (hK : 0<K) :
    ∃ L d₀ : ℕ, ∀ {V : Type v} [Fintype V] [Nonempty V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d → (∀v, d≤G.degree v ∧ G.degree v≤K*d) →
      G.IsBipartite → (¬Nonempty (AnchorModel H c l G)) → Ready G l d L :=
  clean_ready_of_sparse l K hK (fun G ↦ Nonempty (AnchorModel H c l G))
    (fun j C L hj hjl hC hL ↦ heavy_sparse H c l j K C L hj hjl hK hC hL)

end Erdos571.CK
