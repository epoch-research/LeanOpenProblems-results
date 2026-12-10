import Submission.Saturate
import Submission.SparseInduction
import Submission.BipartiteRaw

/-! # Reduction of linear cycle decomposition to one dense marked step -/
universe u
namespace EG

theorem linear_of_marked {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {A K : ℕ}
    (hmarked : MarkedBound.{u} a A K) :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fits G (C * Fintype.card V) := by
  have hb : BipBound.{u} 2 := @bipartite_decomposition.{u}
  obtain ⟨C,hC⟩ := lightPeel_of_marked ha0 ha1 hb hmarked
  exact linear_of_lightPeel ha1 hC

end EG
