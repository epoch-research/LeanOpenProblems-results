import Submission.Proof.GibbsMarginals

/-! User entry point. Both packs and the one coherent factor family are outputs
of the unconditional actual-square construction. No original-conjecture claim. -/
namespace Gibbs713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
noncomputable section

/-- One unconditional theorem returning the full positive product completion,
its coordinate multipliers and sharp mass charge, and the paid normalized
residual with the SAME physical factors and the SAME frozen pair relation. -/
theorem exists_actual_construction_and_paid_residual (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset (Sym2 V)) (w0 : SquareWeight G) {b : ℝ} (hb : 0 < b)
    (hcap : ∀ q ∈ allowedSquares G B, w0.weight q ≤ b)
    (h0 : ∀ q ∈ squares G, q ∉ allowedSquares G B → w0.weight q = 0)
    (hpos : ∀ e ∈ G.edgeFinset, 0 < w0.edgeLoad e)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    ∃ p : ActualProduct G (allowedSquares G B) b w0,
      ∃ R : NormalizedResidual G B b w0 a c, R.factor = p.factor := by
  obtain ⟨p⟩ := exists_frozen_bounded_product G B w0 hb hcap h0 hpos
  obtain ⟨R,he⟩ := p.exists_paid_residual a c ha hc
  exact ⟨p,R,he⟩

end
end Gibbs713
