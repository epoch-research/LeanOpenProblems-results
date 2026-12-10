import Submission.ResidualFE31
import Submission.PortAdapter29
import Submission.WCoarseF13

/-! # Residual wedge bound for the WPeak compiler graph -/

open Filter Finset

namespace Erdos713.WPeak

open Classical in
/-- A bounded symmetric list at each vertex captures all but `ε n²` residual wedges
in bounded-degree `F m hm`-free graphs of sufficiently large order. -/
theorem eventual_residual (m : ℕ) (hm : 3 ≤ m) {K : ℝ} (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), (F m hm).Free G →
      (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(BundleCap.residualWedges G T 4) : ℝ) ≤ ε * (n : ℝ)^2 := by
  refine Residual31.eventually_residual (F m hm) (@WPattern.Inc m) (WPattern.slot hm)
    (fun _ _ _ ↦ WPattern.slot_eq hm) (PortGraph.bipartite _ _) (PortGraph.graph_in_reservoir _ _)
    (h := Fintype.card (PortGraph.Vert (WPattern.Point m) (WPattern.Line m) m))
    Fintype.card_pos hK ?_ ε hε
  intro ρ hρ
  filter_upwards [Coarse.coarse_F m hm ρ K hρ hK] with n hn G hf hd
  exact (hn G hf hd).le

end Erdos713.WPeak
