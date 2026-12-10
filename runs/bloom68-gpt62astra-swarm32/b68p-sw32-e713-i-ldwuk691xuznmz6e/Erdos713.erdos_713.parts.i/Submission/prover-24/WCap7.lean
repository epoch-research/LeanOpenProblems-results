import Submission.WCapCore7
import Submission.RoughPack30
import Submission.WResidual31

/-! # Fine codegree and residual wedge bounds for the compiled graph -/

open Filter Finset SimpleGraph
open scoped Classical

namespace Erdos713.WCap7

theorem eventually_residual {m : ℕ} (hm : 3 ≤ m) {K : ℝ} (hK : 0 < K)
    (ε : ℝ) (hε : 0 < ε) : ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (WPeak.F m hm).Free G → (∀ v, (G.degree v : ℝ) ≤ K * Real.sqrt n) →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(BundleCap.residualWedges G T 4) : ℝ) ≤ ε * (n:ℝ)^2 :=
  WPeak.eventual_residual m hm hK ε hε

theorem eventually_tail {m : ℕ} (hm : 3 ≤ m) {K : ℝ} (hK : 0 < K)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (WPeak.F m hm).Free G → (∀ v, (G.degree v : ℝ) ≤ K * Real.sqrt n) →
      (QuotTail.tailMass G.Adj (4*m+4) : ℝ) ≤ ε * (n:ℝ)^2 :=
  of_rules hm hK
    (fun δ hδ ↦ (Coarse.coarse_F m hm δ K hδ hK).mono fun _ hn G hf hd ↦ (hn G hf hd).le)
    (eventually_residual hm hK) (RoughPack.clean_rough hK (labels m) m) ε hε

end Erdos713.WCap7
