import Submission.WPeak
import Submission.WCoarseWrap
import Submission.CoarseSeed20

/-! The coarse tail bound for `WPeak.F`. -/

open Filter
open scoped Classical

namespace Erdos713.Coarse

theorem eventual_F (m : ℕ) (hm : 3 ≤ m) (ε C : ℝ) (he : 0 < ε) (hc : 0 < C)
    (hs : DenseSeed (WPattern.Point m) (WPattern.Line m ⊕ Fin m)) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n), (WPeak.F m hm).Free G →
      (∀ a, (G.degree a : ℝ) ≤ C * Real.sqrt n) →
      (QuotTail.tailMass G.Adj
        (Fintype.card (PortGraph.Vert (WPattern.Point m) (WPattern.Line m) m)) : ℝ) < ε * n ^ 2 := by
  let : NeZero m := ⟨by omega⟩
  exact compiler_coarse hs WPattern.Inc (WPattern.slot hm)
    (hslot := fun _ _ _ => WPattern.slot_eq hm) he hc

/-- The coarse cap for `WPeak.F`, with the directional seed supplied internally. -/
theorem coarse_F (m : ℕ) (hm : 3 ≤ m) (ε C : ℝ) (he : 0 < ε) (hc : 0 < C) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n), (WPeak.F m hm).Free G →
      (∀ a, (G.degree a : ℝ) ≤ C * Real.sqrt n) →
      (QuotTail.tailMass G.Adj
        (Fintype.card (PortGraph.Vert (WPattern.Point m) (WPattern.Line m) m)) : ℝ) < ε * n ^ 2 := by
  exact eventual_F m hm ε C he hc (denseSeed20 _ _)

end Erdos713.Coarse
