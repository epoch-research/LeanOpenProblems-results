import Submission.SortedBridge
import Submission.RealGaugeMarks

/-! The additive branch of the sorted bridge, using the ordinary realization in `Diagram.Ordinary`. -/

namespace Erdos104.SortedBridge

/-- The real static quota supplies a uniform threshold for ordinary additively tagged diagrams. -/
theorem tagged_of_static.{u,v,w,t} (H : AdditiveStatic.StaticQuota ℝ) (s : ℕ) :
    ∃ U, TaggedQuota.{u,v,w,t} s U := by
  obtain ⟨U, hU⟩ := RealGauge.sorted_quota H s
  refine ⟨U, ?_⟩
  intro L Γ I E _ _ _ _ D P hc hN
  obtain ⟨f, hf⟩ := hc
  exact hU D P.p P.q P.p_inj P.q_inj P.hit f hf (Additive Γˣ) hN

end Erdos104.SortedBridge
