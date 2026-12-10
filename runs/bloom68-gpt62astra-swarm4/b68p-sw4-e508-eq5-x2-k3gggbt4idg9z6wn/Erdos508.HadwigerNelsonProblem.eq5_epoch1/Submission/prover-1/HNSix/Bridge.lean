import Submission.HNSix.Weights
import Submission.HNSix.Realize
import Submission.HNSix.LeafArc

/-! Passage from an arbitrary five-coloring to regular closed color supports. -/
namespace HNSix

/-- No regularity is assumed of the original function `c`. -/
theorem cover_of_arbitrary_color (c : ℂ → Hue)
    (hc : ∀ x y, dist x y = 1 → c x ≠ c y) : ∃ F, IsFiveCover F := by
  obtain ⟨μ, hp, -, ht, hr⟩ := exists_invariant_law c hc
  let _ := hp
  obtain ⟨w⟩ := weightField_of_invariant μ ht hr
  obtain ⟨d, hm, hd⟩ := w.realize
  exact cover_of_aemeasurable_color_ae d hm.aemeasurable hd

end HNSix
