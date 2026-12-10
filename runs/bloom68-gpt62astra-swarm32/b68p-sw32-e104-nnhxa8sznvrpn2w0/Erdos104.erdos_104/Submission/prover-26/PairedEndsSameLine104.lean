import Submission.CleanStatic104
import Submission.PairedEndsLineSites104

/-! # The unconditional true same-line endpoint on any subset of clean twin marks -/
namespace Erdos104.PairedEnds
open Finset Filter CleanTwin
open scoped Affine EuclideanGeometry

/-- There need not be any line condition at the other sites or any support on the
third role. No twin or opposite injectivity, no deletion, and no `ThreeEstimate`. -/
theorem sameLineMarks (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (m : Marks), m.Budget n → m.Proper →
    ∀ S ⊆ m.sites, ∀ x y : ℝ², x ≠ y →
    (∀ q ∈ S, m.a q ∈ line[ℝ,x,y] ∧ m.b q ∈ line[ℝ,x,y]) → k*S.card ≤ n^2 := by
  filter_upwards [sameLineSites k] with n H
  intro m hm hp S hs x y hxy line
  have size := hm.restrict hs
  apply H S id m.a m.b m.c x y hxy Function.injective_id.injOn size.1 size.2.1 size.2.2 line
  intro q hq
  exact ⟨m.ab_ne q (hs hq), (hp q (hs hq)).1, (hp q (hs hq)).2, m.unit_a q (hs hq),
    (dist_comm ..).trans (m.unit_b q (hs hq)), m.unit_c q (hs hq)⟩

end Erdos104.PairedEnds
