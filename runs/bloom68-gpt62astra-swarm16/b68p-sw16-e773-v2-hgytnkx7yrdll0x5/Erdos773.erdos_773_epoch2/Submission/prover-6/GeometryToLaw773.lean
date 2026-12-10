import Submission.RayRule773
import Submission.MatchRayChain773

/-! The geometric inverse on the two selected hosts, at the scales of the matched-row law. -/
namespace Erdos773.MatchBudgetLaw
open Filter

set_option exponentiation.threshold 2048 in
/-- One slow output budget works eventually for every pair of hosts selected at that index. -/
theorem rayRule {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    RayRule M (fun k => M k ^ 998) (fun k => M k ^ 1000) := by
  intro C hC
  obtain ⟨B, hB, h⟩ := RayPacket.geom_rule hM hC
  refine ⟨B, hB, h.mono ?_⟩
  intro k geom Yp Ym S hYp _ hp hm _ _
  exact geom Yp Ym S hYp hp hm

set_option exponentiation.threshold 2048 in
/-- Apply the same geometric theorem to the reindexed short scales. The budgets may depend on `s`. -/
theorem rayRule_subseq {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) (s : ℕ → ℕ) (hs : StrictMono s) :
    RayRule (M ∘ s) ((fun k => M k ^ 998) ∘ s) ((fun k => M k ^ 1000) ∘ s) :=
  rayRule (hM.comp hs.tendsto_atTop)

end Erdos773.MatchBudgetLaw
