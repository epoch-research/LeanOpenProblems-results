import Submission.RollWorldBudget30
import Submission.StageKeys13

/-! # Source-list entropy of the selected world

Both estimates use actual integer endpoints and hence work with every finite mask horizon (the
candidate image is `Model.src24` in the graph-testing module).
-/

namespace Erdos66.Roll.World9
open Filter Finset
variable {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)

/-- The compressed good-graph source estimate and the uncompressed rare-graph source estimate
on a single shared clock demand. The raw half actually needs no entropy demand. -/
lemma vertex_entropy13 (hs : w.sat (Budget30.stageGood C)) :
    ∀ᶠ v : ℕ in atTop,
      (∀ r ≤ v, v ≤ r + 1 → ∀ n s keep (E : Finset (ℕ × ℕ)), E ⊆ w.M.pairs n r s keep →
        (((E.image (fun e ↦ w.M.key r e.1)).card : ℝ) ≤ Real.exp (8 * Real.log (w.M.L v)))) ∧
      (∀ n < w.M.N (v+1), ∀ r (E : Finset (ℕ × ℕ)), E ⊆ antidiagonal n →
        (((E.image (fun e ↦ w.M.key r e.1)).card : ℝ) ≤ Real.exp (2 * Real.log (w.M.N v)))) :=
  (w.M.stage_src_good w.rates (w.tag_budget30 hs)).and (w.M.stage_src_raw w.rates)

end Erdos66.Roll.World9

#print axioms Erdos66.Roll.World9.vertex_entropy13
