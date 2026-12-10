import Submission.RichCoreTransfer14
import Submission.PruneBudget9
import Submission.MarkScale7

/-! Absolute additive pruning for the marked non-Fano graph, with no rich-packing
hypothesis. The page count is fixed at `2*d+3` before the host size tends to infinity. -/

namespace Erdos713.Mark
open Filter SimpleGraph E713.Packing Rich

private theorem nfSide_ends : ∀ (i : NFI) (s : Bool), decide (7 ≤ nfEnds i s) = s := by decide

open scoped Classical in
/-- The `pr` input of the marked-graph disproof at every `d`, with absolute loss `18`. -/
theorem markNF_pruneAt (d : ℕ) : PruneAt (fun _ G ↦ Book713.IsBookFree G (2*d+3)) d 18 := by
  let m := 2*d+3
  apply prune_at_of_no_rich m (fun _ G ↦ (MarkNF d).Free G)
  intro A hA
  let L : ℝ := (2*m+2 : ℕ)*(A+1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  filter_upwards [eventually_packed_contains (fun u : Fin 15 ↦ decide (7 ≤ u)) nfEnds nfSide_ends
    (d := d) (m := m) le_rfl hA.le hL] with n hn G hfree hΔ J C hJG hE P hC
  exact hfree (hn G J hΔ hJG hE P hC)

/-- The quantifier order expected directly by `no_power_of_prune_round_gap`. -/
theorem eventually_markNF_pruneAt :
    ∀ᶠ d : ℕ in atTop, PruneAt (fun _ G ↦ Book713.IsBookFree G (2*d+3)) d 18 :=
  Eventually.of_forall markNF_pruneAt

end Erdos713.Mark
