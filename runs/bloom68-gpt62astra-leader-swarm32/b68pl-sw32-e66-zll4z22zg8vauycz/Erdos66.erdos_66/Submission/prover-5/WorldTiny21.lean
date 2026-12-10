import Submission.RollWorld9
import Submission.RollTinyFar21
import Submission.RollStage5
import Submission.RollBudgets7

/-! # The very-remote test at the final rolling-world endpoint -/
namespace Erdos66.Roll.World9
open Filter Finset
variable {C : ℕ} {pmin : ℕ → ℕ}

/-- Exactly the `htiny` input of `Model.stageSolve5` for this world. -/
def TinyLaw21 (w : World9 C pmin) (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ v in atTop, ∀ B n, n ∈ Ico (w.M.N v) (w.M.N (v+1)) → n ≤ B →
    w.M.prob5 B (w.M.tinyHit5 n (ε (w.G.width v))) ≤ 4*Real.exp (-(4*Real.log (w.M.N v)))

theorem tinyLaw21 (w : World9 C pmin) (ε : ℕ → ℝ) (hε : ∀ᶠ d in atTop, 0 < ε d)
    (h : w.sat (Tiny21.stageGood ε)) : w.TinyLaw21 ε := by
  filter_upwards [w.M.eventually_orientedTinyPacket w.rates.mono ε (w.G.tendsto_width.eventually hε) h]
    with v hv
  intro B n hn _
  simpa only [Model.prob5, Model.tinyHit5, neg_mul] using hv B n (mem_Ico.mp hn).1 (mem_Ico.mp hn).2

theorem enforceable_tinyOf21 (ε : ℕ → ℝ) (hε : ∀ᶠ d in atTop, 0 < ε d) :
    Enforceable (@World9.sat C pmin) (fun w => w.TinyLaw21 ε) :=
  ⟨Tiny21.stageGood ε, Tiny21.stageGood_admissible ε, fun w h => w.tinyLaw21 ε hε h⟩

/-- No numerical, schedule, or geometry side hypotheses remain. -/
theorem enforceable_tiny21 : Enforceable (@World9.sat C pmin) (fun w => w.TinyLaw21 Budget7.precision) :=
  enforceable_tinyOf21 Budget7.precision ((eventually_gt_atTop (0:ℕ)).mono fun _ hd => Budget7.precision_pos hd)

end Erdos66.Roll.World9
