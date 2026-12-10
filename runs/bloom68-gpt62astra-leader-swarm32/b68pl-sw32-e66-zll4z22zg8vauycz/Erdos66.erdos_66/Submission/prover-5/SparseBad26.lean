import Submission.WorldBad26
import Submission.Mass12

/-! World-level sparse density input to the weighted mean estimate. -/
namespace Erdos66.Roll.World9
open Filter Finset
variable {C : ℕ} {pmin : ℕ → ℕ}

lemma badCycle_eq_cycle26 (M : Model) (P n t s : ℕ) :
    BadMean26.badCycle M P n t s = Near12.cycle M P n t s (Near12.badLabel M n t s) := by
  classical
  unfold BadMean26.badCycle Near12.cycle
  apply congrArg Finset.card
  apply Finset.filter_congr; intro a _
  rfl

theorem sparse26 (w : World9 C pmin) (y : ℕ → ℝ) (hw : w.sat (BadMean26.stageGood y)) :
    Near12.Sparse w.M w.G.width y := by
  filter_upwards [w.bad_density_small y hw] with v hv
  intro t ht s hs n
  simpa only [Near12.density, ←badCycle_eq_cycle26] using hv t ht s hs n

theorem enforce_sparse26 {y : ℕ → ℝ} (hy : ∀ᶠ d in atTop, 0 < y d) :
    Enforceable (World9.sat (C:=C) (pmin:=pmin)) (fun w => Near12.Sparse w.M w.G.width y) :=
  ⟨_, BadMean26.stageGood_admissible hy, fun w hw => w.sparse26 y hw⟩

end Erdos66.Roll.World9
#print axioms Erdos66.Roll.World9.enforce_sparse26
