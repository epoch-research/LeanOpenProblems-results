import Submission.RollFullGrid10
import Submission.GridClose19

/-! # Arbitrary precision of the actual near-pair density in realized worlds -/
namespace Erdos66.Roll.World9
open Filter

/-- All four full (unrestricted) modular means of adjacent epoch pairs are flat.
The world is the *same* world used for the chart/sign construction and sampling. -/
theorem density_close {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin) {ε : ℕ → ℝ}
    (h : w.sat (Norm10.stageGood ε)) : Near12.Full w.M w.G.width ε :=
  Near12.full_of_grid_close w.M w.G w.layout.left_eq w.layout.b_eq w.layout.k_eq h w.gridClose19

/-- The relative precision may be any positive tolerance chosen at the current width. -/
theorem enforce_full10 {C : ℕ} {pmin : ℕ → ℕ} (ε : ℕ → ℝ)
    (hε : ∀ᶠ d : ℕ in atTop, 0 < ε d) :
    Enforceable (fun (w : World9 C pmin) P => w.sat P) (fun w => Near12.Full w.M w.G.width ε) :=
  ⟨Norm10.stageGood ε, Norm10.stageGood_admissible ε hε, fun w h => w.density_close h⟩

end Erdos66.Roll.World9
#print axioms Erdos66.Roll.World9.enforce_full10
