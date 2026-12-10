import Submission.Proof66.Work66.Stage
import Submission.Proof66.Work66.Pair
/-! Annealed masses and the intermediate range of older summands. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset
namespace E66.Layout
variable (L : Layout)
def cellMass (w : ℕ → ℝ) (i h : ℕ) := w (h * L.M i) * (L.P i : ℝ)
def nominal (w : ℕ → ℝ) (i j : ℕ) (T : Finset (ℕ×ℕ)) : ℝ :=
  ∑ q ∈ T,L.cellMass w i (L.cell i q.1) * L.cellMass w j (L.cell j q.2)
def midPairs (i j n : ℕ) : Finset (ℕ×ℕ) :=
  (L.truePairs i j n).filter fun q => i<j ∧ L.D j ≤ q.1 ∧ q.1<L.M j

def goodMass (w : ℕ → ℝ) (i j n : ℕ) := L.nominal w i j (L.goodPairs i j n)
def badMass (w : ℕ → ℝ) (i j n : ℕ) := L.nominal w i j (L.badPairs i j n)
def goodObs (ω : L.Sample) (i j n : ℕ) : ℝ := L.chosen i j (L.goodPairs i j n) ω
def badObs (ω : L.Sample) (i j n : ℕ) : ℝ := L.chosen i j (L.badPairs i j n) ω
def midObs (ω : L.Sample) (i j n : ℕ) : ℝ := L.chosen i j (L.midPairs i j n) ω
end E66.Layout
