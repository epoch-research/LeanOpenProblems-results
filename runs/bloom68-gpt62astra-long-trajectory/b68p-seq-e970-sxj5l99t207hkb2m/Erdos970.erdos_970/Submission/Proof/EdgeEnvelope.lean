import Submission.Proof.EdgeExit
import Submission.Proof.EdgeCrude

/-! ## Fixed-width transport of two length units

The scale cutoff parameter `V` and the smoothing width `h` are both kept
fixed along each descent. Only the scale `T`, the upper cut parameter `s`,
the conductor, and the sign are passed to the children.
-/

namespace Erdos970.Research.Brun.Edge
open Finset Real
noncomputable section

/-- The coefficients are chosen once, at the root. -/
def allowance (A B T : ℝ) : ℝ := A * primaryUnit T + B * secondaryUnit T

/-- Analytic hypotheses at active nodes and at the truncation. The seed
requires only the small pool, not data from any child. -/
structure Envelope (X V h A B : ℝ) : Prop where
  width : 1 ≤ h
  primary : 0 ≤ A
  secondary : 0 ≤ B
  bottom : ∀ {T s : ℝ}, 2 ≤ T → T ≤ X → 2 ≤ s → s ≤ V → log T < 12*h →
    crudeGapConst * (1 + s + 256 * log (max 2 (log T)))^2 * primaryUnit T +
    crudeGapConst * (1 + log T) * T / h^3 ≤ allowance A B T * wt s
  cutoff : ∀ {T : ℝ}, 2 ≤ T → T ≤ X → 12*h ≤ log T → discreteThreshold ≤ T^(1/V)
  seed : ∀ {T : ℝ}, 2 ≤ T → T ≤ X → 12*h ≤ log T →
    ∀ {P : Finset ℕ}, P ⊆ Nat.primesLE ⌊T^(1/V)⌋₊ →
    ∀ {d : ℕ}, 0 < d → (∀ q ∈ P, d.Coprime q) →
    ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T → ∀ {σ : ℝ}, |σ| ≤ 1 →
      |Model.gap σ h T P d a m| ≤ Model.seedError h T
  budget : ∀ {T s : ℝ}, 2 ≤ T → T ≤ X → 2 ≤ s → s ≤ V → 12*h ≤ log T →
    Model.seedError h T + exitSumConst * exitBudget h T ≤ (1/200) * (allowance A B T * wt s)

end
end Erdos970.Research.Brun.Edge
