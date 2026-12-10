import Submission.Proof.BufferUnits
import Submission.Proof.BufferModel

/-! # Scale conditions needed during the buffered descent -/
namespace Erdos970.Research.Brun.Edge.Buffer
open Finset Real Parity Tower
noncomputable section

/-- The weight width and the large seed parameter are fixed throughout a
single tree. `Y` is the stopping threshold for the logarithm of the length.
The unit coefficients on `seed` and `bottom` are absolute, so this interface
does not hide any length-dependent constant at the root. -/
structure Ready (j : ℕ) (X V Y h : ℝ) : Prop where
  width : 1 ≤ h
  room : 100*(radius j h+1) ≤ Y
  strip : (h+1)*(radius j h+1) ≤ Y
  order : log X ≤ h^(j+1)
  cutoff : ∀ {T : ℝ}, 2 ≤ T → T ≤ X → Y ≤ log T → discreteThreshold ≤ T^(1/V)
  seed : ∀ {T s : ℝ}, 2 ≤ T → T ≤ X → 2 ≤ s → s ≤ V → Y ≤ log T →
    ∀ {P : Finset ℕ}, P ⊆ Nat.primesLE ⌊T^(1/V)⌋₊ →
    ∀ {d : ℕ}, 0 < d → (∀ q ∈ P, d.Coprime q) → ∀ (a : ℤ) (m : ℕ), (m : ℝ)/d = T →
    ∀ {σ : ℝ}, |σ| ≤ 1 → |gap j σ h T P d a m| ≤ unit (log X) T s
  bottom : ∀ {T s : ℝ}, 2 ≤ T → T ≤ X → 2 ≤ s → s ≤ V → log T ≤ Y →
    (massConst j + 2)*T ≤ unit (log X) T s

end
end Erdos970.Research.Brun.Edge.Buffer
