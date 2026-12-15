import Submission.ClockBase

/-! Local estimates on the logarithmic speed of the archive. -/
namespace Erdos66.Clock
open Filter Real Finset
open scoped Topology
noncomputable section

/-- Speed bounds used in proving the geometry. -/
structure Speed (m : ℝ → ℕ) (D : ℕ → ℕ) (q : Params) (b : ℕ) : Prop where
  shape : Shape q.toScale (m b)
  huge : 100 ≤ q.c * b
  lower_bound : ∀ a, q.Close a b → 999/1000 * q.β * b ≤ lower m a ∧
    lower m a ≤ 1001/1000 * q.β * b ∧ m b ≤ m a + 1 ∧ m a ≤ m b
  lip : ∀ a, q.Close a b → lower m a ≤ lower m b ∧ lower m b - lower m a ≤ b - (a:ℝ)
  below : ∀ i, 9/10 * q.β * b ≤ clock D i → clock D i ≤ b →
    m b ≤ freq m D i + 1 ∧ freq m D i ≤ m b ∧
    100 * q.c * b ≤ log (D i) ∧ log (D i) ≤ q.α * b / 1000
  no_jump : ∀ i, clock D i < 9/10 * q.β * b → clock D (i+1) < 99/100 * q.β * b

def HasSpeed : Prop := ∀ {H : ℕ → ℝ} {m : ℝ → ℕ} {D : ℕ → ℕ}, Meter m H → Growth m D →
  ∀ᶠ b : ℕ in atTop, ∀ q : Params, Shape q.toScale (m b) → Speed m D q b

end
end Erdos66.Clock
