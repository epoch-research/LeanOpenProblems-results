import Submission.BlockBase

/-! Reduction to simultaneous estimates for finitely many blocks. -/
namespace Erdos66
open Filter Finset
open scoped Topology

def FiniteBlocks : Prop := ∃ (b₀ : ℕ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
  ∀ M : ℕ, ∃ A : ℕ → Finset ℤ, Fits A ∧ ∀ b ∈ Icc b₀ M, BlockOK A b₀ b (ε b)

def AllBlocks : Prop := ∃ (b₀ : ℕ) (ε : ℕ → ℝ) (A : ℕ → Finset ℤ),
  Tendsto ε atTop (𝓝 0) ∧ Fits A ∧ ∀ b, b₀ ≤ b → BlockOK A b₀ b (ε b)

end Erdos66
