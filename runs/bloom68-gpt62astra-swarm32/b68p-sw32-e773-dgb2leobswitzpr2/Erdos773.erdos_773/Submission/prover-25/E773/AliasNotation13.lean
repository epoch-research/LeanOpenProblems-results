import Submission.E773.TorsionKernel
/-! Minor-branch notation for exact sampling of an integer ambiguity spectrum. -/
namespace E773.Alias13
noncomputable section
/-- The `j`th point of the equispaced L-grid; indexing by ℕ, read modulo L. -/
def gridPt (L j : ℕ) : T := (((j : ℝ)/(L : ℝ):ℝ):T)
/-- The squared mass of the entries of amplitude strictly below τ in an alias packet. -/
def lowSq (P m : ℕ) (A : T → ℝ) (τ : ℝ) (b : ℕ) : ℝ :=
  ∑ v ∈ Finset.range m, if A (gridPt (P*m) (b+P*v)) < τ then A (gridPt (P*m) (b+P*v))^2 else 0
end
end E773.Alias13
