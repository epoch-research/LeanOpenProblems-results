import Submission.Mean

/-! # Arithmetic parameters for the affine array construction -/

namespace Erdos172
namespace Avg

open Classical in
noncomputable def prob (P : ℕ → Prop) : ℝ := μ (fun n ↦ if P n then (1:ℝ) else 0)

/-- Sum of reciprocal prime divisors. -/
noncomputable def mass (m : ℕ) : ℝ := ∑ p ∈ m.primeFactors, (p:ℝ)⁻¹

def Clean (L : ℕ) (η : ℝ) (x : ℕ) : Prop :=
  1 < x ∧ Nat.ModEq L x 1 ∧ mass x ≤ η

end Avg
end Erdos172
