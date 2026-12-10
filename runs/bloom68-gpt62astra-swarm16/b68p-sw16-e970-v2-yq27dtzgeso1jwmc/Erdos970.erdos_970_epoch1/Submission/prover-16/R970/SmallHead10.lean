import Submission.GraphPair1
import Submission.R970.AnnularEuler10

/-! # Small-conductor hypothesis, with only the cofactor caller's imports

This proposition is definitionally the `GraphSupply.SmallRows` used by the
large-graph and physical-box consumer. The literal closed axis is important.
-/
namespace Erdos970.GraphSupply
open Filter Finset Real

def SmallHead : Prop := ∀ J : ℕ, 1 ≤ J → ∃ c > (0:ℝ), ∀ a : ℝ, 0 < a → ∃ Q₀ : ℝ,
  ∀ᶠ R : ℝ in atTop, ∀ Q : ℝ, Q₀ ≤ Q → Q ≤ (log R)^a →
    (log R)^2 ≤ ((⌊Q⌋₊-2 : ℕ) : ℝ) → ∀ (f : ℚ) (l : ℕ → ℕ),
    (f.den : ℝ) + |(f.num : ℝ)| / R ≤ Q^J →
    let S := (⌊9*R/5⌋₊.primesLE).filter (fun P : ℕ => 11*R/10 ≤ (P:ℝ))
    c * (Q/log Q) * S.card ≤ ((∑ P ∈ S,
      (GraphPair1.markedIndices f.num f.den Q l (Annulus.inner Q) (Annulus.marks Q) P).card : ℕ) : ℝ)

end Erdos970.GraphSupply
