import Mathlib

namespace Erdos1057
open Finset

/-- Discrepancy on the multiples of d in a prefix. -/
noncomputable def prefixError (w : ℕ → ℂ) (d H : ℕ) : ℂ :=
  ∑ z ∈ Ico 1 (H+1), if d ∣ z then w z - 1 else 0

/-- Sum of the absolute discrepancies, uniformly over all prefixes up to X. -/
def PrefixEstimate (D X : ℕ) (w : ℕ → ℂ) (E : ℝ) : Prop :=
  ∀ H ≤ X, (∑ d ∈ Ico 1 (D+1), ‖prefixError w d H‖) ≤ E

end Erdos1057
