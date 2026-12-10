import Submission.Stages

/-! # Uniform overhead bounds and the exterior cleanup interface -/

namespace EG.Route
open Filter
universe u

structure AssemblyRoom (n : ℕ) : Prop where
  edge_budget {q : ℕ} : (q : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) →
    (4*n*Nat.clog 2 (2*n))*(3*q+2) ≤ scale n 1.031
  width_budget {q : ℕ} : (q : ℝ) ≤ (n : ℝ)^(0.02 : ℝ) →
    Nat.clog 2 (2*n)*(3*q+2) ≤ scale n 0.04
  error_sum : (n : ℝ)^(1.545 : ℝ) + (n : ℝ)^(1.51 : ℝ) ≤ (n : ℝ)^(1.56 : ℝ)
  cleanup {r : ℕ} : (r : ℝ) ≤ (n : ℝ)^(0.99 : ℝ) → 2*r*(r.log2+1) ≤ n

/-- Once the edges internal to `X \\ R` have been handled, two cuts and one
small order graph suffice to finish retirement. -/
abbrev CleanupLemma (V : Type*) [DecidableEq V] : Prop :=
  ∀ (solve : Batches.BipartiteSolver V) (U X R : Finset V) (E F : ES V) (c : ℕ),
    Good U E → X ⊆ U → R ⊆ U → F ⊆ E → inside E (X \ R) ⊆ F → Part F c →
    ∃ F' ⊆ E, Part F' (c + 4*U.card + 2*R.card*(R.card.log2+1)) ∧
      ∀ a b : V, s(a,b) ∈ E \ F' → a ∉ X ∧ b ∉ X

end EG.Route
