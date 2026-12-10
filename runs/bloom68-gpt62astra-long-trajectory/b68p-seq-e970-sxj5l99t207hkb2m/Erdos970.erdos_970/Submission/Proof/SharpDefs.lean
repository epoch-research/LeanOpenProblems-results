import Submission.Proof.BrunBracket

/-! # Denominators for the quadratic row sieve

Indexing each squarefree product by its set of primes makes the diagonal
terms and the absolute boundary term into separate Euler products.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset

/-- All subsets whose prime product has numerical size at most `Q`. -/
def family (s : Finset ℕ) (Q : ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter (fun A => denom A ≤ Q)

/-- Reciprocal of the totient of the corresponding squarefree product. -/
noncomputable def wt (A : Finset ℕ) : ℝ := ∏ p ∈ A, ((p : ℝ) - 1)⁻¹

/-- Full-period diagonal sum. -/
noncomputable def mass (s : Finset ℕ) (Q : ℕ) : ℝ := ∑ A ∈ family s Q, wt A

/-- Sum of absolute expansion coefficients before squaring. -/
noncomputable def cost (s : Finset ℕ) (Q : ℕ) : ℝ :=
  ∑ A ∈ family s Q, wt A * ∏ p ∈ A, (1 + (p : ℝ))

theorem mem_family {s A : Finset ℕ} {Q : ℕ} : A ∈ family s Q ↔ A ⊆ s ∧ denom A ≤ Q := by
  simp [family]

theorem wt_pos {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) : 0 < wt A := by
  apply prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (by exact_mod_cast (hA p hp).one_lt))

end Erdos970.Research.Brun.Sharp
