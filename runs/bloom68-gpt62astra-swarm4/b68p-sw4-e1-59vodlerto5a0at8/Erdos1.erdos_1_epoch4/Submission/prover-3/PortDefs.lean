import FormalConjecturesUtil

/-! # Admissible matrices and their distinguished output coordinate -/

namespace Erdos1.Port

open scoped BigOperators Matrix

/-- Every nonzero integral input has at least one output of magnitude at least one. -/
abbrev Admissible {ι : Type*} [Fintype ι] (R : Matrix ι ι ℚ) : Prop :=
  ∀ z : ι → ℤ, (∀ i, |(R *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0

/-- When all coordinates except the port are below one, the port output covers
any positive total integer charge. -/
abbrev HasPort {ι : Type*} [Fintype ι] (R : Matrix ι ι ℚ) (p : ι) : Prop :=
  ∀ z : ι → ℤ, (0 < ∑ i, z i) →
    (∀ i, i ≠ p → (R *ᵥ (fun j => (z j : ℚ))) i < 1) →
      (∑ i, (z i : ℚ)) ≤ (R *ᵥ (fun j => (z j : ℚ))) p

abbrev ColSum {ι : Type*} [Fintype ι] (R : Matrix ι ι ℚ) (s : ℚ) : Prop :=
  ∀ j, (∑ i, R i j) = s

/-- Couple cyclically arranged copies of `R` through their port coordinates. -/
noncomputable def portMatrix {g : ℕ} [NeZero g] {ι : Type*} [DecidableEq ι]
    (R : Matrix ι ι ℚ) (p : ι) (c : ℚ) : Matrix (Fin g × ι) (Fin g × ι) ℚ :=
  fun a b => (if a.1 = b.1 then R a.2 b.2 else 0) +
    (if a.2 = p ∧ a.1 + 1 = b.1 then c else 0)

end Erdos1.Port
