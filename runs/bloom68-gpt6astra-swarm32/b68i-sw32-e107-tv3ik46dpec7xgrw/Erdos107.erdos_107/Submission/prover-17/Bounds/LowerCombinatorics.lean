import FormalConjecturesUtil

/-!
The binomial-layer recurrence in the Erdős--Szekeres lower-bound construction.
The geometric input is a family of realizable profiles closed under separated
high joins. All hypotheses here are explicit parameters, not axioms.

Adapted from prover-31's shared lower-bound development.
-/

namespace Erdos107.LowerConstruction

variable (R : ℕ → ℕ → ℕ → ℕ → Prop)
variable (singleton : R 1 1 1 1)
variable (mono : ∀ {N a b c a' b' c'}, R N a b c → a ≤ a' → b ≤ b' → c ≤ c' →
  R N a' b' c')
variable (join : ∀ {N₁ a₁ b₁ c₁ N₂ a₂ b₂ c₂}, R N₁ a₁ b₁ c₁ → R N₂ a₂ b₂ c₂ →
  R (N₁ + N₂) (max (a₁ + 1) a₂) (max b₁ (b₂ + 1))
    (max (max c₁ c₂) (a₁ + b₂)))

include singleton mono join

/-- Standard cup-cap blocks. The first parameter records the number of points;
the remaining parameters bound cup size, cap size and convex-independent size. -/
theorem cupCapBlock (a b : ℕ) :
    R ((a + b).choose a) (a + 1) (b + 1) (max 1 (a + b)) := by
  induction a generalizing b with
  | zero =>
    simpa using mono singleton (by omega : 1 ≤ 0 + 1)
      (by omega : 1 ≤ b + 1) (by omega : 1 ≤ max 1 (0 + b))
  | succ a iha =>
    induction b with
    | zero =>
      simpa using mono singleton (by omega : 1 ≤ a + 1 + 1)
        (by omega : 1 ≤ 0 + 1) (by omega : 1 ≤ max 1 (a + 1 + 0))
    | succ b ihb =>
      have h := join (iha (b + 1)) ihb
      have hc : (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) =
          (a + 1 + (b + 1)).choose (a + 1) := by
        rw [show a + (b + 1) = a + b + 1 by omega,
          show a + 1 + b = a + b + 1 by omega,
          show a + 1 + (b + 1) = a + b + 1 + 1 by omega]
        exact (Nat.choose_succ_succ (a + b + 1) a).symm
      rw [hc] at h
      apply mono h <;> omega

/-- A partial spine of binomial layers. -/
theorem binomialSpine (m a : ℕ) (ha : a ≤ m) :
    R (∑ i ∈ Finset.range (a + 1), m.choose i) (a + 1) (m + 1) (m + 1) := by
  induction a with
  | zero =>
    simpa using mono singleton (by omega : 1 ≤ 0 + 1)
      (by omega : 1 ≤ m + 1) (by omega : 1 ≤ m + 1)
  | succ a ih =>
    have hl := ih (by omega)
    have hr := cupCapBlock R singleton mono join (a + 1) (m - a - 1)
    have hsum : a + 1 + (m - a - 1) = m := by omega
    rw [hsum] at hr
    have h := join hl hr
    rw [Finset.sum_range_succ]
    apply mono h <;> omega

/-- The complete binomial spine has exactly the conjectured extremal size. -/
theorem exponentialProfile (m : ℕ) :
    R (2 ^ m) (m + 1) (m + 1) (m + 1) := by
  have h := binomialSpine R singleton mono join m m le_rfl
  simpa only [Nat.sum_range_choose] using h

end Erdos107.LowerConstruction
