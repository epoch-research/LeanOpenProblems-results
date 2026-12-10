import FormalConjecturesUtil

/-! # Signed residue collision scores -/

namespace E126Aux

/-- At one prime-power level, compare collisions to opposite-residue collisions. -/
def levScore {β : Type*} [DecidableEq β] (c : ℕ → β) (opp : β → β) (x y : ℕ) : ℝ :=
  (if c x = c y then 1 else 0) - (if c x = opp (c y) then 1 else 0)

noncomputable def score (P : Finset ℕ) (K : ℕ → ℕ) {β : ℕ → ℕ → Type*}
    [∀ (p k : ℕ), DecidableEq (β p k)] (c : (p k : ℕ) → ℕ → β p k)
    (opp : (p k : ℕ) → β p k → β p k) (x y : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ k ∈ Finset.range (K p), Real.log p * levScore (c p k) (opp p k) x y

end E126Aux
