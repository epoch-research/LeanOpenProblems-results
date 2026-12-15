import Submission.MixDef

/-! Hypotheses for the collision estimate, separated from the individual
projection letters. -/
namespace EP713
open Finset
open scoped Classical BigOperators
noncomputable section
variable {X I : Type} [Fintype X] [Fintype I]

/-- Every proper nonempty interval mixes pairs, the whole block mixes points. -/
structure Scatter (P : ℕ → I → Equiv.Perm X) (n : ℕ) (δ : ℝ) : Prop where
  start : ∀ a, P 0 a = 1
  full : Mix (P n) δ
  part : ∀ i j, i < j → j ≤ n → j - i < n →
    Mix2 (fun a => P j a * (P i a)⁻¹) δ

/-- For every two distinct positions other than the two terminal positions
we have a uniform collision bound. -/
def Rare (P : ℕ → I → Equiv.Perm X) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ z w : Pos n, z ≠ w → ¬ (Terminal z ∧ Terminal w) →
    (𝔼 s : Five I, 𝔼 x, Round.err (visit P s z x ≠ visit P s w x)) ≤ δ

end
end EP713
