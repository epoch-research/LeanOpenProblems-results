import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.PolarFamily32
import Submission.Proof.Work.JetScene31

/-! # Thin type for the split rank-five menu -/

namespace Erdos1083.RankFiveRule1
open PolarClaims5 PolarForest32 QuadraticMap

/-- Literal type of the earlier, uniform rank-five fee, avoiding the pricing stack
in regular chart-only modules. Universes, quantifier order, losses and masks agree. -/
abbrev Menu (D F d e : ℕ) (ε : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (L : ℕ) (i : SplitInput RealCanon d e 0 L) (σ : Type) [Fintype σ]
    (red blue : Finset (Space i.A.V)), Jet31.FiveScene (associated i.A.Q) σ e D F red blue →
    ∀ E ⊆ ordinary (associated i.A.Q) d e 0 i.R L i.X i.Y, E ⊆ red ×ˢ blue →
      (E.card : ℝ) ≤ C * price (d-e) d i.R ε

end Erdos1083.RankFiveRule1
