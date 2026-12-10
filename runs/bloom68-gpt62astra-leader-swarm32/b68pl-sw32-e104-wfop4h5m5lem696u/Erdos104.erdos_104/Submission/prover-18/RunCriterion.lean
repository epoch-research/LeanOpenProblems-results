import Submission.RunMarks
import Submission.SidonScores

/-! Interface between stopping a near-modal run and testing a single balanced node.
The weight is the two-thirds power of the product of the three actual role sizes. -/
noncomputable section
namespace Erdos104.RunSidon
open RunExits

def weight (p : Profile) : ℝ := ParabolicCells.geom p.a p.b p.c

def NodeLaw {X : Type*} (D : Diagram X) : Prop :=
  ∀ (η ρ K : ℝ), 0 < η → η ≤ 1 → 0 < ρ → ∀ (g : ParabolicCells.Tolerance ρ η K),
    ∃ N : ℕ, ∀ (x : X) (L : ℕ), N ≤ (D.p x).size → 2 * (g.h * L)^2 ≤ (D.p x).size →
      (D.p x).size < (D.p x).m → ((D.p x).size : ℝ)^2 ≤ K * weight (D.p x) →
      (ρ - g.r) * weight (D.p x) ≤ (D.p x).m →
      (∀ y, D.child x y → L < (D.p y).m → ((D.p y).m : ℝ) ≤ (ρ + g.r) * weight (D.p y)) →
      ¬ D.Balanced η x

end Erdos104.RunSidon
