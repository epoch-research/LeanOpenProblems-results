import Submission.EG184.Defs

/-! # Quantitative reduction used in the strong induction -/
namespace EG184
universe u
open SimpleGraph
/-- Shrink total child order and pay a constant per saved vertex. -/
def Reduces {V : Type u} [Fintype V] (G : SimpleGraph V) (C : ℕ) : Prop :=
  ∃ (X Y : Type u) (_ : Fintype X) (_ : Fintype Y) (A : SimpleGraph X) (B : SimpleGraph Y),
    Fintype.card X + Fintype.card Y < Fintype.card V ∧
    q G ≤ q A + q B + C * (Fintype.card V - (Fintype.card X + Fintype.card Y))
end EG184
