import Submission.Existence.FiveFour

/-!
# Sign-pattern definitions for the nine-to-five theorem

`packet` excludes alternating triples in a four-entry packet.
`fivePattern` lists the eight upper/lower-chain sign patterns on five ordered
vertices; `not_fivePattern` gives their clausal negation.
-/

namespace Erdos107.Existence.NineFive

/-- At most one change of truth value in four ordered entries. -/
def packet (a b c d : Prop) : Prop :=
  (a ∨ ¬b ∨ c) ∧ (¬a ∨ b ∨ ¬c) ∧
  (a ∨ ¬b ∨ d) ∧ (¬a ∨ b ∨ ¬d) ∧
  (a ∨ ¬c ∨ d) ∧ (¬a ∨ c ∨ ¬d) ∧
  (b ∨ ¬c ∨ d) ∧ (¬b ∨ c ∨ ¬d)

/-- The eight convex sign patterns for the lexicographically ordered ten triples. -/
def fivePattern (a b c d e f g h i j : Prop) : Prop :=
  (¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ ¬f ∧ ¬g ∧ ¬h ∧ ¬i ∧ ¬j) ∨
  (¬a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ f ∧ ¬g ∧ ¬h ∧ i ∧ j) ∨
  (¬a ∧ ¬b ∧ ¬c ∧ d ∧ e ∧ ¬f ∧ g ∧ h ∧ ¬i ∧ ¬j) ∨
  (¬a ∧ ¬b ∧ ¬c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j) ∨
  (a ∧ b ∧ c ∧ ¬d ∧ ¬e ∧ ¬f ∧ ¬g ∧ ¬h ∧ ¬i ∧ ¬j) ∨
  (a ∧ b ∧ c ∧ ¬d ∧ ¬e ∧ f ∧ ¬g ∧ ¬h ∧ i ∧ j) ∨
  (a ∧ b ∧ c ∧ d ∧ e ∧ ¬f ∧ g ∧ h ∧ ¬i ∧ ¬j) ∨
  (a ∧ b ∧ c ∧ d ∧ e ∧ f ∧ g ∧ h ∧ i ∧ j)

theorem not_fivePattern (a b c d e f g h i j : Prop) :
    ¬fivePattern a b c d e f g h i j ↔
    (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g ∨ h ∨ i ∨ j) ∧
    (a ∨ b ∨ c ∨ d ∨ e ∨ ¬f ∨ g ∨ h ∨ ¬i ∨ ¬j) ∧
    (a ∨ b ∨ c ∨ ¬d ∨ ¬e ∨ f ∨ ¬g ∨ ¬h ∨ i ∨ j) ∧
    (a ∨ b ∨ c ∨ ¬d ∨ ¬e ∨ ¬f ∨ ¬g ∨ ¬h ∨ ¬i ∨ ¬j) ∧
    (¬a ∨ ¬b ∨ ¬c ∨ d ∨ e ∨ f ∨ g ∨ h ∨ i ∨ j) ∧
    (¬a ∨ ¬b ∨ ¬c ∨ d ∨ e ∨ ¬f ∨ g ∨ h ∨ ¬i ∨ ¬j) ∧
    (¬a ∨ ¬b ∨ ¬c ∨ ¬d ∨ ¬e ∨ f ∨ ¬g ∨ ¬h ∨ i ∨ j) ∧
    (¬a ∨ ¬b ∨ ¬c ∨ ¬d ∨ ¬e ∨ ¬f ∨ ¬g ∨ ¬h ∨ ¬i ∨ ¬j) := by
  simp only [fivePattern, not_or, not_and_or, not_not]

end Erdos107.Existence.NineFive
