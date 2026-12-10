import Submission.EG.Traces

/-! Local and global cardinal bounds used in combining the partition steps. -/

namespace EG

def LocalIsolation : Prop := ∃ C : ℕ, ∀ {W X : Finset ℕ} {E : Edges},
  On W E → X ⊆ W → X.Nonempty → W.card ≤ 8 * X.card → Thick W X E →
  ∃ (D : Finset ℕ) (F : Edges), D ⊆ X ∧ D.Nonempty ∧ F ⊆ E ∧ hits D E ⊆ F ∧ Packed F (C * D.card)

def LinearPacking : Prop := ∃ C : ℕ, ∀ {W : Finset ℕ} {E : Edges}, On W E → Packed E (C * W.card)

end EG
