import Submission.Scaffold

/-! Sufficient geometric configuration for the exceptional-path case. -/
namespace E571

def Pat.BrushRule (P : Pat) (k l : ℕ) :=
  ∃ M W : ℕ, 0 < M ∧ ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (s : X → Bool)
    (v : X) (R Y : Finset X) (F : Brush G Y M ((k+1)%l)) (H : Brush G Y M 0),
    (∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) → M ≤ R.card → (∀ x ∈ R, G.Adj v x) →
    (∀ a, F.f a ∉ R ∧ F.f a ≠ v) → (∀ b, H.f b ∉ R ∧ H.f b ≠ v) →
    (∀ a b, F.f a ≠ H.f b) → (∀ x ∈ R, ∀ y ∈ Y, CanRoute G l W x y) → (P.cap k).Fits G s

end E571
