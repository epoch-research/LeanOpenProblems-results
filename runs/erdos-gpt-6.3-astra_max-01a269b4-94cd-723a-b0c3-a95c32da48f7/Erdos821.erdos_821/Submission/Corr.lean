import Submission.Inputs
/-! The correlation property in the form used in the dispersion argument. -/
noncomputable section
namespace E821.Band
open Finset
variable (b : Band)

structure Admissible (K U Z : ℕ) (D : Finset ℕ) (A : ℕ → ℂ) : Prop where
  range : ∀ d ∈ D, 0 < d ∧ b.clean d ∧ d*U ≤ Z
  bound : ∀ d ∈ D, ‖A d‖ ≤ (K:ℝ)^5 * tau d^4

def Target (l : ℕ) (S D : Finset ℕ) (A : ℕ → ℂ) := b.field l (jdv D A S)

def Corr (l X U K Q : ℕ) (S : Finset ℕ) : Prop :=
  ∀ Z h x y : ℕ, X ≤ Z^2 → Z ≤ X^2 → 1 ≤ h → h ≤ K^20000 →
    Z ≤ x → x ≤ y → y ≤ 2*Z →
    ∀ (D D' : Finset ℕ) (A A' : ℕ → ℂ),
    b.Admissible K U Z D A → b.Admissible K U Z D' A' →
    ‖(∑ u ∈ Ico x y, b.Target l S D A u * b.Target l S D' A' (u+h)) -
        ((y-x:ℕ):ℂ)*pole Q h (b.center D S A) (b.center D' S A')‖ ≤
      (Z:ℝ) / K^100000
end E821.Band
