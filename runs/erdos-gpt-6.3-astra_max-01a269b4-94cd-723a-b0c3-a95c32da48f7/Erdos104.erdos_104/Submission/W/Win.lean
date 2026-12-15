import Submission.W.Base
noncomputable section
namespace Erdos104.W
open Erdos104 D A M

/-- The cost can include charges for approximation errors. -/
def price {α : Type} (t : Finset α) (p : α → Pt) (C : α → ℝ) (S : Set Pt) :=
    ∑ e ∈ cut t p S, C e

structure Window {D : ℝ} (n : Net D) (E : System) (C : Pair → ℝ)
    (k : ℕ) (A : ℕ → ℝ) where
  e : Edge
  f : Edge
  he : e ∈ E
  hf : f ∈ E
  r : ℝ
  hr : 0 < r
  sep : dist (n.p e) (n.p f) = r
  low : ∀ j : ℕ, 1 ≤ j → (k:ℝ)^2 ≤ A j * hits n E e (r/j) ∧
    (k:ℝ)^2 ≤ A j * hits n E f (r/j)
  high : ∀ j : ℕ, 1 ≤ j →
    price n.P n.x C (Metric.closedBall (n.p e) (j*r)) ≤ A j * k^2
end Erdos104.W
