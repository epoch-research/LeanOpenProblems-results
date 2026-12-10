import Submission.HeavyCounts
import Submission.HeavyLevel

/-! A density witness for one length. -/

namespace Erdos571.Heavy
open SimpleGraph Finset


open scoped Classical in
structure Frame {V : Type} [Fintype V] (G : SimpleGraph V) (l C E D : ℕ) where
  hub : V
  X : Finset V
  Y : Finset V
  neighbors : ∀ x ∈ X, G.Adj hub x
  x_upper : X.card ≤ D
  y_upper : Y.card ≤ D^(l-1)
  x_lower : D ≤ E * X.card
  uniform : ∀ y ∈ Y, X.card ≤ E * (X.filter (fun x ↦ Rich G l C x y)).card
  mass : D^l ≤ E * ∑ y ∈ Y, (X.filter (fun x ↦ Rich G l C x y)).card

end Erdos571.Heavy
