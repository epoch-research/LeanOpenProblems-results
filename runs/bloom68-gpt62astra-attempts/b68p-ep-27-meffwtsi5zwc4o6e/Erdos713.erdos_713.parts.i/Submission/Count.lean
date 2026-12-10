import Submission.Gate
/-! Counting conventions used in the extremal estimates. All pairs are ordered. -/
namespace E713
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X]
def nb (G : SimpleGraph X) (x : X) := Finset.univ.filter (G.Adj x)
def co (G : SimpleGraph X) (x y : X) := (nb G x ∩ nb G y).card
def tail (G : SimpleGraph X) (t : ℕ) : ℕ := ∑ x, ∑ y, if x ≠ y ∧ t ≤ co G x y then co G x y else 0
def near (G : SimpleGraph X) (τ : ℝ) (b : X) := Finset.univ.filter (fun w => w = b ∨ τ * Real.sqrt (Fintype.card X) ≤ co G b w)
def badWedges (G : SimpleGraph X) (τ : ℝ) (t : ℕ) : ℕ := ∑ b, ∑ x ∈ nb G b, ∑ y ∈ nb G b, if x ≠ y ∧ t ≤ ((nb G x ∩ nb G y) \ near G τ b).card then 1 else 0
def arcs (G : SimpleGraph X) : ℕ := ∑ x, (nb G x).card
def scale (n : ℕ) : ℝ := n * Real.sqrt n
end
end E713
