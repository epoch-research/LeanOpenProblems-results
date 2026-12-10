import Submission.NonFano.CleanBlock

namespace NonFano.Reiman
open Finset SimpleGraph
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V]

def extra (G : SimpleGraph V) : ℕ :=
  ∑ x, ∑ y, if x=y then 0 else Nat.card (G.commonNeighbors x y) - 1

def edgeCount (G : SimpleGraph V) : ℕ := Nat.card G.edgeSet

def scale (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n

end
end NonFano.Reiman
