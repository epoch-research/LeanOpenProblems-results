import Mathlib

namespace Erdos74Proof
open SimpleGraph

/-- An odd closed walk of bounded length. -/
def ShortOdd {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∃ v, ∃ w : G.Walk v v, Odd w.length ∧ w.length ≤ L

/-- The moving scale used to test homomorphisms to odd cycles. -/
def scale (t : ℕ) : ℕ := 256 * t ^ 4

/-- Length bound in the finite odd-walk transversal argument. -/
def shortBound (t : ℕ) : ℕ := scale (4 * t ^ 2)

/-- A deliberately generous bound on the vertices of a finite obstruction. -/
def obstructionBound (t : ℕ) : ℕ := 2 * (shortBound t + 1) ^ (t + 1)

end Erdos74Proof
