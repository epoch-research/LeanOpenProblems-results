import Submission.Core

/-! Oriented edge permutations and their vertex-local descent counts. -/
namespace EG.Turns
open Finset

/-- The charge for traversing a transition from neighbor `a` to neighbor `b`. -/
def jump (a b : ℕ) : ℕ := if b < a then 1 else 0

/-- Each element of the domain is an undirected edge used in a specified direction.
`next` is the new bijection on edges after local re-pairing. -/
structure Directions (A : Edges) where
  src : A → ℕ
  dst : A → ℕ
  next : Equiv.Perm A
  edge_eq : ∀ e : A, s(src e, dst e) = e.val
  follows : ∀ e : A, src (next e) = dst e

namespace Directions
variable {V : Finset ℕ} {A : Edges} (d : Directions A)

def edgeJump (e : A) : ℕ := jump (d.src e) (d.dst (d.next e))

def localJumps (v : ℕ) : ℕ := ∑ e : A, if d.dst e = v then d.edgeJump e else 0

theorem on_edge (ho : On A V) (e : A) : d.src e ∈ V ∧ d.dst e ∈ V ∧ d.src e ≠ d.dst e :=
  ho _ _ (d.edge_eq e ▸ e.property)

theorem moves (ho : On A V) (e : A) : d.next e ≠ e := by
  intro h
  exact (d.on_edge ho e).2.2 (by simpa [h] using d.follows e)

theorem sum_edgeJump_eq_sum_localJumps (ho : On A V) :
    (∑ e : A, d.edgeJump e) = ∑ v ∈ V, d.localJumps v := by
  simp only [localJumps]; rw [sum_comm]
  simp [sum_ite_eq, fun e => (d.on_edge ho e).2.1]

end Directions
end EG.Turns
