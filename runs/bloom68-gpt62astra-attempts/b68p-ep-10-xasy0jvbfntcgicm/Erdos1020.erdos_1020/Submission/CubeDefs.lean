import Submission.BlockDefs

/-! The transversal and three-slot tail data for four ordinary blocks. -/
namespace Erdos1020.Blocks.Cube
open Finset
abbrev Cell := Fin 4 → Fin 4
abbrev Tail := Fin 3 → Fin 4

/-- Gaps among transversals, and links among the three-coordinate tails. All
coordinates list the four points of an ordinary block in increasing order. -/
structure Valid (G : Finset Cell) (M : Fin 4 → Finset Tail) : Prop where
  up : ∀ x ∈ G, ∀ y, x ≤ y → y ∈ G
  down : ∀ i a, a ∈ M i → ∀ b, b ≤ a → b ∈ M i
  minima : ∀ i (v : Fin 3 → Tail), (∀ t, v t ∈ M i) →
    (∀ j, Function.Injective (fun t => v t j)) → ∀ j, ∃ t, v t j = 0
  fiber : ∀ i a, a ∈ M i → ∀ z : Fin 4, i.insertNth z a ∉ G
  diag : ∀ i a, a ∈ M i → ∀ v : Fin 3 → Cell,
    (∀ j, Function.Injective (fun t => v t j)) →
    (∀ t j, v t j ≠ (i.insertNth (0 : Fin 4) a : Cell) j) → ∃ t, v t ∈ G

def Bound : Prop := ∀ G M, Valid G M → 81 * (∑ i, (M i).card) ≤ 148 * G.card
end Erdos1020.Blocks.Cube
