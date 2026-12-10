import Mathlib

/-! A finite allowable-sequence interface. Ranks are zero-based. A single step
modifies only its event block, and its old and new places are confined to the
same interval of length four. No assumption of stretchability enters the crop. -/
namespace E101.Sweep
open Finset

structure Tape (X : Type*) [Fintype X] where
  len : ℕ
  block : ℕ → Finset X
  rank : ℕ → X → ℕ
  left : ℕ → ℕ
  inj : ∀ t, t ≤ len → Function.Injective (rank t)
  rank_lt : ∀ t, t ≤ len → ∀ x, rank t x < Fintype.card X
  len_le : len ≤ (Fintype.card X)^2
  block_le : ∀ t, t < len → (block t).card ≤ 4
  still : ∀ t, t < len → ∀ x, x ∉ block t → rank (t+1) x = rank t x
  before : ∀ t, t < len → ∀ x ∈ block t, left t ≤ rank t x ∧ rank t x < left t + 4
  after : ∀ t, t < len → ∀ x ∈ block t, left t ≤ rank (t+1) x ∧ rank (t+1) x < left t + 4

namespace Tape
variable {X : Type*} [Fintype X]
def rich (D : Tape X) := (range D.len).filter fun t => (D.block t).card = 4

/-- At phase `s`, an unsafe event may straddle the boundary of its rank band. -/
def boundarySteps (D : Tape X) (k s : ℕ) :=
  (range D.len).filter fun t => (D.left t+s)/k ≠ (D.left t+3+s)/k
end Tape
end E101.Sweep
