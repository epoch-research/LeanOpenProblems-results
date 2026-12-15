import Submission.Finite
/-! # Groups promoted to carriers -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset

variable {I : Type} [Fintype I]

/-- A collection of disjoint groups of heavy labels. `C` is the list of
carriers; `g U` consists of the original labels promoted into `U`. -/
structure Batch (Q : Form I) (d a k : ℕ) (L D : ℝ) (A C : Family I) (g : P I → Family I) : Prop where
  labels : ∀ U ∈ C, Label Q U (d-k)
  sub : ∀ U ∈ C, g U ⊆ occupants A U
  heavy : ∀ U ∈ C, (L/D)^(a-k) < count (g U)
  disj : (C : Set (P I)).PairwiseDisjoint g

/-- All labels belonging to a batch. -/
def pack (C : Family I) (g : P I → Family I) := C.biUnion g

/-- Uniform cost of discarding the groups of one family. -/
def Prune (Q : Form I) (d a b : ℕ) (ε D : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (L : ℝ), D ≤ L → ∀ (A B : Family I), Reg Q d a L A → Reg Q d b L B →
    ∀ T : Family I, T ⊆ A → count T ≤ (L/D)^a →
      ∃ U : Family I, U ⊆ T ∧ Reg Q d a (L/D) U ∧
        count ((clean Q d a b L A B).filter fun e => e.1 ∈ T \ U) ≤ K * fee L a b ε

end Erdos1083.Inc
