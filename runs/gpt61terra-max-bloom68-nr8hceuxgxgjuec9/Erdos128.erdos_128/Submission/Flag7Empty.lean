import Submission.Flag7Soundness
import Submission.Flag7SparseBlocks

set_option Elab.async false

/-!
# The edgeless seven-position residual

This is one complete local coefficient case of the exact 17-block certificate,
proved using one-hot contraction rather than expanding all 5,040 permutations.
-/
namespace FiniteFlagAlgebra.Flag7
open Finset FiniteFlagAlgebra.Flag7Flags FiniteFlagAlgebra.Flag7Sparse FiniteFlagAlgebra.Flag7Data
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The edgeless uncolored Boolean graph on any position type. -/
def emptyConfig (I : Type*) : Configuration I Unit where
  edge _ _ := false
  color _ := ()

@[simp] theorem emptyConfig_pull {I J : Type*} (f : I → J) :
    (emptyConfig J).pull f = emptyConfig I := rfl

/-- Symmetrization of any statistic on the edgeless graph is exact without
enumerating its 5,040 reorderings. -/
theorem symmetrize_empty (f : Configuration (Fin 7) Unit → ℚ) :
    symmetrize f (emptyConfig (Fin 7)) = f (emptyConfig (Fin 7)) := by
  simp only [symmetrize, emptyConfig_pull, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Equiv.Perm (Fin 7)) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Equiv.Perm (Fin 7)) ≠ 0)
  simp [hc]

/-- The five target patterns do not occur in the empty graph. -/
theorem rawTarget_empty : rawTarget ℚ (emptyConfig (Fin 7)) = 0 := by decide +kernel

theorem target_empty : target ℚ (emptyConfig (Fin 7)) = 0 := by
  change symmetrize (rawTarget ℚ) (emptyConfig (Fin 7)) = 0
  rw [symmetrize_empty, rawTarget_empty]

/-- The actual block 0 has zero local coefficient on the empty graph. -/
theorem block00_empty : block00.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block00_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 1 has zero local coefficient on the empty graph. -/
theorem block01_empty : block01.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block01_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 2 has zero local coefficient on the empty graph. -/
theorem block02_empty : block02.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block02_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 3 has zero local coefficient on the empty graph. -/
theorem block03_empty : block03.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block03_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 4 has zero local coefficient on the empty graph. -/
theorem block04_empty : block04.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block04_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 5 has zero local coefficient on the empty graph. -/
theorem block05_empty : block05.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block05_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 6 has zero local coefficient on the empty graph. -/
theorem block06_empty : block06.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block06_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 7 has zero local coefficient on the empty graph. -/
theorem block07_empty : block07.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block07_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 8 has zero local coefficient on the empty graph. -/
theorem block08_empty : block08.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block08_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 9 has zero local coefficient on the empty graph. -/
theorem block09_empty : block09.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block09_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 10 has zero local coefficient on the empty graph. -/
theorem block10_empty : block10.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block10_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 11 has zero local coefficient on the empty graph. -/
theorem block11_empty : block11.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block11_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 12 has zero local coefficient on the empty graph. -/
theorem block12_empty : block12.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block12_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 13 has zero local coefficient on the empty graph. -/
theorem block13_empty : block13.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block13_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 14 has zero local coefficient on the empty graph. -/
theorem block14_empty : block14.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block14_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 15 has zero local coefficient on the empty graph. -/
theorem block15_empty : block15.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block15_sparse, symmetrize_empty]
  decide +kernel

/-- The actual block 16 has zero local coefficient on the empty graph. -/
theorem block16_empty : block16.coefficient (emptyConfig (Fin 7)) = 0 := by
  rw [block16_sparse, symmetrize_empty]
  decide +kernel

/-- Exact residual identity for the empty graph, with all 17 stored blocks. -/
theorem empty_residual :
    target ℚ (emptyConfig (Fin 7)) -
      (∑ b, (blocks b).coefficient (emptyConfig (Fin 7))) = 0 := by
  have h (b : Fin 17) : (blocks b).coefficient (emptyConfig (Fin 7)) = 0 := by
    fin_cases b
    · exact block00_empty
    · exact block01_empty
    · exact block02_empty
    · exact block03_empty
    · exact block04_empty
    · exact block05_empty
    · exact block06_empty
    · exact block07_empty
    · exact block08_empty
    · exact block09_empty
    · exact block10_empty
    · exact block11_empty
    · exact block12_empty
    · exact block13_empty
    · exact block14_empty
    · exact block15_empty
    · exact block16_empty
  simp only [target_empty, h, Finset.sum_const_zero, sub_zero]

end FiniteFlagAlgebra.Flag7
