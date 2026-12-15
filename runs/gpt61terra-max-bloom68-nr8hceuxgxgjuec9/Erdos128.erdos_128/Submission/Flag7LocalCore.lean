import Submission.Flag7Autos

set_option Elab.async false

/-!
# Local certificate assembly

The coefficient comparison is reduced to seven checked integer group sums
and a checked subset target. All denominators and signs remain exact.
-/
namespace FiniteFlagAlgebra.Flag7LocalCore
open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Groups
open FiniteFlagAlgebra.Flag7Dispatch FiniteFlagAlgebra.Flag7EffectiveBlocks
open FiniteFlagAlgebra.Flag7SubsetTarget FiniteFlagAlgebra.Flag7GroupSymmetry
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem orderedNumerator_seven (D : Configuration (Fin 7) Unit) :
    orderedNumerator D = groupNumerator D 0 + groupNumerator D 1 +
      groupNumerator D 2 + groupNumerator D 3 + groupNumerator D 4 +
      groupNumerator D 5 + groupNumerator D 6 := by
  rw [orderedNumerator_groups]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change groupNumerator D 0 + (groupNumerator D 1 + (groupNumerator D 2 +
    (groupNumerator D 3 + (groupNumerator D 4 + (groupNumerator D 5 +
      groupNumerator D 6))))) = _
  ring

/-- Any seven checked group values and exact target imply the corresponding
local inequality, once the displayed integer comparison is verified. -/
theorem local_of_integer_values (D : Configuration (Fin 7) Unit)
    (hs : D.Simple) (ht : D.TriangleFree) (values : Fin 7 → ℤ) (T : ℚ)
    (hg : ∀ i, groupNumerator D i = values i) (hT : subsetTarget D = T)
    (hcompare : (((∑ i, values i : ℤ) : ℤ) : ℚ) ≤
      T * ((5040 : ℚ) * (commonDenominator : ℚ))) :
    (∑ b, (blocks b).coefficient D) ≤ target ℚ D := by
  rw [total_sos_ordered, target_eq_subsetTarget D hs ht, hT, orderedNumerator_groups]
  simp_rw [hg]
  have hd : 0 < (5040 : ℚ) * (commonDenominator : ℚ) := by
    exact mul_pos (by norm_num) commonDenominator_pos
  exact (div_le_iff₀ hd).mpr hcompare

end FiniteFlagAlgebra.Flag7LocalCore
