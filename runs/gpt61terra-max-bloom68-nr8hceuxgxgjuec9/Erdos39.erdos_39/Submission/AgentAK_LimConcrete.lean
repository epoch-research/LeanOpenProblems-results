import Submission.AgentAK_LimStages
import Submission.AgentAK_Concrete

/-!
# The near-optimal concrete real-log tower

The same uniform slope is reused across all stages.  This file constructs
and counts the raw stages, and establishes unconditional Sidonicity and
infinitude after conflict deletion.  The density estimate is proved in
later files.
-/

open Filter MeasureTheory
open AgentAK

namespace AgentAKLim

noncomputable def realLogTower (α : Slope) : ℕ → Finset ℕ := realLogStages α.1

noncomputable def realLogStart : ℕ := Classical.choose (eventually_atTop.mp realLogStage_population)

theorem realLogStart_spec : ∀ i ≥ realLogStart, ∀ α : Slope,
    limPopulation i ≤ (realLogTower α i).card := by
  intro i hi α
  exact Classical.choose_spec (eventually_atTop.mp realLogStage_population) i hi α.1 α.2.1 α.2.2

theorem realLogTower_sidon_stages (α : Slope) (i : ℕ) : IsSidon (realLogTower α i : Set ℕ) :=
  realLogStage_sidon α.1 i α.2.1 α.2.2

theorem realLogTower_categories (α : Slope) : StageCategories (realLogTower α) :=
  realLogStages_categories α.1

theorem realLogTower_bound (α : Slope) (i x : ℕ) (hx : x ∈ realLogTower α i) :
    1 ≤ x ∧ x ≤ limCutoff i := realLogStage_bound α.1 i x hx

/-- The single set obtained by deleting the lower endpoint of every
conflict edge in every stage. -/
noncomputable def realLogDeletedSet (α : Slope) : Set ℕ := deletedUnion (realLogTower α)

theorem realLogDeletedSet_sidon (α : Slope) : IsSidon (realLogDeletedSet α) := by
  apply AgentP.conflictDeletion_global_sidon
  · exact realLogTower_sidon_stages α
  · exact realLogTower_categories α

theorem realLogDeletedSet_infinite (α : Slope) : (realLogDeletedSet α).Infinite := by
  apply AgentP.conflictDeletion_infinite_of_nonempty_tail (realLogTower α) realLogStart
    (realLogTower_categories α)
  intro i
  have hpop := realLogStart_spec (i+realLogStart) (by omega) α
  have hpos : 0 < limPopulation (i+realLogStart) := by
    rw [limPopulation_eq_pow]
    positivity
  exact Finset.card_pos.mp (lt_of_lt_of_le hpos hpop)

#print axioms realLogStart_spec
#print axioms realLogTower_sidon_stages
#print axioms realLogTower_categories
#print axioms realLogDeletedSet_sidon
#print axioms realLogDeletedSet_infinite

end AgentAKLim
