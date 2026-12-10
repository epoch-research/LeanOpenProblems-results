import Submission.E66PaidFar
import Submission.E66PaidMediumNative

/-! # The raw far tail on the same installed plan as the near and medium gates -/
noncomputable section
namespace E66PaidFar
open E66Cohort E66RowTags E66PayBudget E66PaidMedium E66FarGlobal Filter

/-- Both tuning functions are free; the grid, bill, calendar and activation are
those of the actual factory used by the other two receivers. -/
theorem tuned_rawTail (inner : ℕ → ℕ) (outer : Charge {}) : let F := tuned inner outer
    RawTail (plan F) (R (plan F) (E66RowLocal.Policy.few (plan F).layout)) := by
  let F := tuned inner outer
  apply rawTail (T := F.time) (grid F (installedPolicy F)) (tuned_paid inner outer (installedPolicy F))
    rfl (E66Policy.mon_sub F.schedule.layout (monitors F)) _ rfl
  refine ⟨rfl,F.period_eq,F.time_geometry,F.level_le,monotone_nat_of_le_succ ?_,F.level_grows,
    F.shape_poly,F.count_poly,F.spacing_poly,Eventually.of_forall fun _ => le_rfl⟩
  intro r
  change F.schedule.level r ≤ F.schedule.level (r+1)
  rcases F.schedule.step r with eq | eq
  · exact eq.ge
  · exact eq ▸ Nat.le_succ _

end E66PaidFar
