import Submission.E66PaidMedium
import Submission.E66NativePay
import Submission.E66NearGlue

/-! # Near and medium endpoints for the installed tuned factory

There are no mathematical premises here. The only arguments of the three endpoints
are the two free tuning functions. The monitor set, slab and price are fixed on the
same physical plan for both gates.
-/
noncomputable section
namespace E66PaidMedium
open E66Layout E66Incidence E66Cohort E66RowTags E66PayBudget Filter

abbrev monitors (F : Factory {}) (s : ℕ) := firstLinks (F.schedule.layout s) 32

/-- The assembled policy: first 32 physical links (plus transition halos), the 128w
slab, and the clipped model prices. `macroPrice` does not look at the active set. -/
abbrev installedPolicy (F : Factory {}) :=
  E66NearGlue.z F (monitors F) (E66RowLocal.Policy.span F.schedule)

abbrev plan (F : Factory {}) :=
  E66NearGlue.priced F (monitors F) (E66RowLocal.Policy.span F.schedule)

/-- Literal assembler near gates at P3's actual degree `D₀`. -/
def nearGates (inner : ℕ → ℕ) (outer : Charge {}) : let F := tuned inner outer
    E66Assemble.NearGates (plan F) (E66NearReal.D₀ F) := by
  let F := tuned inner outer
  apply nearGatesOfScale (grid F (installedPolicy F)) (tuned_paid inner outer (installedPolicy F))
    rfl rfl (E66Policy.mon_sub F.schedule.layout (monitors F)) F.time.era_mono
  · exact E66Near.eventually_nearDyad_of_time (C := F.time) (level := F.level) rfl F.period_eq
      F.time_geometry F.level_le F.shape_poly F.count_poly F.spacing_poly (Eventually.of_forall fun _ => le_rfl)
  · exact E66NearGlue.degree_bigO inner outer

/-- Out-of-structure form of the subexponential charge, on the same `f.m,f.b,f.u`. -/
theorem nearBudget (inner : ℕ → ℕ) (outer : Charge {}) : let f := bill (tuned inner outer)
    E66NearCaps.SubexpBudget (fun k => (f.m k : ℝ)*f.b k*(loss f k : ℝ)) :=
  near_cost (tuned_paid inner outer (installedPolicy (tuned inner outer)))

/-- Literal medium-bad certificate for the same plan, on the same single cut used
by the complementary far receiver. -/
theorem bad1 (inner : ℕ → ℕ) (outer : Charge {}) : let F := tuned inner outer
    E66Medium.Bad1Certificate (plan F) (E66RowLocal.Policy.few (plan F).layout)
      (mediumDegree F.schedule (bill F)) := by
  let F := tuned inner outer
  exact certificate (T := F.time) (level := F.level) (grid F (installedPolicy F))
    (tuned_paid inner outer (installedPolicy F)) rfl rfl
    (E66Policy.mon_sub F.schedule.layout (monitors F))
    (E66Policy.top_mem F.schedule.layout (monitors F) (E66RowLocal.Policy.span F.schedule))
    rfl F.period_eq rfl F.time_geometry F.level_le F.shape_poly F.count_poly F.spacing_poly
    (Eventually.of_forall fun _ => le_rfl)

end E66PaidMedium
