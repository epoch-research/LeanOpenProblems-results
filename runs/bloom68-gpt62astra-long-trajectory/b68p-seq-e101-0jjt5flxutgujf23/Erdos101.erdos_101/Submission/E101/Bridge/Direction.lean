import Submission.E101.Bridge.DirectionExit
import Submission.E101.Bridge.Run

/-!
# From a direction at infinity to the calibrated terminal

Namespace `E101.Bridge.Direction`. Main interfaces:

* `direction_exit`: the finite projection lemma on **assigned rows**. The
  dense restriction uses `Sampler.restrict_table` with one duplicated sum
  at `t = 1`; only self-differences are unscaled. Distinct common offsets
  give `quotient_width`. `Incid.projection_bound_quotients` (the ordered
  real incidence estimate for parallel covers) gives linear size of the
  **full** difference set. `private_values` chooses one vector per used
  direction. Constants do not depend on the coefficient or dimension.
* `special_exit`, `selected_iff`: apply this in the scalar extension of
  the private name chart, using `Special.normalized` and `real_offset`.
  The selected fourth vector depends only on the actual fourth key.
* `calibrated_crop`: the original physical camera produces per-name unit
  multiples of `(1,v,h)` satisfying `A+B=C`, `A+λB=D` on the same rows,
  with `λ = -α/(1-α)`. `calibrated_bound` addresses the permuted slots of
  a real code through `Run.Banks`, and applies `Packet.terminal_bound`.
  Only incidence and the true cap are used on one simultaneous redraw.
* `PhysicalTables`, `physical_tables`, `no_physical_tables`: refine the
  existential `Breadth.Tables` at the witness, using the original camera
  at `B.π z`. `TablesWith.forget` recovers the unrefined proposition.
* `no_hyper`, `no_stationary_exit`, `chart_broad`: remove the stationary
  exit from `chart_broad_or_exit`. For `Periods.k₀` the existing broad
  obstruction also applies (`no_public_camera` below).

Strict build with compiled prerequisites, from `kernel/`:
```
./build.sh E101/Bridge/Direction{Count,Restriction,Offsets,Fibers,Names,Special,Lab,Camera,Selection,Cut,Assigned,Terminal,Exit,,Audit}
```
-/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process MeasureTheory
noncomputable section

/-- Optional joint handoff in the public algebraic field: neither exit is
possible. For a general countable subfield the direction endpoint is
`chart_broad`, without asserting an unavailable broad obstruction. -/
theorem no_public_camera {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Cell Ω]
    [MeasurableConstVAdd Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {m : ℕ}
    (L : Law Periods.k₀ μ gap X m) (hg : 0 < gap) : False := by
  obtain ⟨B,d,_,K,broad,_⟩ := chart_broad L hg
  exact Run.no_broad K hg broad

end
end E101.Bridge.Direction
