import Submission.SourceRegion14
import Submission.SourceFamily21
import Submission.RegionSeed7
import Submission.Conull8

/-! A physical counterexample sequence has a nonalgebraic-word event of positive
intensity, or a positive stationary arithmetic chamber whose every sample draws the
entire selected physical region. All ingredients below use the *same* component law. -/
namespace Erdos101.Source21
open MeasureTheory WebSequence3 WebCharts3 SceneStencil27
variable {s : Data} (A : Stage s)

abbrev Physical (w : Scene) := Nonempty (Physical8.Region.{0,0,0} (C ax) w)

abbrev Stage.Chamber (A : Stage s) := Stationary8.Chamber (SceneAtlas27.action ax A.selected) (C ax) Physical

theorem Stage.branches : 0 < A.ν {w | ¬ (C ax).system.alg w} ∨
    ∃ J : A.Chamber, Nonempty (J.Law (SceneAtlas27.moves ax)) := by
  let _ := A.selected.probability
  refine Stationary8.branches (SceneAtlas27.action ax A.selected) (C ax) Physical
    (SceneAtlas27.moves ax) A.selected.root_pos ?_ ?_ ?_ A.ae_region
  · exact A.ae_mask_fg.mono fun w fg => SceneField27.fg_of_active w fg
  · filter_upwards [A.ae_fiber] with w ⟨X⟩
    exact SceneAtlas27.connected ax X.geo X.admits (fun z hz => A.hot_tags w z (X.geo.active hz))
  · exact A.ae_region.mono fun _ ⟨R⟩ => R.hasSeed

/-- Only the intrinsic arithmetic obstruction remains once a.e. algebraicity of
closed-word holonomies has been established. -/
theorem Stage.chamber_of_alg (alg : ∀ᵐ w ∂A.ν,(C ax).system.alg w) :
    ∃ J : A.Chamber, Nonempty (J.Law (SceneAtlas27.moves ax)) :=
  A.branches.resolve_left fun pos => pos.ne' (ae_iff.mp alg)

end Erdos101.Source21
#print axioms Erdos101.Source21.Stage.branches
