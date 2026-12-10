import Submission.Source21
import Submission.TrueRoles8
import Submission.ReadyPlot7

/-! The plot of **all** retained sites on the given fiber, before restricting to its
selected component. Its point coding uses the coordinates of the original world. -/
namespace Erdos101.Source21.Stage.Fiber
open WebSequence3 WebCharts3 WebOrbit3 Seed.Ordinal
noncomputable section

variable {s : Data} {A : Stage s} {w : Scene} (X : A.Fiber w)
local notation "M" => Pointer.orbitFrame (orbit s X.h)
local notation "kept" => fun g : Rank => Pointer.shift (pointer s) g (Prod.fst w) ∈ A.K
local notation "Lab" => Subtype (Web.Retained (Frame.web (M)) (Frame.mask (M) A.K))

/-- Raw point equality, including comparisons across roles, is exactly equality of
original decoded sigma-row names. In event indices the forward rank is `e.val.val`. -/
theorem codesPoints : (orbit s X.h).CodesPoints A.hot
    (fun a => RowReach27.point ax w.1 a.1.val a.2) := by
  let _ := RankField27.order w.1
  let _ := RankField27.field_strict w.1
  apply ((orbit s X.h).codesPoints_iff_occurs A.hot _).2
  intro e f i j
  exact ((M).occurs_same (e,i) (f,j)).trans
    (PrimaryGeo12.sigma_row_point ax fwd bwd w.1 (RankField27.coords w.1)
      X.match_field X.admits X.h.legal X.h.covered e.val f.val i j)

/-- No change of web, labels or incidence: only retained events are reindexed by rank. -/
def primaryPlot : Retained14.Plot (kept)
    (fun a => RowReach27.point ax w.1 a.1.val a.2) Lab (Subtype ((M).mask A.K)) :=
  X.R.plot A.hot _ X.codesPoints

theorem primaryPlot_ev_surj : Function.Surjective X.primaryPlot.ev :=
  X.R.plot_ev_surj A.hot _ X.codesPoints

theorem primaryPlot_simple : Seed.PairLinear (fun l e => l ∈ X.primaryPlot.W.rows e) :=
  X.R.plot_simple A.hot _ X.codesPoints

theorem primaryPlot_rows_at (z : Subtype (kept)) (l : Lab) :
    l ∈ X.primaryPlot.W.rows (X.primaryPlot.ev z) ↔ ∃ i, X.primaryPlot.name (z,i) = l :=
  X.R.plot_rows_at A.hot _ X.codesPoints z l

theorem primaryPlot_rows (e : (M).mask A.K) (l : Lab) :
    l ∈ X.primaryPlot.W.rows e ↔ ∃ i, l = X.primaryPlot.name ((orbit s X.h).rankEquiv A.hot e,i) :=
  X.R.plot_rows A.hot _ X.codesPoints e l

theorem primaryPlot_name_surj : Function.Surjective X.primaryPlot.name :=
  X.R.plot_name_surj A.hot _ X.codesPoints

end
end Erdos101.Source21.Stage.Fiber
