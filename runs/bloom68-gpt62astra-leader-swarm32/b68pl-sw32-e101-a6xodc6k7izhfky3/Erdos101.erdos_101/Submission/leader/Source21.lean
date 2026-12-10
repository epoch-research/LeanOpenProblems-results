import Submission.WebBoundary3
import Submission.Cut7
import Submission.CoreReady21
import Submission.ComponentApply27
import Submission.FieldGeo27

/-! The stationary selected component, with its true decoded web and field,
from just the sequence furnished by failure of the original bound. -/
namespace Erdos101.Source21
open MeasureTheory WebSequence3 WebWorld3 WebCharts3 WebOrbit3
noncomputable section

abbrev Scene := ComponentApply27.Scene (RankLaw27.Meta Unit RankFiniteWiring3.D) RankFiniteWiring3.K
abbrev Rank := ℤ × ℤ

theorem cut (s : Data) : ∃ K : Set Ω, K ⊆ (pointer s).hot ∧ 0 < law s K ∧ Nonempty ((pointer s).Cut K) :=
  Cut7.exists_cut.{0,0,0} (pointer s) (stage s).1
    ((stage s).2.mono fun ω h => ⟨Event ω, (atlas s h).Row, ⟨orbit s h⟩⟩)

/-- Component names are the entire rank-grid masks of connected sets, not row IDs. -/
theorem ae_finite (s : Data) {K : Set Ω} (hK : K ⊆ (pointer s).hot) (U : (pointer s).Cut K) :
    ∀ᵐ ω ∂law s, ComponentApply27.FiniteMarks ax K ω := by
  filter_upwards [(stage s).2, FieldGeo27.ae_agrees s.side s.c s.hs,
    (pointer s).ae_prepared U] with ω h hm hR
  obtain ⟨R⟩ := hR (orbit s h)
  apply R.finite_marks (ComponentApply27.reachMask ax K ω) (fun _ hz => hK hz)
  intro e f he hf i hr
  have same := (FieldGeo27.orbit_row_iff ax dir (readerData s) flip_dir (accurate s h)
    h.legal h.covered hm i e f).mp hr
  have p : RowReach27.reach ax K ω e.val f.val := .single ⟨he, hf, i, same⟩
  funext t
  apply Bool.eq_iff_iff.mpr
  rw [ComponentApply27.reachMask_true, ComponentApply27.reachMask_true]
  exact ⟨fun q => (RowReach27.reach_symm ax K ω p).trans q, fun q => p.trans q⟩

structure Stage (s : Data) where
  K : Set Ω
  hot : K ⊆ (pointer s).hot
  positive : 0 < law s K
  U : (pointer s).Cut K
  ν : Measure Scene
  selected : ComponentApply27.Selected ax K (law s) ν

/-- The outer law is the stationary extension with positive selected root
intensity. Projection recovers exactly the original unrestricted law. -/
theorem exists_stage (s : Data) : Nonempty (Stage s) := by
  obtain ⟨K,hKh,hKp,⟨U⟩⟩ := cut s
  obtain ⟨ν,hn⟩ := ComponentApply27.exists_extension ax K U.measurable (law s)
    (RankLaw27.invariant s.side s.c) (ae_finite s hKh U) hKp
  exact ⟨⟨K,hKh,hKp,U,ν,hn⟩⟩

namespace Stage
variable {s : Data} (A : Stage s)

structure Fiber (w : Scene) where
  h : Good s w.1
  R : (pointer s).Ready A.U (orbit s h)
  match_field : FieldGeo27.Matches w.1
  admits : FieldGeo27.Admits ax w.1
  geo : ComponentApply27.Geometry ax A.K w

/-- Every a.e. statement on the component process can be made on the very
same primary field, `Ready`, saturated masks, and cap/real realizations. -/
theorem ae_fiber : ∀ᵐ w ∂A.ν, Nonempty (A.Fiber w) := by
  filter_upwards [A.selected.pull_ae (stage s).2,A.selected.pull_ae ((pointer s).ae_prepared A.U),
    A.selected.pull_ae (FieldGeo27.ae_agrees s.side s.c s.hs),
    A.selected.pull_ae (FieldGeo27.ae_admits s.side s.c ax s.hs s.W s.card_le_side (realRaw s)), A.selected.geometry]
    with w h r m a g
  obtain ⟨R⟩ := r (orbit s h)
  exact ⟨⟨h,R,m,a,g⟩⟩

lemma exists_hot (p : Scene → Prop) (hp : ∀ᵐ w ∂A.ν, p w) :
    ∃w : Scene, w.2 0=true ∧ p w ∧ Nonempty (A.Fiber w) :=
  Measure.exists_mem_of_measure_ne_zero_of_ae A.selected.root_pos.ne' (ae_restrict_of_ae (hp.and A.ae_fiber))

end Stage

/-- Acyclic boundary with exactly the official goal type. -/
theorem goal_of_no_stage (deny : ∀(s : Data),Stage s → False) : WebBoundary3.Goal :=
  WebBoundary3.goal_of_no_data fun s => (exists_stage s).elim (deny s)
end
end Erdos101.Source21
