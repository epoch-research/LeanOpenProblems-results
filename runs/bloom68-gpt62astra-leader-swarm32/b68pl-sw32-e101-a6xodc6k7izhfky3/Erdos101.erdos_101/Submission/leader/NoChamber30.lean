import Submission.ChamberSignature8
import Submission.LawFrame8
import Submission.PlotCatalogue14
import Submission.FullPlot23
import Submission.AtlasZero15

/-! # A connected arithmetic chamber carrying actual physical regions is impossible

The row catalogue and the retained ordinal web are constructed from one drawing
of the selected sites of the original physical region.  No condition on charts
or finite-place frequencies is imposed on this region. -/
namespace Erdos101.NoChamber30
open PrimaryType8 Stencil8 ActiveChart8 SquareErgodic15 MeasureTheory Filter Stationary8
open AtlasRoot15 AtlasSpatial8 ModelObserve30
open scoped Classical
noncomputable section
variable {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {A : FieldFamily Ω ι}
    {μ : Measure Ω} {B : ZAction μ} {C : Coordinates A Lattice} {T : Moves C B.run}
    (J : Chamber B C (fun w => Nonempty (Physical8.Region.{0,0,0} C w))) (Z : J.Law T)
private local instance : ∀ x : J.support.s, NumberField (ActiveChart8.E (J.support.coords C) x) := J.number

private theorem impossible
    (hb : ∀ w, RowBook.{0} (model Z.atlas) w)
    (hw : ∀ w, Nonempty (AtlasGood15.Realization.{0,0} ((model Z.atlas).hot w) (AtlasDisk15.rays (model Z.atlas) w))) : False := by
  let _ : NumberField Z.K.1 := Z.num_field
  let _ : NeZero Z.d := ⟨Z.dim_pos.ne'⟩
  let _ : IsProbabilityMeasure Z.ν := Z.prob
  have hp := AtlasZero15.zero_of_connected (model Z.atlas) (Z.action J) Z.realPlace
    (measTests Z.atlas) (Z.slots_meas) (fun g => .of_forall fun w => by
      obtain ⟨hh,F,s,hs⟩ := Z.rechart_data J g w
      exact ⟨⟨hh,F,s,fun x _ i => hs x i⟩⟩)
    (fun g => .of_forall fun w => (Z.source J g w).2.1)
    (.of_forall fun w => (Z.source J 0 w).2.2.1)
    (.of_forall fun w => (Z.source J 0 w).2.2.2)
    (.of_forall fun w _ => hb w) (.of_forall fun w _ => hw w)
  exact Z.true_positive J |>.ne' hp

private theorem at_sample (w : J.Sample Z.K Z.d) :
    RowBook.{0} (model Z.atlas) w ∧ Nonempty (AtlasGood15.Realization.{0,0} ((model Z.atlas).hot w) (AtlasDisk15.rays (model Z.atlas) w)) := by
  obtain ⟨R⟩ := J.valid w.val.val
  let D := model Z.atlas
  let q := AtlasDisk15.rays D w
  let eval (a : Retained14.Slot (D.hot w)) := q (a.1.val,a.2)
  have H : R.selected.Drawn (K:=Z.K.1) eval := by
    have he : eval = fun a => Z.atlas.q (a.1.val,a.2) w := funext fun a => q_row Z.atlas w a.1.val a.2
    rw [he]
    exact Z.drawn J w R.drawn R.selected.id R.selected.onto R.selected.names
  obtain ⟨Q,Bweb,hr,hqr,hc⟩ := R.selected.plot_catalogue H
  exact ⟨rowBook_of_native D Bweb hqr hc,⟨AtlasGood15.Realization.of_restricted_read q R.Y R.onto R.pair R.listed
    R.inc R.sat (Physical8.raw C w.val.val.val) R.cmp Q hr⟩⟩

/-- The number-field branch of the source dichotomy, with its frozen
    original-world physical interface. -/
theorem no_chamber : Stationary8.NoChamber := by
  intro Ω ι mΩ ci A μ B C T J Z
  exact impossible J Z (fun w => (at_sample J Z w).1) (fun w => (at_sample J Z w).2)

end
end Erdos101.NoChamber30
