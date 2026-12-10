import Submission.E101.Bridge.RunEntrance
import Submission.E101.Bridge.RunTerminal

/-!
# The concrete broad-camera two-pass run

`native_crops L hg hb` builds the simultaneous crops from the actual
`Camera.Law Periods.k₀`. It gives a fixed number field and nonzero menu,
`δ,B > 0`, **one valid patch-liftable sample**, and one `2 × 2` word on
unbounded physical sides `n`. Each `Crop` has at least `δ n²` distinct
live cells in the physical box, on at most `B n` canonical names. Its two
identities use inputs 0,1, outputs 2,3, and one real unit per name on
`(1,velocity,intercept)`. `physical_crops` forgets the coefficient field.

* `simultaneous_event`: first a fixed `s` and its field, then the exact
  `P = #Places (badPrimes F.cat)` (finite exceptions plus infinite places),
  and only then `t` at new tolerances. For physical `n = (2R+1)s`, the
  second grid has radius `ceil(n/t)`; it uses floor *physical* addresses,
  not membership of the nominal cells. `Trial.second_pass` restricts the
  actual second tile to names touched by the first table there. Missed
  rows are charged by area packing, and every exceptional second wire
  costs at most `t` incidences. The price is at most `25(γ+P ε₂)n²`.
  Width uses the single central strip, not the sum of template lengths.
* `rationalCatalogue`, `rational_resolves`: fixed catalogue indexed by
  ambient list key and subset of slots. Only rationalizable sublists are
  admitted. `linear_extraction` specializes a generically invertible
  polynomial matrix to compare different K-models of that sublist. No
  frame on the touched slots and no stationary K-form on the second pass.
* `finite_crops` is the deterministic `from_ambient` client. `from_bills`
  combines the three measurable events without conditioning or independence.
  `often_on_one` uses their tail unions; `common_word` uses `frequent_word`
  on physical sides, after the arithmetic menu is fixed.
* `crop_bound` is the terminal client of `Terminal.Packet.terminal_bound`.
  It restores the exact named pairs, puts the two laws in `A+B, A+ρB`
  form, and uses the cap only on an arbitrarily close *single* finite
  redraw. Its threshold is uniform in the code. `no_broad` closes this
  branch, not the global existence/selection of a broad camera.

Strict build (with the Local, Weld and Packet prerequisites):
```
./build.sh E101/Bridge/Run{Sample,Often,Physical,Second,Finite,Sequence,Projection,Catalogue,Entrance,LabGeometry,Banks,Named,Redraw,Terminal} E101/Bridge/Run E101/Bridge/RunAudit
```
-/
namespace E101.Bridge.Run
open Process Camera MeasureTheory Filter

/-- A concrete positive-gap, active, patch-liftable camera over the public
algebraic field cannot be broad at codimension one. -/
theorem no_broad {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {m : ℕ}
    (L : Law Periods.k₀ μ gap X m) (hg : 0 < gap) : ¬ Breadth.Broad (Breadth.ofChart L) (m-1) := by
  intro hb
  obtain ⟨B,_,δ,hd,word,nz,z,valid,lift,hit⟩ := physical_crops L hg hb
  obtain ⟨M,deny⟩ := crop_bound (B := B) hg hd word nz
  obtain ⟨n,large,⟨C⟩⟩ := frequently_atTop.mp hit M
  exact deny n large (X z) valid lift C

end E101.Bridge.Run
