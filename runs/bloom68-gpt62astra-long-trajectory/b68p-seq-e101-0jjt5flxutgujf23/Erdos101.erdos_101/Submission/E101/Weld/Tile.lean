import Submission.E101.Weld.TileArity
import Submission.E101.Weld.TileClient
import Submission.E101.Weld.TileComplete
import Submission.E101.Weld.TileField
import Submission.E101.Weld.TileMass
import Submission.E101.Weld.TileProducer

/-!
# Finite physical weld (`E101.Weld`)

**Apply `Descent.crop` with `F := catalogue.descend`** for literal templates
in an algebraic extension of `ℚ`, such as `k₀`. `F.K`, the rationalized
catalogue and `F.cat.exceptions ⊂ HeightOneSpectrum (𝓞 F.K)` depend on the
catalogue alone. `finite_weld` is the entry with a given number-field menu;
`Atlas.all_places` compares **any ordered pair** of retained seeds. No union
of the divisor supports of the charts in a growing crop is taken.

* `Patch` has real `(t,y)` sites and whole wires `y = h+vt`. It uses the
  kernel normalization `|v| ≤ 1`, sup-spacing `≥ 1`. There are four named
  roles, but a speed gap is needed only between ports 0 and 1. Neither
  all-distinct speeds nor a cap on unmarked concurrence is assumed.
  `s ≥ 1` is an integer; tile `u` is half open with lower left corner `su`.
  `wires A s u` is the **entire** offset strip in the bank at that corner,
  `A ≥ 2`. `complete_crop` realizes every strip and every row on a finite
  halo in a `Valid` sample with locally finite representative strips.
* Good tiles have list size `≤ N`, at least `r + e*s` sites, and injective
  numbering by slots of a template. A proper hyperplane contains `≤ b`
  slots in each template; repeated column rays do not reduce this count.
  `template_cap` transports breadth through a change of basis and slot
  numbering, `trim_catalogue` trims a countable list mark with an L¹ bill,
  and `Catalogue.number_field` retains the cap in the generated field.
  The `Atlas` needs only pairwise relative matrices and a shared whole-wire
  reading at each target; `Atlas.ofFrames` builds it from common rays and
  ambient frame placements. No independent chart changes per row.
* Write `d` for an integer with `d*gap ≥ 4`, `m` for the chart dimension.
  Use `e ≥ m*b`, `0 < η ≤ 1/32` and `Run.slack`. In rate units, if
  `r ≥ a*s²`, `N ≤ B*s`, `e ≤ ε*s`, it suffices that
  `(2*(d+2)+1)²*(B*ε + η) < a²*(1-η)/64`. See `Patch.slack_of_rates` and
  `Patch.exists_slack_rates`. These choices do not depend on the menu, `S`
  or the index radius `R ≥ 1`. Good labels can be false outside the halo.
* **Single uncolored bill.** `J_u = #(contacts s u)` counts ordered
  port-0/port-1 wire pairs meeting in `u`, not distinct meeting locations.
  `Y_u = (1+J_u/s²) 1_bad`. For central square `Q_R`, set `K = 9*(d+2)*R`.
  `Paid` means `9 Σ_{Q_{R+K}} Y ≤ η*loss*|Q_R|`. `maximal_bill` and
  `many_seeds` give at least `(1-loss)|Q_R|` seeds with every centered
  average through `K` at most `η`. On each good tile, after charging at
  most `e*s` rows, every residual/all-few test emits `r` all-four rows.
  `wire_load`, `cross_addr`, `pair_bill`, `physical_test` derive the
  mixed-product test from actual physical addresses. The overlap and
  doubling argument is applied only *after* that derivation.
* **Two kinds of all/few in the same crop.** `SubfieldTest.all_or_cover`
  proves the foreign trace lies in ≤ `m` proper source hyperplanes, or the
  relative matrix is scalar times a rational invertible matrix (equality
  of the entire forms, `Descends.form_eq`). Hence the seed forms coincide.
  At a prime, color outside the target field form as minus; foreign good
  tiles still pay at most `m*b` exceptions. On native tiles `Clean.cap`
  and `Normal.parallel` give all/few in the actual residue field, for every
  nonzero residual rank. A singular vs identity seed comparison would force
  opposite signs for the same target covector. This is impossible. The
  rational lift of a matched transition is chosen **before** the prime.
* **Result.** `loss < 1` gives a reference seed. Its matched tiles have
  ≥ `r * #retainedTiles` actual rows. At every `p ∉ S` their relative
  `GL_m(K)` matrices belong to `Kˣ GL_m(O_p)` (`Local.Match`). The
  valuation subring is taken inside `K` itself; `Match.same_lattice` gives
  equality of the actual rational local lattices up to homothety. Unit
  matrices remain units after extension to the completion. `used_le_of_strip`
  gives O(physical side) distinct witness names from one central strip
  bound, not a sum of tile arities.

**Producer boundary.** `weld_event` needs an a.e. `Run` and an uncolored
nonnegative integrable majorant for the bad bill, with per-tile means `≤ β`
where `9*haloFactor d*β ≤ η*loss²`. It returns one event of probability
`≥ 1-loss` for the crop, not an almost-sure assertion for all growing crops.
`contacts_eq_crossMass`, `contacts_le_full` and `eventually_bad_crossing_bill`
use the existing separated-strip kernels' **first** moments / L¹ crossing
law. No second moment of a total strip count or test of adaptive marked
partners. Still to assemble from the chosen stationary camera record:
simultaneous high-probability site-density, full-strip arity and moving
breadth tests, measurable ordered-list charts on the translated grid, and
the identification of their two true port banks with the strip kernels.
These are producer obligations, not hypotheses that good tiles already
agree, have persistent majorities, or obey a mixed-density estimate.

**Client boundary.** `Catalogue.with_coefficients` allows enlargement by
finitely many template coefficient supports. Given reference representatives
primitive outside this enlarged set, `Match.unit_ratios` yields unit ratios
of the wire multipliers on a matched tile. No global primitive section,
`S`-unit log calibration, lift of additive labels, or final incidence
contradiction is asserted here.

Build with the existing kernel prerequisites from `kernel/`:
```
./build.sh E101/Weld/{Tiles,TileDyadic,TileOverlap,TileBudget,TileResidue,TilePhysical,TileTrim,TileEmit,TileBill,TileWeld,TileBasis,TileLocal,TileMenu,TileAtlas,TileSubfield,TileLift,TileFormWeld,TilePrime,TileEndpoint,TileMoment,TileRates,TileProducer,TileSource,TileComplete,TileMass,TileClient,TileArity,TileCatalogue,TileField,Tile,TileAudit}
```
-/
