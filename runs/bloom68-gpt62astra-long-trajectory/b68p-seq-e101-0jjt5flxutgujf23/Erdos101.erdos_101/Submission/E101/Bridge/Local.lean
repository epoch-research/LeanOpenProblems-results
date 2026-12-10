import Submission.E101.Bridge.LocalFirst
import Submission.E101.Bridge.LocalSecond
import Submission.E101.Bridge.LocalClient

/-!
# From the concrete stationary camera to two local weld inputs

Namespace `E101.Bridge.Local`. Take `L : Camera.Law k μ gap X m`, with the
measurable lattice action, `hg : 0 < gap` and
`hb : Camera.Breadth.Broad (Camera.Breadth.ofChart L) (m-1)`.
`L.two_le` already gives the requested dimension bound. `A = 2` works.

* `exists_data L hg hb hA` fixes `a,B > 0` *before* either tolerance. For
  any `ε,β > 0`, **every sufficiently large integer side** `s` admits
  `d : Data L A a B ε β s`. `d.cat` is an `Arithmetic.listCatalogue` of
  literal vectors, not a set of distinct projective values. `d.b_eq`
  identifies the slice budget with `floor(ε*s)`. `d.realized`, `d.regular`
  give genuine locally finite valid realizing roots of every key. `d.descent`
  and `d.k₀Descent` require no crop and no global rational frame.
* `d.G z u`, `d.key z u`, `d.num z u i`, `d.frame z u` and `d.Y u z` are
  measurable. `d.Y` is the translated root bad bill, not a squared strip
  count. `d.ae_tiles : ∀ᵐ z, d.At z`; on this *one* event `hz.cost_eq`
  identifies it with `(1 + pairMass.toReal/s²) 1_bad` on all tiles, and
  `hz.finiteMass` excludes the infinity convention. `d.mean_Y u ≤ β`
  (i.e. its **integral** is at most `β`), `d.prob_bad u ≤ β` in the same
  sense for failure probabilities. No independence or ergodicity under a
  tile sublattice is used. `LocalPorts`, `LocalRates`, `LocalBill` derive
  the estimates from the full-drawing role kernels, strip, box and crossing
  limits. No rows are masked to obtain transversality.
* On a good tile the **entire** physical list has width at most `B*s` and
  at least `2*a*s²` actual sites are in the half-open physical tile.
  `hz.slots`, `hz.literal`, `hz.placed` and `hz.root_cap` give the slot
  bijection, translated display value, common inverse camera lift to the
  root, and the root-coordinate slice cap. `receive` reselects the new
  representative even if it is far from the tile. No free matrix parameter.
* `first_and_reuse L hg hb hA hl` supplies reusable rates and a first
  `t : FirstRates m gap a B loss`. For any first `d` at those tolerances,
  `t.event d ... o hr` gives a measurable event of probability `≥ 1-loss`
  with a `complete_crop` patch `P`, `C : Complete ... P`, `P.Run` and
  `P.Paid`. The good bit is `d.cut H z` on a finite halo `H`; it is false
  outside. The integer parameters are `d.r = ceil(a*s²)`, `d.N = floor(B*s)`,
  `d.e = m*d.b`. The atlas is `hz.atlas C`, its seed reading `hz.atlas_read`,
  its marked interpolation `hz.marked` on true rows. The fixed first menu
  and descended field precede the radius and the choice of sample.
* Choose a **new** `Data` at second tolerances (e.g. after fixing the first
  place set), on the same base and in the same root display. `d.cover_event`
  controls missed actual rows on *any* deterministic finite second grid.
  `hz.cover_load` includes all four canonical names and bounds the true
  per-wire load on a subchunk by `s`. For an origin-centered first crop of
  physical side `n ≥ s`, `d.second_event` pays the full second missing plus
  slice/load bill by `25*(γ + places*ε)*n²` with failure probability
  `≤ β/γ`. No divisibility assumption. `d.central_strip`, `d.central_event`
  give a **single** central strip/used-name bound `B*side s R` with
  arbitrarily high probability along growing radii. These bounds are for
  geometric inputs; no second-pass algebraic alignment or global arithmetic
  conclusion is assumed.

With kernel prerequisites already built, from `kernel/`:
```
./build.sh E101/Bridge/Local{Ports,Geometry,Rates,Mass,Bill,Chart,Data,Tiles,Crop,Cover,First,Second,Client} E101/Bridge/Local E101/Bridge/LocalAudit
```
-/
