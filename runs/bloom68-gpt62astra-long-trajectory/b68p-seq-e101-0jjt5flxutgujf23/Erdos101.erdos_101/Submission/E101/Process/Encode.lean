import Submission.E101.Process.EncodeValid
import Submission.E101.Process.EncodeBoundary
import Submission.E101.Process.EncodeGlobal

/-!
# Public finite-source interface (`E101.Process`)

* `encode S`, `rootCode S g`, `siteCell S r`, `rootOff S g w` use the true
  rows/names of `Restart.Sample`. `root_live_iff`, `root_same_iff` and
  `root_{pos,vel,off}_of_cell` are the coordinate and name dictionary.
* `root_same_data`, `root_role_of_same`, `root_cross_vel`, `root_separated`,
  `root_nonwitness` and `root_patchLift` give validity after **every** shift;
  the lift simultaneously realizes the complete finite marked patch.
* `rootWindow L = rootAxis L ×ˢ rootAxis L` has `(2*L+5)^2` origins.
  `rootLaw S` puts equal mass on each origin, *not* on each distinct code.
  `integral_rootLaw` reduces expectations to `sampleMean`. At the origin,
  `sampleMean_live_exact` counts every row exactly once, and
  `integral_rootLaw_live_lower` gives the uniform lower bound `c/49`.
  `rootWindow_boundary_card`, `tendsto_rootWindow_boundary` control every
  fixed lattice translate of these very same windows.
* For `0 ≤ M`, `rootMean_stripWires_le` bounds the mean global number of
  used names of translated intercept `|h| < M` by `B*(M+1)`. The exact
  order of summation and integer-height estimate are `sum_stripWires_eq`,
  `strip_axis_card_le`. `distinct_eq_card_seen` identifies the code-only
  `distinct x M F` on local flags with a count of names, and
  `integral_rootLaw_distinct_le` gives the same expectation bound.
  `rootMean_listWitness_le` even allows a different list at each origin.
* `root_hasListWitness_iff` tests the global name count using an actual
  list of `n` flags. `isOpen_hasListWitness` and `rootLaw_sum_hasListWitness_le`
  give open layer events with a uniform bound on **their sum** over any
  initial segment of levels. `lowerSemicontinuous_real_distinct` handles the
  local finite-window observable directly. No exact cap in a limit is
  asserted: the cap here belongs to joint finite metric lifts.

From `kernel/`, with `Code` and `DenseSource` built:
```
./build.sh E101/Process/{EncodeBasic,EncodeWindow,EncodeValid,EncodeBoundary,EncodeWitness,EncodeOpen,EncodeStrip,EncodeDistinct,EncodeGlobal,Encode,EncodeAudit}
```
-/
