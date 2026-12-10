import Submission.E101.Linear.BundleGraph
import Submission.E101.Linear.BundleGauge
import Submission.E101.Linear.BundleScenery

/-!
# From a ranked core to transported full-profile readings

All new interfaces are in `E101.Bundle`.

* `exists_restricted_frame D hg hP eP bits mask b bound` works on the base of
  the thinned drawing. `P` supplies the full system; `X` supplies the live
  read slots. The only dimension bound is on lists of retained witnesses.
  `exists_framed_extension D hg` obtains the active mask and the frame together
  via `Process.Core.exists_ranked_extension`, with the original marginal.
* Given `F : ProfileFrame Ω r`, `F.eval z (i,0)` and `F.eval z (i,1)` are the
  two Borel rows of basis readings. `F.read_eq_sum`, `F.atTime_shift`,
  `F.parent_exact` give reconstruction, the time-origin change, and both
  directions of full-parent extendibility. `F.Frames` includes injectivity;
  `F.ae_dim` gives the genuine constant dimension. `F.Physical` packages
  the simultaneous name, affine-on-the-four-velocities, and padding laws.
* `F.T g z` is a linear equivalence on coefficients. `F.zero`, `F.add`,
  `F.shift` hold **everywhere**. Its matrix entries are `F.T g z (unitVec j) i`,
  measurable by `F.measurable_T`. `F.directionCocycle` transports one frozen
  seed on the compact unit sphere; `F.rescale_direction` records the common
  positive normalization. Raw affine readings are not bounded scenery tests
  without an envelope or clipping.
* For countable products use `BorelField.ofReads`, `Generators.field`, or
  `BorelField.ofBoundedGraph`. `V.frameOn r` gives an invertible `basisMap`,
  Borel columns, and inverse coordinates by actual pivot readings. The raw
  graph alone on a homogeneous base suffices for `exists_readFrame_of_graph`.
  For physical profile products `V.exists_profileFrame` and
  `exists_profileFrame_of_graph` do the ergodic reduction and strict rebasing.
* `F.exists_addGauge`, `F.exists_mask`, `F.exists_mask_parent` reframe *sums*
  and *images*, not the kernel of a newly thinned Jacobian. Only span
  covariance, not covariance of the particular supplied gauge list, is needed.
  `deficit_zero_iff`, `deficit_sum_cut_le`, `deficit_lt_after_adjoin_cut` and
  `Generators.measurable_deficit` give the quotient bookkeeping.

Build and audit with compiled Process, Motion and Scenery prerequisites, from `kernel/`:
```
./build.sh E101/Linear/Bundle{Read,Field,Mask,Lab,Ergodic,Transport,Parent,Full,Gauge,Graph,Scenery,,Audit}
```
-/
