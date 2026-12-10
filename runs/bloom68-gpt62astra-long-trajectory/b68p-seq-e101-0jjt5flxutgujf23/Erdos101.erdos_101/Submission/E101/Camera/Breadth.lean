import Submission.E101.Camera.BreadthCamera
import Submission.E101.Camera.BreadthWhole
import Submission.E101.Camera.BreadthReal
import Submission.E101.Camera.BreadthTests
import Submission.E101.Camera.BreadthVersions

/-!
# Moving breadth and the one-port hyperplane exit

Namespace `E101.Camera.Breadth`. Entry points:

* `select_of_not_broad`, `Selection.space`, `.touched`, `.space_move`, `.rank`:
  positive contact on an ergodic extension with the **exact original marginal**.
* `Selection.lower_of_parent_whole`, `cluster`, `select_color`, `descend`,
  `minimize`: the rank descent is in actual subspaces of the input chart.
* `broad_or_exit`: generic model API. `chart_broad_or_exit`: `Camera.Law` in,
  an actual full-rank `Camera.Law` on the broad branch, or a stationary
  `Hyper` and `Tables` on the exit branch. `Cut.π` tracks the parent and its
  camera. No re-choice of the public field across crops.
* `heavy_iff_covector`, `heavy_iff_occurrences`, `broad_iff_real`,
  `broad_iff_banks`, `Broad.finite_crops` are alternate list/crop interfaces.
  `select_of_density` accepts a positive finite-crop whole-row/port source
  directly. `extension_slice` includes hyperplanes over an overfield.
* `strict_base`, `actionOf`, `strict_change` for versions modulo null sets.

**Proof of selection.** At the bad scales choose one flat and a finite list of
its representatives by countable Borel search. Fix a bank (a union bound, not
four independent samplings). In the larger rooting square, a wire in the old
strip is seen in the new unit bin for at least one height per time. Re-select
the representative *after* moving the wire. The expected unit-bin observation
is therefore positive uniformly along a subsequence. The unmarked first moment
is an integrable majorant for this finite continuous-fiber test.

We use incidence bits on named rows instead of transporting a Grassmannian.
For every finite list the assertion that all indicated rays fit in **one**
rank-bounded space is a Borel base test on a clopen keep cylinder. After
stable compactness take the span of the surviving readings. Finite generation
proves its dimension bound; common ray transport proves its a.e. covariance.
The unit-bin test vanishes on the empty mark, so by stationarity there is
positive root contact, retained on a fixed-marginal ergodic component.
Dimension *can* drop; no closedness of an exact-rank stratum is assumed.

**Descent.** Minimize the rank of a whole-row thinning over all extensions
(composable `Cut`s). Positive whole rows in a proper flat give a smaller
competitor. When port `a` is inside `S`, each other port gives the same color
`S + k q`; each outside name fixes that color. In a crop, a pair determines
the row. Thus `sqrt(e_T)` is at most the number of names of that color, and
summing gives the linear budget. Choosing a largest cluster and applying the
whole-row selection test gives rank at most `dim S + 1`. Only codimension one
can remain in the minimum. Thin to a positive fixed inside port. The two
outside affine coefficients are chart-invariant, so one pair is frozen across
unbounded crops. The fourth name is a direction, **not** a calibrated length.
`Special.normalized`, `.normal_eq_iff`, `.direction_eq_iff`, `.real_offset`
and `.lift_table` give the special table, distinct supporting offsets and its
separate simultaneous cap lift. This module does not assert the finite
direction theorem or a contradiction from a single three-term addition.

With the kernel prerequisites built, from `kernel/`:
```
./build.sh E101/Camera/Breadth{Base,Chart,Lists,Selection,Moving,Cut,Cluster,Colors,Descent,Whole,Affine,Freeze,Exit,Finite,Real,Tests,Coordinates,Camera,Versions,,Audit}
```
-/
