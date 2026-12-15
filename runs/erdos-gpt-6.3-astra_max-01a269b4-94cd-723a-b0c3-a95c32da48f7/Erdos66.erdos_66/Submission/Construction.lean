import Submission.Schedule
import Submission.Concentration
import Submission.Simultaneous

/-!
# A basis with asymptotically logarithmically many representations

## Roadmap

The reference weights `f n = refSeq n` are the coefficients of
`(1-X)^(-1/2)`. In particular, `ref_conv` gives `f ∗ f = 1` exactly. We use
blocks `[exp b, exp (b+1))`, aiming for the density `√b * f n` in block `b`.
For the pairs from all blocks with larger index `b` we approximate the
reference convolution restricted to those pairs, times `b` (`BlockOK`).
Only two such indices can contribute to a given large target. `Limit` uses
compactness and the reference identity to finish from `FiniteBlocks`.

At the logarithmic threshold one should not simply take an independent
coin at each integer: for small relative errors, summing the usual tail
bounds over all targets would cost too much. Instead many integers share
a coin. The construction makes many different targets pose the *same*
concentration test, while keeping the multiplicities within a test small.

* `Finite` proves `finite_supply`. On prime cyclic groups it provides
  near-constant representation counts, and labels that distinguish all
  but a small fraction of the representations of each target. No pair of
  labels occurs more than twice. Crucially the cost in log-labels is small
  even after multiplication by the bound on the average representation
  count (`Supply` in `Target`). The designs use indexed parabolas, a buffer
  for carries, and periodic lifting. To separate the two roots of quadratic
  equations economically, `LineColor` uses digit lifts in a number field
  and a single polynomial combining anisotropic forms of different odd
  degrees (`Detector`).
* `Schedule` places the designs in a sequence of CRT coordinates, with a
  sliding active window and slowly changing parameters. In `Model` the
  translations in one coordinate can depend on earlier priority digits.
  An eligible point is sampled using a key with low and high coordinates,
  labels and extra hashes. Its sampling rate compensates for the density
  of the eligibility conditions. `MeanBounds` uses periodic counting for
  the resulting weighted sums.
* For a target, candidate pairs are edges on keys. `Probability` bounds
  deviations of the weighted number of selected edges. For nearby blocks,
  `Entropy` bounds the number of different graphs by coding each one with
  a short header and diagrams of the paths through the common digits.
  Contracting and expanding the blocks slightly allows these tests to be
  made without recording the exact integer positions of the edges. The
  ordinary and exceptional edges are tested separately (`Verification`).
* At larger separations we can afford to test all targets because the
  expected counts are small. `Trim` bounds the multiplicity of a key pair
  by exposing translations along finitely many paths and then testing the
  extra hashes. `Distant` treats all much earlier blocks together, using
  sparsity in progressions derived from earlier self-representation bounds.
* `Concentration` combines these estimates into the summable first-failure
  bound `Book.one_block`. `Simultaneous` schedules the thresholds and finds
  one choice of all tables in each finite truncation.
-/
namespace Erdos66

theorem finite_blocks : FiniteBlocks := simultaneous schedule Book.one_block

end Erdos66
