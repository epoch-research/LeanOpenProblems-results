import Submission.Compression
import Submission.ILine
import Submission.IPop
import Submission.IPair
import Submission.ISlice
import Submission.ILocal

/-!
# From a short list to a rational centre

A certificate tests the residue `shift a d` through its reductions modulo
primes. The graph of `(d, rem a d)` is then covered, apart from few points,
by integral lines. The two large prime factors let us make the centre of
alignment independent of the first prime.
-/

namespace E970
open Inc Loc

theorem local_of_rat (hr : RatCol.RatBound) : LocalGain :=
  local_of_slice (slice_step consistent (paired Zip.compression (alignment popular line))) hr

end E970
