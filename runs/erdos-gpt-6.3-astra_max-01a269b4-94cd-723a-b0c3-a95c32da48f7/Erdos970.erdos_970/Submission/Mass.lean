import Submission.SelDef
import Submission.MassInterval
import Submission.MassDivs
import Submission.MassFactors

/-!
# Elementary estimates for the sieve levels

* `E970.mass_interval`: harmonic main term with bounded error for the
  squarefree reciprocal-totient mass, by finite Euler-factor corrections.
* `E970.log_divs`: uniform subpower growth of the divisor count.
* `E970.prFreeBad` and `E970.many_factors`: concentration of the number of
  distinct prime divisors above a cutoff, by Abel summation and two moments.
-/

set_option autoImplicit false
