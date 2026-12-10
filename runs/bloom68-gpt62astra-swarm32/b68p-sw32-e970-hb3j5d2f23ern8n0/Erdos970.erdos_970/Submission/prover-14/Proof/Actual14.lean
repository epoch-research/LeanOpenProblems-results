import Submission.Proof.W14.NearFinal
import Submission.Proof.Work16.HeightActual
import Submission.Proof.W19.Hole
import Submission.Proof.Work28.ProbeLaw

/-!
# An uncovered point for a family of at most `√X` primes

Suppose that the multiples of primes in `P` cover the whole interval `(A,A+X]`.
In coordinates relative to `A`, each prime `p` covers the class `-A` modulo `p`.
Call it aligned with a rational number `u/v` if `p` divides `v*(-A)-u`.

* `NearFinal14.nearLaw` extracts a reduced `u/v` from the cofactor counts of this
  cover. The sum of the reciprocals of the unaligned primes in `[X^a,√X)` is
  smaller than any prescribed positive tolerance (eventually in `X`), and the
  aligned primes have positive reciprocal mass in each of two fixed subbands.
* `HeightActual16.heightLaw` uses these two masses to bound the denominator `v`
  and the scaled numerator `|u|/X` by fixed powers of `log X`.
* `Probe19.eventually_hole` shows that, for a fraction with those bounds, a
  sufficiently small unaligned mass among the primes of `P` leaves some integer
  in `(0,X]` outside all the covered classes.

The height exponent does not depend on the tolerance in the near-center law.
Thus one can choose that exponent first, then the tolerance required by the
probe, then the center. Translating the uncovered integer back by `A`
contradicts the assumed cover.
-/

namespace JacobFinal14

/-- A cover by at most `√X` prime rows cannot fill a sufficiently large interval. -/
theorem noncover : CenterJoin28.SignedNoncover := by
  let a : ℝ := 1 / 10000000
  have ha : 0 < a := by norm_num [a]
  have hcut : a ≤ 1 / 10000000 := le_rfl
  exact CenterJoin28.noncovers_of_center
    (NearFinal14.nearLaw a ha (by norm_num [a])) HeightActual16.heightLaw
    (CenterJoin28.probeLaw_of_holes (fun K => Probe19.eventually_hole K ha hcut))

end JacobFinal14
