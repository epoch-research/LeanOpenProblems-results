import Submission.RankQuartic.Nonsquare

/-!
# A positive quartic obstruction for Erdős 672

`RankQuartic.positive_quartic_ne_square` proves, for positive natural `n,d`,

`(n+d) * (n+2*d) * (n+5*d) * (n+10*d) ≠ q^2`.

There is no coprimality hypothesis and no positivity hypothesis on `q`.
This is only the stated quartic component, not the full Erdős 672 target.

The proof uses explicit arithmetic descent on `y² = x(x+5)(x+32)`,
proved height descent, and Nagell–Lutz integrality. The required TauCeti
sources are included under `Submission.RankQuartic.Library`, with local
imports and the previously audited Lean 4.33.1 compatibility repairs.
No external TauCeti object files or computed rank certificates are used.
-/
