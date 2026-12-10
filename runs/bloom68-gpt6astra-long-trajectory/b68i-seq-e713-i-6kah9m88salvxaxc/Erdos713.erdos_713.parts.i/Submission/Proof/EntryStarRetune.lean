import Mathlib
import Submission.Proof.RetuneEndpoint
import Submission.Proof.RetuneGibbs

/-! # F160: actual star-preclean Gibbs retuning with BOTH-mid coverage

Public constructed endpoints:
* `Retune713.star_retuning_both_mid_endpoint`
* `Retune713.star_retuning_from_R114`
* `Retune713.star_retuning_uniform_small_error`

These prove R134 starretune_work/proof.md §§1–7 and the actual §10 composition,
using the kernel R134 SINGLE-weak theorem with physical-edge factor bounds.
All required predecessor mathematical SOURCE is local and freshly rebuilt.

`R_m=m` precedes `u*=u_single(D,k,m,(sigma0/8)/m)`;
`u_m=min(1/m,u*)` precedes `K_m=floor(8*116^2*D^2/u_m^2)` and all cutoffs.
The same incoming frozen B survives the one physical own-star cut, actual
Gibbs minimization, and closed pruning. All original vertices and isolates,
one original activity and the SAME original M are retained.

High/weak markers do not change the original product or add pairs to B.
`Normalization.bothBadMass` counts AT LEAST ONE diagonal outside the band,
not neither diagonal. Selected channels retain their ENTIRE old product.

No old coordinatewise fund domination or final complementarity is asserted.
No chronological C6/C8 result (§8), both-current square core, joint source
assembly, universal fixed-M entry, or original Erdős713 proof is claimed.
The whole original problem remains UNRESOLVED. No Submission import or edit.
-/
