import Submission.Iteration
import Submission.Moduli
import Submission.Block
import Submission.Combine

/-!
# The contraction for signed sum-distinct rows

A collision of subset sums is the same thing as a nonzero relation with
coefficients in `{-1,0,1}`. We replace each weight of a relation-free row
by a block, arranging that a relation on the new row would decode to a
nontrivial relation on the old one.

For a weight of absolute value `d`, let `q = 2^t+1`, `k = d*q`, and
`r = ⌊2*k/3⌋+1`. The low weights of its block are `v[0] = r` and
`v[j+1] = 2*v[j] - 2*k*(-1)^j`, and the top weight is `k-r`.
Modulo `q` these weights are just the successive binary place values times
the unit `r`. If the signed sum is zero modulo `q`, the binary place values
therefore sum to `0` or `±q`. In the nonzero case the changed bits are, up
to sign, the top bit and a binary increment among the low bits. If that
increment carries to position `l`, its contribution together with the top
bit is `(k-r) + v[l] - ∑(j<l) v[j] = (-1)^l*k`.

The moduli for different blocks are consecutive Fermat numbers starting
at 17. If `M` denotes their product, we multiply the weights in each block
by `M/q`. Reducing a putative relation modulo each `q` isolates that block:
its contribution is zero for the zero word, and `±M*d` otherwise.

For an old row of length `n` with absolute weights bounded by `D ≥ 12`,
the new bound is at most `M*(2*D+3)/3`. The new row has length
`n + ∑ t`, and `M ≤ (9/8)*2^(∑ t)`. Thus the bound divided by the
number of subset sums contracts by a factor of at most `27/32`.
-/

namespace DistinctSum

/-- There are integer rows with distinct subset sums whose maximum absolute
weight is arbitrarily small compared with the number of subset sums. -/
theorem arbitrarily_small_row (C : ℝ) (hC : 0 < C) :
    ∃ r : Row, (r.cap : ℝ) < C * 2 ^ Fintype.card r.ι := by
  classical
  apply small_row_of_step _ C hC
  intro r
  obtain ⟨t, ht, hc, hp⟩ := choose_moduli r.ι
  obtain ⟨b, hb, hbound⟩ := combine r.a r.free t hc (fun i ↦ mkBlock (t i) (r.a i) (ht i))
  exact pack_row r t hp b hb hbound

end DistinctSum
