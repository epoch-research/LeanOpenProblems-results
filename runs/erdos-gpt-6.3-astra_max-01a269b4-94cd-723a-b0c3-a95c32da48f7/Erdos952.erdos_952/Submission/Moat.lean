import Submission.Launch
import Submission.Reduction

/-!
# Bounded-step walks meet a small Gaussian divisor

We prove a finite assertion. For fixed step bound `K` there are `M` and `N` such
that an injective walk with `N` sites cannot avoid zero in all the split prime
coordinates up to `M`. The step bound is on each of the two integer coordinates.
The sites may be arbitrarily far from the origin.

## Guide to the argument

* `Base`, `Projection`: choose one homomorphism to the field of order `p` for
  each prime `p = 1 mod 4`. Equality in several coordinates imposes a spacing
  constraint, since the product of these primes divides the difference norm.
* `Experiment`, `Transport`, `Compare`: in each coordinate, predict the residue
  of a random site conditional on a prefix of other coordinates. Center at the
  actual residue. The total squared Hellinger cost of changing site inside a
  window is bounded using the entropy of the displacement. This controls the
  change of a test average, at a price depending on the largest average of
  any translate of the test on a smaller window.
* `High`: an extremal argument bounds simultaneous large test averages. An
  excessive tail of local peaks would improve the extremum by restricting
  coordinates; otherwise transport and truncation improve it by reducing
  test height. `Exceptional` uses the resulting bound to mask high peaks.
* `Inverse`: a test which retains too much mass at high density after averaging
  with a prediction produces a list of small doubling. Such lists are excluded
  using the transition between two adjacent integer slopes, projection spacing,
  and the larger sieve. This gives a height reduction with small loss of mass.
* `Descent`: iterate the height reduction, preserving the gap between ambient
  and observed test averages. The masks are included in the observations in
  the next round. Their cost is small because they change on few coordinates
  at every scale.
* `Endpoint`: at low height compare on windows of length comparable to `p`.
  `LargeSieve` reduces the variance estimate to additive energy. High energy
  would give a small-doubling subset and hence a dense translate of a long
  arithmetic progression (`Progression`). But many visits to that progression
  would repeat a short walk shape many times; sieving the translation parameter
  rules this out (`Obstruction`). Here avoidance of the small primes is used.
* `ChooseBand`, `Launch`: on a single chain across many bands, prefix spacing
  supplies enough entropy for the predictions to have mass on light atoms.
  The sum of the transport budgets is bounded, whereas the sum of reciprocal
  prime weights can be arbitrarily large. Choose a band with both light mass
  and low cost. The test concentrated at zero has observed score zero. After
  transport and capping, this gives the gap contradicted by `Descent`.

All samples are finite. `E x` denotes `2^x`; `j` indexes a dyadic band of
prime norms, `h` absorbs logarithmic losses, and a block of level `u` has
`2^u` sites. Several sequences of levels grow dyadically themselves.
-/
namespace Moat
open Finset Start
open scoped BigOperators

theorem finite_moat (K : ℕ) (hK : 1 ≤ K) :
    ∃ M N : ℕ, ∀ z : Path, Walk K N z → ¬ Avoid M N z := by
  obtain ⟨D,hD⟩ := exists_nat_gt (4000 * (E 60 * (100000*((K:ℝ)+1))))
  obtain ⟨h,S,F,hh,hk,hf,hm⟩ := family K D hK
  let P := S.biUnion F
  let M := ∑ j ∈ S, (2:ℕ)^(j+1)
  let l := (∑ i ∈ P, slot i) + M
  refine ⟨M,2^l,?_⟩
  intro z w av
  have hl : ∑ i ∈ P, slot i ≤ l := Nat.le_add_right ..
  obtain ⟨j,hj,hlit,hb⟩ := choose_band hK hh hk hf (hD.trans_le hm) w hl
  obtain ⟨sc,hI,hn⟩ := hf j hj
  have hjm : 2^(j+1) ≤ M := single_le_sum (f:=fun k ↦ (2:ℕ)^(k+1)) (fun _ _ ↦ Nat.zero_le _) hj
  have hlj : 2^j ≤ l := ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (Nat.le_succ j)).trans hjm).trans (Nat.le_add_left ..)
  have av' : Avoid (2^(j+1)) (2^l) z := fun i hi ↦ av i (hi.trans hjm)
  exact no_band sc hI hn w av' (ordered P) (subset_biUnion_of_mem F hj) hlj hlit hb

end Moat
