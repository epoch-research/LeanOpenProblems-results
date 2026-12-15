# Midpoint lifting: status and an all-length extension

The unrestricted Erdős 672 statement remains unresolved. `Spec.lean` is unchanged.

## Lean checked

In `Erdos672MidpointRoot.lean`, two existing cast elaboration errors were repaired. The whole file now builds, and `#print axioms` reports only `propext`, `Classical.choice`, and `Quot.sound` for its exported theorems. In particular, for `k=2m+1`, `l>0`, `d>0`, coprime `n,d`, and `∏(n+id)=q^l`, the new `midpoint_gcd_power_mod_step_square` proves

    ∃r, r^l ≡ (n+m*d)^(gcd(k,l)) (mod d²).

This generalizes the existing coprime-`k,l` midpoint result. The theorem `no_multiple_three_step_three_length_five_mod_six` proves the actual progression `1,4,...,1+(k-1)3` has no `l`th-power product when `k=2m+1`, `m≡2 (mod 3)`, and `3|l`.

## Paper observation, not formalized in Lean

For every `k>=1`, all integers `n,d`, and `P=∏_{i=0}^{k-1}(n+id)`, the exact congruence

    2^k P ≡ (2n+(k-1)d)^k (mod d²)                         (1)

holds. Indeed, expanding modulo `d²`, the left side is `(2n)^k + (2n)^(k-1) 2d ∑i`, whereas the right is `(2n)^k + k(2n)^(k-1)(k-1)d`; these agree because `2∑i=k(k-1)`. No division by 2 is used in (1).

Consequently, if `d` is odd, `gcd(n,d)=1`, `gcd(k,l)=1`, `l>0`, and `P=q^l`, then (1), working in the unit group modulo `d²`, implies

    ∃r, 2r^l ≡ 2n+(k-1)d (mod d²).                           (2)

For the derivation, 2 and the numerator on the right are units. Divide (1) by `2^k`, obtaining `x^k=q^l` for `x=(2n+(k-1)d)/2`. Since `gcd(k,l)=1`, Bézout in the unit group makes `x` an `l`th power. This covers *even* lengths too. For example `(k,l,n,d)=(4,3,2,3)` satisfies the earlier start-mod-step test (`2` is a cube mod 3) but fails (2): `2n+3d=13≡4 (mod 9)` and twice the cubic residues modulo 9 are `{0,2,7}`.

A direct all-length instance is also elementary: if `k≡2 (mod 3)`, the product for `n=1,d=3` is `4 (mod 9)` because each successive block of three factors has residues `1,4,7` and product `1 (mod 9)`, while the remaining two factors multiply to `4`. Cubes are `0,1,8 (mod 9)`. Thus all such lengths, including even lengths, and all exponents divisible by 3 are excluded. This all-length instance and (1)-(2) are paper proofs only; no Lean theorem for them is claimed.

These are local necessary conditions, not a general solution: steps need not be odd or divisible by the exponent, and an arbitrary midpoint can be a suitable residue. No mixed-center or global-height mechanism is supplied.

Verification: `lake build Submission.Erdos672MidpointRoot` succeeded; printed axioms are standard. The doubled-midpoint identity was also independently checked for 11,020 small triples, a regression test only.
