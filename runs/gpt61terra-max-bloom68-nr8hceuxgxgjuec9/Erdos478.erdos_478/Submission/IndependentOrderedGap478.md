# Ordered factorial gaps and duplication: independent check for Erdős 478

## Status

The problem is **not solved** here: no limit for `|A_p|/p`, nor any fixed-positive-epsilon deviation along infinitely many primes, is proved. The all-prime assertion and the support-level disproof are both open in this investigation. The exact consequences below use the actual numeric order of multipliers, but do not bound the support at linear scale. No literature-wide novelty claim is made. `Submission/Spec.lean` was not changed.

Let `p` be an odd prime, `q=p-1`, `m=q/2`, `f_n=n! mod p` for `0<=n<=q`, `A_p={f_n:1<=n<=q}`, and `r(a)=#{1<=n<=q:f_n=a}`. Define `P_h(X)=prod_(j=1)^h(X+j)`.

## 1. Costas, Wilson, and full-field duplication

For a primitive root `g`, put `v_i=log_g(i) in Z/qZ`. For each `h`, the values `v_(i+h)-v_i`, `1<=i<=q-h`, are distinct: equality gives `(i+h)/i=(j+h)/j`, so `h(i-j)=0 mod p`, hence `i=j`. This is a real order-dependent Costas law. Wilson yields `f_n f_(q-n)=(-1)^(n+1)` for all `0<=n<=q`.

The full-field duplication identity is

`f_n f_(m+n) = f_m 4^(-n) f_(2n)` for `0<=n<=m`.

Indeed `f_(m+n)/f_m = prod_(j=1)^n (j-1/2) = 4^(-n) f_(2n)/f_n` in `F_p`.

Let `R_n = f_n f_(m+n)/(f_m f_(2n))`, `1<=n<=m`, and let `omega=ord_p(4)`. Since `4^m=1`, `omega|m`; duplication shows `R_n=4^(-n)`. Consequently, **exactly**

`#{1<=n,s<=m:R_n=R_s} = m^2/omega`.

There is an infinite prime sequence with this count divided by `p` tending to infinity. For each positive integer `d`, Chebotarev gives arbitrarily large primes splitting completely in `Q(zeta_d,2^(1/d))`. On these primes `d|q` and `2` is a `d`th power, so `omega<=q/d` and the displayed count is at least `dq/4`. Choose one increasing prime for each `d`.

This is a real and strong global deviation from a six-coordinate iid model, in which the expected number of ratio matches is `O(p)`: for `n!=s`, conditioning on the other field variables leaves the equation of degree at most 2 in the variable at index `n`, hence probability at most `2/q`, while there are `m` diagonal pairs. It is **not** a factorial-support deviation: an equality of ratios is not an equality of the individual factorials. For example, modulo 17, with `n=2,s=6`, the triples `(f_n,f_(m+n),f_(2n))` are `(2,14,7)` and `(6,8,12)`, all six entries distinct, yet both duplication ratios equal `16`. (The value `4` in the p=17 example of `PrimeFactorGlobalBarrier478.md` is a numerical typo; the substantive conclusion there is unaffected.)

## 2. What actual ordered long gaps allow

Let `chi` be any nonprincipal multiplicative character, and let `I` be an ordinary integer interval inside `[1,q-h]`. Uniformly for `K<=h<=p-K`, where `K=max(1,floor(p^(1/4)/sqrt(log(2p))))`,

`|sum_(x in I) chi(P_h(x))| << p^(7/8) (log(2p))^(1/4)`.

Here and below implied constants are absolute. To check the estimate, average shifts `0<=u<K`, losing `O(K^2)` before division by `K`. Cauchy bounds the square by `|I|` times the shifted correlation sum. For `u<v`, outside at most `K` boundary points its summand is the character of

`prod_(j=u+1)^v (X+h+j)/(X+j)`.

The `v-u` distinct zeros and `v-u` distinct poles are disjoint under `K<=h<=p-K`. The rational function is not a character-order power. Completion of an interval plus the Weil bound gives `O((v-u) sqrt(p) log(2p))`; boundary points cost `O(K)`. The diagonal terms cost at most `K|I|`. It follows that the original sum is bounded by

`O(K + p/sqrt(K) + p^(3/4)*sqrt(K log(2p)))`,

which gives the stated exponent. This argument crucially applies the character sum on the interval, rather than extending the factorial product's many common zeros to the full field without accounting for them.

For any index-`d` multiplicative subgroup `H`, orthogonality consequently gives, for each such gap,

`#{x in I:P_h(x) in H} = |I|/d + O(p^(7/8)(log(2p))^(1/4))`.

In particular this proves macroscopic coset mixing for slowly growing `d`. For singleton collision counting one must take `d=q` and `H={1}`; the expected main term per gap is order 1 while the error is much larger. Summing the estimates cannot provide the required linear global collision asymptotic.

## 3. Exact support reduction and missing scale

Set `C_j=sum_a binom(r(a),j)`; `C_1=q`. Inclusion-exclusion is exact, with even and odd truncations bounding support from below and above. In particular,

`q-C_2 <= |A_p| <= q-C_2+C_3`.

If, for every fixed `j>=2`, `C_j=q/j!+o(p)` were established, the even and odd Bonferroni bounds would imply the desired limit. This is a sufficient stronger assertion, not proved or assumed. A fixed epsilon disproof would follow, for example, from either `C_2 <= (1/e-epsilon)p` or `C_2-C_3 >= (1/e+epsilon)p` for infinitely many primes. Neither is established.

Fourier orthogonality gives the exact microscopic obstruction:

`C_2 = (1/(2q)) sum_(chi != 1) |sum_(n=1)^q chi(f_n)|^2`.

Thus even the sufficient second-moment assertion `C_2=(q-1)/2+o(p)` asks for `sum_(chi!=1)|sum_n chi(f_n)|^2=q(q-1)+o(p^2)`. Individual `o(p)` character bounds and the quotient/duplication identities do not supply this sharp average; and the second moment alone would not determine support in any case.

## 4. Verification

An independent script in `/tmp/erdos478_check.py` exhaustively checked the Wilson and duplication identities, all Costas difference rows, the exact ratio energy, and the displayed two-sided Bonferroni inequalities for all 94 odd primes below 500. It checked the example at 17 separately. These are arithmetic checks, not asymptotic evidence. The SHA-256 of `Submission/Spec.lean` is `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
