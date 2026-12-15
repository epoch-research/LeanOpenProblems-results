# Marked factorial dynamics: an unconditional block-regeneration obstruction

## Status

The all-prime limit in Erdős 478 is **not proved or disproved** here. I found no unconditional estimate that forces the required microscopic self-averaging, and no infinite prime family with a fixed positive discrepancy in the actual factorial support. The statements below isolate three rigorous obstacles while retaining the actual factorial word and its distinguished initial phase. None of the obstruction statements contradicts the requested scalar limit.

Write `p` for an odd prime, `q=p-1`, `G=F_p^*`, `f_n=n! (mod p)`, and `A={f_1,...,f_q}`. Let `U` be uniform on `G` and fixed for the entire trajectory. Then

\[
 \Pr(U\notin A)=1-|A|/q.                                      \tag{1}
\]

Thus (1) is the relevant fixed-phase, random-target void probability. The stronger statement that the complete hit process is close to an independent one is false, as shown below. No novelty over all literature is claimed. `Submission/Spec.lean` was not changed.

## 1. The actual map and its marked open operator

The literal polynomial map `(t,y) -> (t+1,t*y)` on `F_p x F_p` reaches ordinate `0` after `p` steps, from every starting state: the product of the `p` multipliers is zero. It is not a nonzero periodic system.

To retain the factorial segment and continue without zero, index phases by `t in Z/qZ`, use the least representative `t=0,...,q-1`, and put

\[
 T(t,y)=(t+1,(t+1)y) \quad\text{on } (\mathbb Z/q\mathbb Z)\times G.
\]

Starting at `(0,y)` the first `q` ordinates are `y f_1,...,y f_q`. Wilson gives `T^q(t,y)=(t,-y)`, hence each orbit has exactly `2q` states and there are `q/2` orbits. On each single orbit the stationary ordinate process is **not alpha-mixing**: two consecutive ordinates determine the multiplier, and therefore the phase and entire state. Both the past and a separated future generate the complete finite-state sigma algebra; a half-orbit event has measure `1/2`, so the alpha-mixing coefficient is exactly `1/4` at every separation. The full-state stationary process has the same obstruction. This does not exclude a special, target-specific finite-time hitting estimate.

There is a useful exact marked spectral formulation. On the basis vectors of `ell^2((Z/qZ) x G)`, define

\[
 K|z\rangle=\begin{cases}|Tz\rangle,&\text{if the ordinate of }Tz\ne1,\\
                         0,&\text{otherwise.}\end{cases}
\]

Let `Pi_0` project onto phase zero. Since `K^q Pi_0` is a partial permutation,

\[
 \boxed{\operatorname{rank}(K^q\Pi_0)
 =\operatorname{tr}((K^q\Pi_0)^*(K^q\Pi_0))=q-|A|.}       \tag{2}
\]

Indeed, the surviving vectors have `y f_n != 1` for every `1<=n<=q`, which is equivalent to `y^(-1) notin A`. Every nonzero singular value in (2) is 1; for `p>=5` at least one survives because `f_1=f_(q-1)=1`, so the operator norm is 1. A small operator norm or ordinary spectral-gap argument therefore cannot prove (1). The needed quantity is the **normalized marked phase-projected rank**, not an unmarked eigenvalue.

More generally, the spectrum of the full unmarked Koopman operator is universal: every `2q`-th root of unity occurs with multiplicity `q/2`. Any two nonzero multiplier words with the same total product are conjugate by a phase-dependent ordinate rescaling, but the conjugacy sends the horizontal hole `y=1` to a phase-dependent graph. Thus the conjugacy does not preserve (2). On each orbit that hits the hole, the killed operator is nilpotent and its Jordan chain lengths are the successive target-return gaps; on an orbit never hitting the hole it remains a cycle. Its spectral radius is consequently either 0 or 1, and its finite-time phase-projected survival need not be controlled by that radius.

An ordinary all-times singleton Poisson process assertion is actually false. Starting at phase 0 with uniform `y`, or from the full stationary measure, let `W_L` be the number of visits to ordinate 1 in `L` steps. Then `W_(4q)=2 W_(2q)` exactly, while `E W_(4q)=4`. Therefore

\[
 d_{TV}(\mathcal L(W_{4q}),\operatorname{Poisson}(4))
 \ge (1-e^{-8})/2.
\]

This only rules out the all-times process assertion, not Poisson-like void behavior at the single time `q`.

## 2. An all-prime obstruction to independent block regeneration

Partition the actual factorial indices `1,...,q` into consecutive, nonempty blocks `I_j` of lengths `ell_j<=H`, and set

\[
 B_j=\{f_n:n\in I_j\},\quad b_j=|B_j|,\quad
 \mu_j=b_j/q,\quad V_j=\mathbf1_{U\in B_j}.
\]

The vector `V=(V_j)` is the true fixed-phase block-hit vector, with one common target `U`. Let `Q` be the product law of independent Bernoulli variables with success probabilities `mu_j`. Equivalently, independently multiply each `B_j` by a new uniform element of `G` and test one fixed target. This is an auxiliary random model, not the factorial sequence.

For the true word, the total number of duplicated occurrences within the blocks satisfies

\[
 \Delta:=\sum_j(\ell_j-b_j)\le \sum_{d=1}^{H-1}d=H(H-1)/2.  \tag{3}
\]

For each gap `d`, the equality `f_i=f_(i+d)` implies
`prod_(r=1)^d(i+r)-1=0`, a nonzero polynomial of degree `d`. Within-block repeated occurrences are bounded by within-block collision pairs, and every such pair has gap less than `H`. Thus (3) holds for every prime and every such block partition.

**Theorem 1 (observable block total variation).** If `H=o(sqrt(q))`, then, uniformly in the block partition,

\[
 \boxed{\liminf_{p\to\infty}d_{TV}(\mathcal L(V),Q)
 \ge 1-2/e=0.264241\ldots.}                                 \tag{4}
\]

A finite bound, with `mu_j<1`, is

\[
 d_{TV}(\mathcal L(V),Q)\ge
 1-\prod_j(1-\mu_j)\left(1+\sum_j\frac{\mu_j}{1-\mu_j}\right)
 -\frac{H^2}{q}.                                             \tag{5}
\]

*Proof.* The true vector has at most `q` possible patterns because it is a deterministic function of the single `q`-valued target `U`. Under `Q`, any specified pattern with at least two hits has probability at most `(H/q)^2`. Hence the `Q`-probability of all true-realizable patterns with at least two hits is at most `H^2/q`. Testing the event consisting of **unrealizable** patterns with at least two hits gives (5). Its product term is exactly `Q(sum V_j <=1)`.

By (3), `sum mu_j=1-Delta/q -> 1`; also `sum mu_j^2 <= H/q -> 0`. Consequently the sum of the independent Bernoulli variables has the `Poisson(1)` limit, so the product term in (5) tends to `2/e` and `H^2/q -> 0`. This proves (4). □

The obstruction is also present **after a first hit**, rather than only for the whole vector. Let

\[
 C_j=B_j\setminus\bigcup_{i<j}B_i,
 \qquad \lambda_j=\sum_{k>j}b_k/q.
\]

If `C_j` is nonempty, condition the true process on its first block hit occurring in block `j`, and call the conditional law of its future hit vector `P_j`. Call the corresponding conditional future law in the independent-block model `Q_j`; it is still the product of `Bernoulli(mu_k)`, `k>j`. Then the finite inequality

\[
 \boxed{d_{TV}(P_j,Q_j)\ge 1-e^{-\lambda_j}-H^2/q}            \tag{6}
\]

holds. Given the true first hit, `U` is uniform on `C_j`, so there are at most `|C_j|<=H` possible future binary patterns. Each specified nonzero future pattern has `Q_j`-probability at most `H/q`. As in the first proof, use the nonzero future patterns outside this support, and `prod_(k>j)(1-mu_k)<=exp(-lambda_j)`.

If block `j` ends by time `alpha q`, for any fixed `0<=alpha<1`, (3) gives `lambda_j >= 1-alpha-o(1)` uniformly. Thus for all such blocks with `C_j!=empty`, (6) has asymptotic lower bound `1-exp(-(1-alpha))`. In particular, for the first block this bound tends to `1-1/e`, and for a block ending around `q/2` it tends to `1-exp(-1/2)`. Even the hidden conditional ordinate stays nonuniform: `f_n/U` is uniform on the `|C_j|`-set `f_n C_j^(-1)` at **every** later time, so its distance to uniform on `G` is exactly `1-|C_j|/q`.

These results exclude a common attempted regeneration comparison in total variation, even at the observable block level, on the actual distinguished factorial word. They do **not** show that the scalar no-hit probability differs from `e^(-1)`, and do not disprove a weaker adaptive signed-discrepancy route. Indeed, take an iid uniform `q`-letter word and any `H -> infinity` with `H=o(sqrt(q))`. With high probability its support density is `1-1/e+o(1)` and its within-block duplicate deficit is `o(q)`, while the very same support-counting argument still gives (4). Moreover, if `D_j` is the block count of entries in the preceding support minus `ell_j` times its density, then conditionally on the preceding support `E D_j^2<=ell_j/4`; hence `sum D_j^2/(qH) -> 0` in probability. Thus the known sufficient block discrepancy criterion is compatible with the total-variation obstruction.

## 3. A real distinguished-phase exception despite quotient mixing

The following is an unconditional *phase-transfer counterexample* using the actual factorial recurrence, not a synthetic multiplier word. It is only at a sublinear quotient scale.

For each integer `m>=2`, let `K_m` be the splitting field over `Q` of the polynomials `X^m-j`, `1<=j<=m`. Chebotarev supplies arbitrarily large rational primes splitting completely in this fixed finite Galois extension. Choose a strictly increasing prime `p=p_m`, larger than `m^(4m+10)` and `m!`, splitting completely. Then `m | p-1` and every `1,...,m` is an `m`th power in `F_p^*`. Set `H_m=(F_p^*)^m` and choose a character `chi` of order `m` with kernel `H_m`. In the distinguished phase,

\[
 \chi(f_1)=\cdots=\chi(f_m)=1.                                \tag{7}
\]

Let `C` be an independent uniform quotient target in `mu_m` and count hits in the next `m` ordinates. For phase `0`, the count is exactly `m` with probability `1/m` and `0` otherwise. In particular its hit probability is `1/m -> 0`; for the fixed quotient target `1`, the count is always `m`.

By contrast, choose the starting phase `I` uniformly from `0,...,q-m`, and follow the **same actual factorial orbit**. With `P_d(t)=prod_(r=1)^d(t+r)`, character orthogonality and the multiplicative Weil bound show that for each quotient pattern `(z_1,...,z_m)`,

\[
 \left|\Pr\bigl((\chi(P_1(I)),...,\chi(P_m(I)))=(z_1,...,z_m)\bigr)-m^{-m}\right|
 \ll \frac{m\sqrt p+m}{p-m}.                                  \tag{8}
\]

To see the non-power condition in the Weil bound, in an exponent expansion the exponent of `t+r` is the tail sum of the original exponents. The triangular map from original exponents to tail sums is invertible modulo `m`, so any nonzero character vector leaves a factor with exponent not divisible by `m`. The `m` linear factors have distinct roots. Removing the `m` field points outside the sampled phase interval costs at most `m`.

Summing (8) over the `m^m` patterns and using the chosen large `p` shows that the full relative quotient vector has total variation `o(1)` from `m` independent uniform quotient labels. Because `C/chi(f_I)` is uniform independent of `I`, the **absolute** actual-orbit hit count with independent target `C` is `o(1)` in total variation from `Binomial(m,1/m)`, hence converges to `Poisson(1)`. Its hit probability tends to `1-1/e`, in sharp contrast to the actual phase-0 value `1/m` in (7).

The limiting sequence obeys `m=p^{o(1)}` and the quotient cosets have `q/m -> infinity` elements. The guaranteed phase-0 burst has length only `m=o(p)`, and `p>m!` even makes these first factorial residues all distinct as singleton residues. Thus this genuine exception does not give an infinite fixed-epsilon deviation of `|A|/p`.

An even simpler singleton-scale warning is the exact gap-two count, for all primes `p>5`:

\[
 \#\{1\le n\le q-2:f_n=f_{n+2}\}=1+\left(\frac5p\right).
\]

The equation is `(n+1)(n+2)=1`, of discriminant 5. On infinitely many primes its count is 0, and on infinitely many it is 2. Therefore a relative `1/q` collision probability cannot hold at each individual fixed gap, even though a global Poisson occupancy law is not ruled out.

## 4. Verification and remaining gap

`python3 Submission/check_independent_skew_regeneration_478.py` checks the partial-permutation rank/monodromy at 24 primes, a separate multiplier-permutation example with two linearly different phase-window supports, and both (5) and (6) numerically for primes from 101 through 1,000,003. At `p=1000003`, `H=100`, the computed factorial block-vector total variation is `0.282857` and the directly exhibited inaccessible-pattern mass is `0.263554`; the first-block conditional values are `0.630727` and `0.630727`, respectively. These calculations are sanity checks, not asymptotic proofs. The script also checks several concrete quotient-burst primes; for example `p=71761,m=8` has phase-0 random-coset hit probability `1/8`, while the random-phase value is about `0.655831`.

The local corpus source of Grebennikov--Sagdeev--Semchankau--Vasilevskii, `/corpus/src/2204.01153/2204.01153.tex`, explicitly states the support asymptotic as a conjecture, and Cobeli--Zaharescu, `/corpus/src/2011.07582/OnFactorialsModp.tex`, distinguish the factorial conjecture from their averaged random-mapping result. These are not an exhaustive current literature search.

The remaining gap is a new estimate for the **marked fixed-phase singleton void statistic**, or an actual infinite prime family on which it differs by a fixed positive amount. Neither the all-prime block total-variation obstruction, nor the phase-0 quotient bursts, nor unmarked spectra supply that estimate or such a family. The SHA-256 of the unchanged `Submission/Spec.lean` is `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
