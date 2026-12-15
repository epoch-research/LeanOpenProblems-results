# Erdős 371: partial results and precise reduction

The ordinary-density conjecture is **not proved or disproved here**. The
2018–2019 papers cited below explicitly state it as open. The corpus ends in
2022, so this does not verify its current literature status. The strongest
non-formal result below is an elementary, unconditional non-concentration
estimate; the remaining missing input is an ordinary-scale signed
correlation. `Submission/Elementary371.lean` proves the finite and
conditional reductions but not these analytic estimates.

Throughout let `P(0)=0`, `P(1)=1`, and otherwise let `P(n)` be the greatest
prime factor. In all limits `X` is a positive integer, and pairs are counted
for `1 <= n < X` unless otherwise stated.

## 1. Finite identities and the missing symmetry

For `X >= 2` put

```
A(X) = #{1 <= n < X : P(n) < P(n+1)},
B(X) = #{1 <= n < X : P(n) > P(n+1)}.
```

`P(n) != P(n+1)` for every `n >= 0`: when `n >= 1` the common value would
be a prime dividing both consecutive integers, and `n=0` is immediate.
Thus `A(X)+B(X)=X-1`.

For any binary state `b_n`,

```
sum_{0<=n<N} (1_{b_n and not b_{n+1}} - 1_{not b_n and b_{n+1}})
    = 1_{b_0} - 1_{b_N}.
```

This proves balance across each *single* threshold but not balance of all
comparisons. For example, the cyclic sequence `0,1,2,0,1,2,...` has equal
up/down crossing counts across each threshold, while its rise fraction is
`2/3`. The example can even be given any prescribed continuous strictly
increasing marginal distribution: let `u_n={n alpha}` with irrational
`0<alpha<1`, and `x_n=F^{-1}(u_n)`; then the marginal distribution is `F`,
the rise fraction is `1-alpha`, and the uniform continuity of `F` shows that
`|x_n-x_{n+1}|` is bounded away from zero. This also excludes deducing the
answer from one-variable Dickman distribution plus near-diagonal avoidance.

For `0 <= a,b <= 1`, define

```
H_X(a,b) = X^{-1} #{1 <= n < X : P(n) <= X^a, P(n+1) <= X^b}.
```

For every integer `K>=1` and `r_j=j/K`, the following precise finite bound
holds:

```
| (A(X)-B(X))/X
  - sum_{j=1}^{K-1} [H_X(r_j,r_{j+1}) - H_X(r_{j+1},r_j)] |
 <= X^{-1} #{1 <= n < X : |log P(n+1)-log P(n)| <= (log X)/K}.
```

Proof: put the normalized logarithms into ordered intervals
`[0,1/K], (1/K,2/K], ..., ((K-1)/K,1]`. For each pair in different bins,
exactly the term indexed by the larger bin contributes, with the same sign
as the comparison. All terms vanish when the pair belongs to a single bin;
the error is then at most 1 and the logarithms differ by at most
`(log X)/K`. The last term in the sum has the boundary form
`H_X(r,1)-H_X(1,r)=O(1/X)`.

Consequently, the following **unproved ordinary-scale hypothesis is
sufficient**, once the non-concentration estimate in Section 2 is used:

```
For every K>=2 and 1<=j<K,
    H_X(j/K,(j+1)/K) - H_X((j+1)/K,j/K) -> 0 as X -> infinity.
```

In fact it suffices that the *sum* of these differences tends to zero for
fixed `K`. This asks only for an antisymmetric part of the two-point smooth
correlation, not a product formula or separate limits. The stronger
Erdős–Pomerance conjecture `H_X(a,b) -> rho(1/a)rho(1/b)` would imply it.
The usual version with thresholds `n^a` instead of `X^a` implies the above:
for any fixed `eta>0`, discard `n<X^{1-eta}` and bound a change of threshold
by `X sum_{X^{a(1-eta)}<p<=X^a} 1/p`; Chebyshev's prime estimate makes the
limsup `O(log(1/(1-eta)))`, which tends to zero.

## 2. An unconditional near-diagonal estimate

There is an absolute constant `C` such that, for all sufficiently small
fixed `delta>0`,

```
limsup_{X->infinity} X^{-1}
  #{1<=n<X: |log P(n+1)-log P(n)| <= delta log X}
    <= C/log(1/delta).                                      (ND)
```

This is a paper proof, not formalized in the Lean file. It needs only
Chebyshev's bounds for prime counting, a second-moment calculation, and the
following elementary two-linear-form upper sieve.

### 2a. The two-prime sieve lemma, with proof

For every fixed `0<eta<1/2`, sufficiently large `X=X(eta)`, and coprime
positive `a,b<=X^{1/2-eta}`,

```
#{1<=n<X : a|n, b|(n+1), n/a prime, (n+1)/b prime}
    <= C eta^{-2} X / (phi(a) phi(b) (log X)^2).             (S)
```

Here `C` is absolute and `X(eta)` may depend on `eta`. If `a,b` are both
odd, the two primes have opposite parity, so at most two `n` occur, which
fits the right-hand side because `ab<=X^{1-2eta}`. Otherwise put `M=ab`,
choose the CRT residue `r` with `0<=r<M`, `r=0 mod a`, and `r=-1 mod b`,
and write

```
n = r+M t,     L1(t)=r/a+b t,     L2(t)=(r+1)/b+a t.
```

For a prime `ell`, exactly `nu(ell)` residue classes make `L1 L2=0 mod ell`,
where `nu(ell)=1` if `ell|M`, and `nu(ell)=2` otherwise. Indeed
`b*((r+1)/b)-a*(r/a)=1` prevents a common root. Since `M` is even,
`nu(ell)<ell` always.

For `z>=3` let `g(ell)=nu(ell)/ell`,
`h(ell)=nu(ell)/(ell-nu(ell))`, and extend `g,h` multiplicatively to
squarefree integers. Define `G(z)=sum_{d<=z} mu(d)^2 h(d)`. The elementary
Selberg-square argument gives, uniformly in the coefficients and in any
interval of `T` successive `t`,

```
#{t : ell does not divide L1(t)L2(t) for all primes ell<=z}
    <= T/G(z) + O(z^2 log^2(2z)).                            (2.1)
```

For completeness: take squarefree weights

```
lambda_d = [mu(d)/G(z)] prod_{ell|d}(1-g(ell))^{-1}
           * sum_{m<=z/d, (m,d)=1} mu(m)^2 h(m),   d<=z.
```

They have `lambda_1=1` and `|lambda_d|<=1` because
`prod_{ell|d}(1-g(ell))^{-1}=sum_{v|d} h(v)` and the corresponding terms
are a sub-sum of `G(z)`. Expanding
`sum_t (sum_{d<=z, d|L1(t)L2(t)} lambda_d)^2` gives main term `T/G(z)`:
use
`g(lcm(d,e))=g(d)g(e) sum_{v|gcd(d,e)} 1/h(v)` and Möbius inversion.
The remainders are at most
`(sum_{d<=z} nu(d))^2 <= (sum_{d<=z} tau(d))^2 << z^2 log^2(2z)`.

Moreover

```
G(z) >= c (phi(M)/M) (log z)^2.                             (2.2)
```

To check (2.2), let `s=floor(sqrt z)`. Since `h(ell)>=nu(ell)/ell`,
`G` is at least

```
sum_{u,v<=s; u,v squarefree; (u,v)=1; (v,M)=1} 1/(uv).
```

For any `D`, removing multiples of a prime `p|D` decreases the squarefree
harmonic sum by at most `1/p` of its previous value, so

```
sum_{u<=s, squarefree, (u,D)=1} 1/u
    >= c (phi(D)/D) log(2s).
```

The unrestricted sum is at least `H_s/4`: the weight of nonsquarefree
integers is at most `H_s sum_p 1/p^2 <= (3/4)H_s`. Likewise, by the same
prime-removal argument for the multiplicative squarefree weight
`phi(v)/v^2`,

```
sum_{v<=s, squarefree, (v,D)=1} phi(v)/v^2
    >= c (phi(D)/D) log(2s).
```

For the unrestricted latter inequality, Cauchy–Schwarz and
`sum_{v<=s} 1/phi(v) << H_s` apply. The totient bound follows from
`n/phi(n)=sum_{d|n} mu(d)^2/phi(d)` and convergence of
`sum_d mu(d)^2/(d phi(d))`. Insert the two lower bounds, with `D=v` for the
inner sum and `D=M` for the outer one, giving (2.2).

Now take `z=X^{eta/4}`. There are at most `2z` solutions with a prime value
`<=z`. Otherwise (2.1) and (2.2) give the main term in (S); the error
`z^2 log^2(2z)+2z` is absorbed since `X/(ab)>=X^{2eta}`. Finally,
`phi(ab)=phi(a)phi(b)` because `(a,b)=1`.

We also use the elementary interval estimate

```
sum_{L<=m<=U} 1/phi(m) << 1+log(U/L)       (1<=L<=U).      (2.3)
```

It follows from the same totient identity, after writing `m=d k`, bounding
the inner harmonic interval by `1+log(U/L)`, and summing the convergent
`sum_d mu(d)^2/(d phi(d))`.

### 2b. Proof of (ND)

Chebyshev and partial summation imply, for fixed `0<u<v<=1`,

```
c log(v/u) + o(1) <= sum_{X^u<p<=X^v} 1/p
                    <= C log(v/u) + o(1).                   (2.4)
```

For fixed `0<epsilon<1/6` put
`W(n)=sum_{X^epsilon<p<=X^{1/3}} 1_{p|n}` and
`M_X=sum_{X^epsilon<p<=X^{1/3}} 1/p`. By (2.4),
`M_X >= c log(1/(3 epsilon))+o(1)`. Expanding the second moment, using CRT
for distinct primes, gives

```
X^{-1} sum_{n<=X} (W(n)-M_X)^2 <= M_X+o(1),
```

because there are at most `X^{2/3}` pairs of primes. Thus

```
limsup_X X^{-1} #{n<=X:P(n)<=X^epsilon}
   << 1/log(1/epsilon).                                     (2.5)
```

Fix small `epsilon,eta`, then let `delta<min(epsilon,eta)/10`. Discard the
bad factors in (2.5), and also `n<=X^{1-delta}`, an `o(X)` set for fixed
delta. If the two remaining normalized logarithms differ by at most
delta, both primes fall in a window `[X^c,X^{c+2delta}]` from a family of
`O(1/delta)` windows with `c>=epsilon/2`.

* If `c+2delta<=1/2-eta`, CRT gives at most
  `X (sum_window 1/p)^2+pi(X^{c+2delta})^2` pairs for that window. Using
  (2.4), their total proportion over all windows is `O(delta/epsilon^2)`.
* If `c>=1/2+eta`, write `n=ap`, `n+1=bq`. Both `a,b` belong to the
  interval `[max(1,X^{1-delta-c-2delta}), X^{1-c}]` and are at most
  `X^{1/2-eta}`. By (S) and (2.3), one window contributes at most
  `C eta^{-2} X (delta+1/log X)^2`; all high windows contribute
  `O(eta^{-2} delta X)+o(X)`.
* All other windows force `P(n)` to have a prime factor in the band with
  exponents `[1/2-eta-2delta, 1/2+eta+2delta]`. By (2.4), their proportion
  is `O(eta+delta)`.

It follows that

```
limsup_X |E_X(delta)|/X
  << 1/log(1/epsilon) + eta + delta/epsilon^2 + delta/eta^2.
```

Taking `epsilon=delta^{1/4}` and `eta=delta^{1/3}` proves (ND). In
particular the same-bin hypothesis `hties` of
`Erdos371Aux.hasDensity_of_smoothRank_limits` follows mathematically;
the sieve proof and this implication are not checked by Lean.

### 2c. An elementary positive lower bound in both directions

The same sieve gives the classical qualitative result that both comparisons
have positive lower density. Fix `alpha` with `3/4<=alpha<1` close enough to
1. A number `<=X` has at most one prime factor `>X^alpha`, hence Chebyshev
and (2.4) give

```
D_X = #{m<=X:P(m)>X^alpha} >= (c log(1/alpha)+o(1)) X.
```

The number `B_X` of adjacent pairs with both largest factors `>X^alpha` is,
by (S) with `eta=1/4` and (2.3), at most

```
C X (1-alpha+1/log X)^2.
```

Both threshold-crossing directions have at least `D_X-B_X-O(1)` pairs, and
each is contained in the corresponding strict comparison. For `alpha`
sufficiently close to 1 this is a positive constant times `X` in both
directions. This is a qualitative bound, not an improvement over the
published numerical lower bounds.

## 3. Reflection trick and its limitation

For `y>=2`, define `P_y(n)` to be the largest prime `<=y` dividing `n`, or
1 if none, and let `Q_y=prod_{p<=y}p`. On `n mod Q_y`, the involution
`n -> -n-1` swaps `(P_y(n),P_y(n+1))`. Hence over a complete period, rises
and falls have equal counts; over `N` integers the discrepancy is at most
`Q_y`. But if `Q_y=o(N)`, Chebyshev's bound on
`log Q_y=sum_{p<=y}log p` forces `y=O(log N)`, and (2.5) implies that
`P_y(n)=P(n)` for only `o(N)` values. Thus this clean reflection is not by
itself a proof for the actual largest prime factor.

## 4. Literature, almost-all scales and the exact obstruction

Teräväinen, *On binary correlations of multiplicative functions*, Forum of
Mathematics, Sigma 6 (2018), e10, DOI 10.1017/fms.2018.10,
arXiv:1710.01195, proves logarithmic density `1/2` (indeed, logarithmic
independence of the normalized largest prime factors). By partial
summation, if the ordinary density exists at all then it must be `1/2`:
`A(X)=dX+o(X)` implies `sum_{n<=X,n in A}1/n=d log X+o(log X)`.

Tao–Teräväinen, *The structure of correlations of multiplicative functions
at almost all scales*, Algebra & Number Theory 13 (2019), 2103–2150,
DOI 10.2140/ant.2019.13.2103, arXiv:1809.02518, prove the ordinary
proportion tends to `1/2` outside a set of scales of logarithmic density
zero. This is not the all-scales limit: start with the even integers and add
all integers in `[N_k,2N_k)`, where `N_k=2^(2^k)`. The logarithmic density
is still `1/2`, and the ordinary proportion tends to `1/2` outside a
logarithmic-density-zero set of scales, but at `2N_k` the proportion tends
to `3/4`. The exceptional set of scales can be taken as
`union_k [N_k,k N_k]`.

For the general partial proportions `A(N)/N`, a much stronger estimate would
suffice: if, for each `epsilon>0`, the bad scales
`{|A(N)/N-1/2|>=epsilon}` have ordinary density zero, then the full limit
follows, because a deviation `epsilon` at one `N` persists (at half size)
for a fixed multiplicative interval of subsequent scales. The proved
logarithmic-density-zero exceptional set does not supply that property.

The elementary CRT/sieve analysis reveals the concrete obstacle. Even when
both factors exceed `sqrt X`, writing `n=ap`, `n+1=bq` leads to primes in
two linear forms with determinant one. Swapping the pair changes the sign
of the corresponding determinant, and CRT gives a main-term symmetry only
when the product of the relevant moduli is substantially below `X`. The
upper sieve bounds both orientations but does not show their difference is
`o(X)`. This is the missing ordinary-scale cancellation in Section 1.

## 5. Lean artifact

`Submission/Elementary371.lean` compiles without `sorry` and does not import
`Spec.lean`. It contains kernel-checked no-tie, threshold-crossing, grid,
ranked-bias, and conditional density lemmas. In particular,
`Erdos371Aux.hasDensity_of_smoothRank_limits` uses explicit bins obtained by
counting `X^{j/K}<P(n)` and assumes precisely `hflux` (ordinary cancellation
of the aggregate signed cut flux) and `hties` (arbitrarily small same-bin
proportion). The two assumptions are not proved in Lean; the above gives a
paper proof of `hties`, not of `hflux`. The file `Submission/Spec.lean` was
not modified.
