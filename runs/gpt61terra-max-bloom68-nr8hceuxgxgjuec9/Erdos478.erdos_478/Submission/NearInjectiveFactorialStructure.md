# Near-injective factorial residues: quartets, affine dispersion, and a cut criterion

## Outcome

The requested estimate `|A_p| <= (1-c)p`, with an absolute `c>0`, is **not proved here**, either for all primes or along an infinite family. In particular, the conditional cut criterion below is not known to hold. The results in Sections 1--5 are for the **actual ordered factorial sequence**, not a model. Section 6 is a separately identified synthetic obstruction: it has almost full support but does **not** have the true multiplier order, multiplier permutation, or full Costas property. No novelty claim is made for any auxiliary estimate.

Let `p` be an odd prime, `q=p-1`, `f_n=n! mod p` for `0<=n<=q`, and

\[
 A_p=\{f_n:1\le n\le q\},\quad r(a)=\#\{1\le n\le q:f_n=a\},\quad D=q-|A_p|.
\]

Thus `D` is the number of omitted nonzero residues, and

\[
 \sum_a(r(a)-1)_+=D,\quad
 \sum_a|r(a)-1|=2D,\quad
 B:=\{a:r(a)\ne1\},\quad |B|\le2D.                         \tag{1}
\]

`Submission/Spec.lean` was not edited.

## 1. Actual order, full Costas, and stable socialist quartets

Wilson's theorem gives

\[
 f_n f_{q-n}=(-1)^{n+1}\qquad(0\le n\le q).                  \tag{2}
\]

Choose a primitive root `g` and write `v_i=log_g(i) in Z/qZ` for `1<=i<=q`. The numerical order of the multipliers gives, for **every** lag `1<=h<q`,

\[
 v_{i+h}-v_i=\log_g\left({i+h\over i}\right)
 \quad(1\le i\le q-h),
\]

and these differences are all distinct. Indeed `1+h/i` determines `i`. In addition, for all valid `i,j,h`,

\[
 v_i+v_{i+h}=v_j+v_{j+h}
 \quad\Longleftrightarrow\quad i=j\ \text{or}\ i+j+h=p.     \tag{3}
\]

For (3), exponentiate and factor `i(i+h)-j(j+h)=(i-j)(i+j+h)`. This is the full family of modular Costas constraints, not only a fixed-gap bound.

For `a in F_p^*` put

\[
 \mathcal O(a)=\{a,-a,a^{-1},-a^{-1}\}.
\]

Call an orbit **good** if it has four elements and every element has factorial multiplicity one. There are at most two exceptional orbits of size less than four, namely those contained in the roots of `a^2=1` or `a^2=-1`.

**Quartet theorem.** All but at most `4D+4` indices `1<=n<=q` lie in good orbits. On those indices there is a uniquely determined fixed-point-free involution `sigma`, defined by

\[
 f_{\sigma(n)}=-f_n,
\]

and the four distinct indices

\[
 n,\quad \sigma(n),\quad q-n,\quad q-\sigma(n)                 \tag{4}
\]

have the same parity. They form a quartet on which `sigma` commutes with `n -> q-n`.

*Proof.* First, for every `a`,

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).                            \tag{5}
\]

To see this, project the factorial values to sign-pairs `{a,-a}`. Reflection (2) inverts each sign-pair. The sign-pair multisets on indices `0,...,q-1` and `1,...,q` agree, since the exchanged endpoint values are `1` and `-1`. This proves (5).

On a generic four-orbit, if it is not good, (5) makes it impossible for just one of its four multiplicities to differ from 1. Hence it contains at least two elements of `B`. There are at most `|B|/2<=D` such bad generic orbits, and at most four exceptional values. Thus at least `q-4D-4` labels are in good orbits. Each such label appears exactly once, proving the index count.

For a good index `n`, the unique occurrence of `-f_n` defines `m=sigma(n)`. Both indices are different from `q`: the value at `q` is `-1`, which is exceptional. If `n,m` had opposite parity, (2) would give `f_(q-n)=f_(q-m)` at two different indices, contradicting the singleton property. Thus `n,m` have the same parity. The four values in their orbit are distinct, so the indices in (4) are distinct; (2) also shows `sigma(q-n)=q-m`. All four indices have the same parity because `q` is even. □

This is a robust extension of the usual socialist-prime symmetry: if `D=o(p)`, almost every index belongs to a parity-homogeneous quartet. It is a necessary condition, not a contradiction.

## 2. An actual-factorial odd-cycle-transversal criterion

Form a looped multigraph `G_p` whose vertices are all orbits `O(a)`, with one edge between `O(f_n)` and `O(f_(n+1))` for each `1<=n<q`. Parallel edges and loops are retained. Let `tau(G_p)` be the minimum number of vertices whose deletion leaves a bipartite graph, and let `beta(G_p)` be the minimum number of uncut edges over all two-colorings, counting multiplicity.

**Proposition.**

\[
 \boxed{\quad D\ge \tau(G_p)-2,\qquad
 D\ge {\beta(G_p)-8\over8}.\quad}                            \tag{6}
\]

*Proof.* The proof of the quartet theorem shows that there are at most `D+2` bad or exceptional orbits. Color each good orbit by the common parity of its factorial indices. Every edge between two good vertices is cut, since its indices are consecutive. Removing all bad vertices therefore leaves a bipartite graph, proving the first inequality.

For the second, color the bad orbits arbitrarily. There are at most `4D+4` bad indices, and each index touches at most two edges of the defining path. Consequently at most `8D+8` edges are uncut. Minimize over colorings. □

A proof of `tau(G_p)>=delta p`, or of `beta(G_p)>=delta p`, for some fixed `delta>0` and infinitely many primes would give the requested positive deficit. No such expansion or odd-cycle-transversal bound is proved. The graph is constructed using the actual ordered factorials; merely observing that a random bounded-degree graph usually has such a property is not a proof about `G_p`.

## 3. Uniform affine dispersion of the negation matching

Extend `f` to `F_p` by taking least representatives in `0,...,q`. The following is uniform in both the affine map and the multiplicative target.

**Theorem.** For every `lambda in F_p^*` and every nonidentity affine map `phi(x)=a x+b`,

\[
 \#\{x\in\mathbb F_p:f(\phi(x))=\lambda f(x)\}
 \ll p^{5/6}.                                                \tag{7}
\]

If the slope is the reduction of fixed integers `u/v` with `v!=0`, the bound is `O_(u,v)(p^(2/3))`, uniformly in `b` and `lambda`. When `phi` is the identity, the number is zero for `lambda!=1`.

*Proof.* Choose integers `v>0`, `u` with `av=u (mod p)`, and set `M=v+|u|`. The pigeonhole/Dirichlet approximation argument supplies `v,|u| <= sqrt(p)+O(1)` for any nonzero `a`; for `a=0`, use `(u,v)=(0,1)`. For a fixed rational slope use its fixed numerator and denominator, excluding the finitely many primes dividing the denominator.

Parametrize `x=vt mod p`, `phi(x)=ut+b mod p`, `0<=t<p`, and partition the `t`-interval into at most `M+1` intervals on which both least representatives have the integer slopes `v,u` with no wrap. If `t,t+d` are solutions in one interval, `lambda` cancels. Writing

\[
 P_k(X)=\prod_{j=1}^k(X+j),\qquad
 Q_k(X)=\prod_{j=0}^{k-1}(X-j),
\]

the ordered factorial recurrence gives respectively

\[
 \begin{array}{ll}
 P_{vd}(vt)-P_{ud}(ut+b)=0,&u>0,\\
 P_{vd}(vt)-1=0,&u=0,\\
 P_{vd}(vt)Q_{|u|d}(ut+b)-1=0,&u<0.
 \end{array}                                                  \tag{8}
\]

These are polynomials in `t`, with the same coefficients modulo `p` in every partition interval. If `Md<p`, each is nonzero of degree at most `Md`. For `u>0` with `u!=v` the two degrees differ; if `u=v`, nonidentity forces `b!=0`, and the leading surviving coefficient is `-vd*b*v^(vd-1)`, which is nonzero. The other two cases have nonzero leading coefficients.

Take `K=floor((p/M)^(1/3))`, for large enough `p`, so `MK<p`. In each partition interval list the solutions. There are at most `M+1` first solutions; the number of consecutive solution gaps greater than `K` is at most `p/(K+1)`. For each short gap `d<=K`, (8) bounds the possible starting points by `Md`. Therefore

\[
 N\le M+1+\frac p{K+1}+M\sum_{d=1}^K d
 \ll M+M^{1/3}p^{2/3}.                                      \tag{9}
\]

The two asserted bounds follow from `M<<sqrt(p)` and fixed `M`. Small primes are absorbed into the constants. □

In particular, the quartet graph `(n,sigma(n))` has at most `O(p^(5/6))` points on any affine line, uniformly in that line; the identity line has none and a vertical line contains at most one point. There is also a concrete local consequence of the full-Costas two-sum rule (3). If `n,n+1` are good, then

\[
 \sigma(n+1)\ne\sigma(n)+1.                                  \tag{9a}
\]

Indeed the contrary would make the two single multipliers `n+1` and `sigma(n)+1` equal. Further,

\[
 \#\{n:n,n+2\text{ good},\ \sigma(n+2)=\sigma(n)+2\}
 \ll p^{2/3}.                                                \tag{9b}
\]

To see this, put `m=sigma(n)`. The negation equalities at both ends imply `f_(n+2)/f_n=f_(m+2)/f_m`. In discrete logs (3) then forces `n+m+3=p`, since `n!=m`. Thus `m=p-3-n`; (7) with slope `-1`, intercept `-3`, and `lambda=-1` has the stronger fixed-slope `O(p^(2/3))` bound. These two conditions are compatible with a random-looking involution and do not themselves prove a deficit.

If all but `E` of the quartet graph's points could be covered by `L` affine lines, then

\[
 D\ge {q-4-E-O(Lp^{5/6})\over4}.                             \tag{10}
\]

Thus a cover by `L=o(p^(1/6))` lines with `E=o(p)` would imply a positive-proportion deficit. Such a cover has **not** been established. Affine dispersion alone does not make a parity-preserving involution impossible.

## 4. A character consequence of near-injectivity

The following uniform bound uses the numerical factorial recurrence. For every nonprincipal multiplicative character `chi`, every index interval `I subset [0,q]`, and every real `theta`,

\[
 \left|\sum_{n\in I}\chi(f_n)e^{2\pi i\theta n}\right|
 \ll p^{7/8}.                                                \tag{11}
\]

*Derivation.* Let `P_j(X)=prod_(r=1)^j(X+r)` and `P_0=1`. Extend the original summand by zero outside `[0,q]`. Shifting it by `j<K` changes the interval sum by `O(j)`. Since the factorial recurrence is `f_(n+j)=f_n P_j(n)` when there is no zero factor, and `P_j(n)=0` when the shift passes `p-1`, averaging the shifts and applying Cauchy gives

\[
 K|S|\le\left(p\sum_{x\in\mathbb F_p}
 \left|\sum_{j<K}e^{2\pi i\theta j}\chi(P_j(x))\right|^2\right)^{1/2}
 +O(K^2).
\]

For `u>v`, cancellation of `P_v` except at at most `v` zeros and the Weil bound give

\[
 \sum_x\chi(P_u(x))\overline{\chi(P_v(x))}
 =\sum_x\chi\!\left(\prod_{r=v+1}^u(x+r)\right)+O(v)
 \ll (u-v)\sqrt p+v.
\]

Here the factors have distinct roots and the product is not a power of the order of `chi`, provided `K<p`. Diagonal terms contribute at most `Kp`. Hence

\[
 |S|\ll K+{p\over\sqrt K}+p^{3/4}\sqrt K,
\]

and `K=floor(p^(1/4))` gives (11). □

Color each good orbit by `(-1)^n` for its unique indices `n`, and choose either sign independently on each bad orbit. This defines `h:F_p^* -> {+1,-1}` with

\[
 h(a)=h(-a)=h(a^{-1}),\qquad
 h(f_n)=(-1)^n\ \text{except at at most }4D+4\text{ indices}.
\]

Using (1) and (11), for **every** multiplicative character, including the principal character,

\[
 \boxed{\quad
 \left|\sum_{a\ne0}h(a)\chi(a)\right|
 \ll p^{7/8}+10D+8.\quad}                                  \tag{12}
\]

For the principal character the alternating index sum is zero; for the other characters use (11) with `theta=1/2`. Replacing the `q` factorial occurrences by one copy of each field value costs at most `2D`, and the bad indices cost at most `2(4D+4)`.

Thus `D=o(p)` forces a sign- and inversion-invariant parity coloring whose multiplicative Fourier coefficients are all `o(p)`. Parseval also shows that any set of characters capturing a fixed positive fraction of its Fourier energy must have at least

\[
 \gg \left({p\over p^{7/8}+D+1}\right)^2
\]

members. In particular, if `D=O(p^(7/8))`, this is `>>p^(1/4)` characters.

A related, unconditional projection statement makes the complexity explicit. If `K<=F_p^*` has index `d` and `psi:F_p^*/K -> {+1,-1}`, then character expansion and Cauchy give

\[
 \left|\sum_{n=1}^q(-1)^n\psi(f_nK)\right|
 \ll \sqrt d\,p^{7/8}.                                      \tag{13}
\]

Indeed the `d` Fourier coefficients of `psi` have squared sum 1. Consequently the parity coloring cannot be a function of a quotient of index `d=o(p^(1/4))` on more than `q/2+o(p)` factorial indices. If `D=o(p)`, (12)--(13) also imply that the good-orbit parity coloring differs from every such quotient coloring on at least `q/2-o(p)` field values.

These necessary properties do not settle the problem. For example, independent random signs assigned to the four-element orbits produce an invariant `h` with all multiplicative Fourier coefficients `O(sqrt(p log p))` with positive probability, by Hoeffding and a union bound. Such a random coloring is **not** asserted to alternate along actual factorials. The missing information is the high-dimensional, ordered edge correlation, equivalently the unproved cut bound in (6).

## 5. An unconditional but sublinear deficit in prime density

For completeness, the following actual-factorial result from `Submission/DensityOneDeficit.md` has a short qualitative proof: for every fixed `M`, the primes with `D_p<=M` have density zero. Thus `D_p -> infinity` in prime density, but this says nothing about a fixed positive fraction of `p`.

Let `F_d(X)=prod_(j=1)^d(X+j)-1`, and write `rho_d(p)` for its number of roots modulo `p`. Each `F_d` is irreducible over `Q`. Indeed, if it factored as nonconstant monic `G,H in Z[X]`, then `G(-j)H(-j)=-1` for all `1<=j<=d`, so `G(-j)+H(-j)=0` at `d` points. But the nonzero polynomial `G+H` has degree less than `d`. Distinct degrees therefore have nonzero resultants.

Fix `H`. Outside finitely many primes, all root sets of `F_ell` for prime `ell<=H` are pairwise disjoint and have no root 0. Their other boundary representatives cannot be roots because a factor of the product is zero. Every root is therefore a valid, distinct nonfinal factorial index, and

\[
 D_p\ge\sum_{\substack{\ell\le H\\\ell\text{ prime}}}\rho_\ell(p). \tag{14a}
\]

Chebotarev and irreducibility give prime-average `E rho_ell=1`. For distinct prime degrees `ell,m`, the joint Galois action on the `ell*m` ordered pairs of roots is transitive: each orbit projects onto both transitive root sets, so its size is divisible by the coprime numbers `ell,m` and must equal `ell*m`. Burnside's lemma and Chebotarev consequently give `E(rho_ell rho_m)=1` without assuming the splitting fields independent.

Set `S_H=sum_(ell<=H) rho_ell/ell` and `mu_H=sum_(ell<=H) 1/ell`. The limiting prime mean of `S_H` is `mu_H`, and its variance is at most `mu_H`, since `rho_ell^2<=ell*rho_ell` and the cross-covariances vanish. For fixed `M<mu_H`, (14a) and Chebyshev yield

\[
 \overline{\operatorname{dens}}\{p:D_p\le M\}
 \le {\mu_H\over(\mu_H-M)^2}\longrightarrow0
 \quad(H\to\infty),
\]

using divergence of the reciprocal prime sum. The limit `H->infinity` is taken only after the prime average for each fixed `H`.

An explicit different family is `p>89`, `p=1391 (mod 6440)`, for which `|A_p|<=p-8`; its full derivation from gap polynomials of degrees 2, 3, and 4 is in `Submission/DisproofFamiliesCharacters.md`. This is again only a constant, not proportional, deficit.

## 6. Near-full synthetic quotient lifts: a distinct obstruction

This section constructs artificial values `x_n`; none is claimed to be an actual factorial sequence or to satisfy full Costas. It shows why even exact low-order character data, Wilson, and all singleton fixed-gap bounds do not by themselves give a linear deficit.

Assume `p=1 (mod 4)`, put `t=q/2`, and let `K<=F_p^*` have index `d` and order `w=q/d`. There is an absolute `C_0` such that, if `E=C_0 p^(7/8)+1` and `w>=100E`, one can choose `x_0,...,x_q in F_p^*` with

1. `x_0=x_1=1`, `x_q=-1`, `x_t=f_t`, and `x_n x_(q-n)=(-1)^(n+1)` for every `n`;
2. `x_n K=f_n K` for every `n`;
3. the two lists `x_1,...,x_t` and `x_(t+1),...,x_q` are each injective;
4. `|{x_1,...,x_q}| >= q-O(w+dE)`.

Item 3 implies all zero-target gap bounds `#{n:x_n=x_(n+h)}<=h`: a collision must cross the midpoint, and at most `h` pairs of indices do so. Item 2 gives `(x_n/x_(n-1))K=nK`, preserves every time-indexed character value trivial on `K` and every **multiplicative** factorial identity after projection to the quotient; it does not assert field-valued multiplication identities or preserve addition in the quotient.

*Proof.* Let `Q=F_p^*/K` and `kappa=-K`. Applying (11), expanding the coset indicator, and separating parity shows uniformly in `c in Q` and `e in {0,1}` that the number of anchors `1<=n<t` with `n=e (mod 2)` and `f_n K=c` is

\[
 w/4+O(E).                                                  \tag{14}
\]

The error is independent of `d` because the `d` character terms are averaged. In `Q`, call a class exceptional if `c^2=1` or `c^2=kappa`; there are at most four such classes. The involutions `c -> c^(-1)` and `c -> kappa c^(-1)` preserve the exceptional set.

Consider a nonexceptional quotient orbit under these involutions. Its size is `k=2` if `kappa=1`, otherwise `k=4`. Its full preimage has `kw/4` four-element value orbits `{a,-a,a^(-1),-a^(-1)}`. Split these value orbits as evenly as possible between even and odd anchors. For parity `e`, the relevant Wilson reflection on a value is

\[
 \iota_e(a)=\begin{cases}-a^{-1},&e=0,\\ a^{-1},&e=1.\end{cases}
\]

For each pair of quotient classes exchanged by `iota_e`, the parity pool provides `w/2+O(1)` two-element reflection edges, one endpoint in each class. This is immediate when `k=4`; when `k=2`, each four-element value orbit supplies two such edges. By (14), each side needs `w/4+O(E)` anchor values. The capacity hypothesis allows each side to be assigned injectively to the edges. Choose the two subsets of edges with minimum overlap. Only `O(E)` edges are assigned from both sides; each such overlap loses at most two values from the union of first and reflected halves. Different quotient orbits and different parity pools use disjoint full value orbits, so summing these losses gives `O(dE)`.

For exceptional classes, group `c` with `kappa c` and split their sign-pairs `{a,-a}` as evenly as possible into even and odd pools. Reserve `{1,-1}` and `{f_t,-f_t}`; they are distinct because `f_t^2=-1`. Each exceptional class still has `w/2+O(1)` available values in either parity pool, enough by (14). Assign all its first-half anchors injectively, with `x_1=1`; set `x_t=f_t` and `x_q=-1`. The total number of first- and second-half indices in exceptional classes is `O(w+E)`, so their total possible support loss is at most this quantity.

Finally set `x_(q-n)=iota_(n mod 2)(x_n)` for `1<=n<t`, and `x_0=1`. Wilson's relation and quotient agreement follow from the construction and (2). First-half injectivity is built in. Reflection is injective within either parity, and an even reflected value can equal an odd reflected value only if their anchor values are negatives. Splitting entire sign-pairs/value-orbits by parity prevents this. The reserved pair `{1,-1}` also prevents a reflected anchor from equaling the endpoint `x_q=-1`. Thus the second half is injective, proving all four claims. □

There is an infinite diagonal family with exact agreement for **every** character of bounded, increasing order. For an integer `B`, let `L_B` be the odd part of `lcm(1,...,B)` and put `d_B=4L_B`. Dirichlet gives arbitrarily large primes

\[
 p_B\equiv1+4L_B\pmod{8L_B}.
\]

Then `v_2(p_B-1)=2`, `d_B | p_B-1`, and every character order at most `B` that exists modulo `p_B` divides `d_B`. Choose `p_B` sufficiently large that `d_B p_B^(7/8)=o(p_B)` and use the index-`d_B` subgroup. The artificial image has size `q-o(p)`, while `chi(x_n)=chi(f_n)` for every `n` and every such character. The primes are chosen after each fixed `B`; Dirichlet is not being applied to a growing field or modulus uniformly.

This is **not** a factorial counterexample. It does not retain the actual numerical multipliers, their permutation, or full modular Costas. For example, the checked construction at `p=10009`, `d=24` has support `9363/10008`, but only 5448 distinct multipliers and 6234 distinct lag-one multiplier differences, versus 10008 and 10007 required. That finite construction is verified directly; the very conservative sufficient hypothesis `w>=100E` is not asserted for it. Its agreement with low-order characters cannot be substituted for the ordered arithmetic.

## 7. Finite checks and limitations

* `lake env lean Submission/NearSocialist.lean` checks the abstract reflected-singleton parity lemma, the two-bad-values lemma for a balanced four-orbit, and the field identity for the two-term product. The four new theorems have no `sorryAx` dependency. This is **not** a formalization of the asymptotic deficit, the affine estimate, or the full quartet count.
* `python Submission/check_near_socialist.py` checks the quartet and cut construction and all actual Costas lags at small primes, and 10,445 nonidentity affine maps with **all** scaling targets at primes below 53. It also verifies 11,580 short-gap implications in (8). These are consistency checks, not proofs of asymptotics.
* `python Submission/check_near_injective_lift.py` verifies 563 eligible small prime/divisor constructions and the larger displayed examples. At `p=1000033`, `d=48`, its synthetic support is `986289/1000032`, while the actual factorial support is approximately `0.63273` of `q`; the synthetic word has only 355,918 distinct multipliers. The proof of the diagonal family is separate from these finite checks.
* There is even a finite normalized reflected word at `q=28` with one repeated prefix, multiplier permutation, every `c_h<=h`, and lag-one Costas. Its lag-two differences collide: `v_5-v_3=v_9-v_7=12`. This finite check does not establish an asymptotic countermodel and does not satisfy full Costas.
* Separately, `Submission/DensityOneDeficit.md` proves the sublinear qualitative statement `D_p -> infinity` in prime density using actual factorial gap polynomials and Chebotarev. It does not supply a linear deficit.

The remaining task is to prove a new global ordered-arithmetic estimate, for example a linear lower bound for the graph quantities in (6), or a comparable disjoint-collision theorem. Neither (3), the affine bound, the character bound, nor the synthetic construction supplies that missing estimate.
