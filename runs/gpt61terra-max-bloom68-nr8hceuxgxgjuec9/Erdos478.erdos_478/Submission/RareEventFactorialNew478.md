# Rare-event statistics for the factorial orbit: a quotient theorem and sharp obstructions

## Outcome

The conjecture

\[
 \frac{|\{n!\bmod p:1\le n<p\}|}{p}\longrightarrow 1-e^{-1}
\]
**is not proved or disproved here**. I found no theorem in the examined corpus that supplies the required singleton, distinguished-phase, full-orbit statistic. In particular, none of the finite computations below is used as evidence for the limit.

There are four rigorous findings relevant to an attempted proof or disproof.

1. A genuine **Poisson theorem for the exact factorial recurrence** holds for returns to slowly growing-index multiplicative quotient targets, with the starting index uniform even in an arbitrary arithmetic progression of length at least `p^(1/2+epsilon)`. It is proved below by character sums. Both the Palm and independently chosen quotient-target versions are covered. The target is a large coset and the phase is averaged; neither is the singleton at the fixed factorial phase.
2. Wilson reflection makes a four-target multiplicity vector stay at total-variation distance at least `0.792998...` from four independent `Poisson(1)` variables. This disproves a **strong independent-field model**, not the conjectured one-target marginal. Fixed small-gap collision statistics also have explicit non-Poisson arithmetic laws.
3. There is an unconditional infinite-prime construction with **simultaneously maximal, mutually disjoint short-gap collision roots**. It supplies arbitrarily many missing residues, but its guaranteed contribution is sublinear in `p`. An explicit noncircular polynomial-splitting scenario that would give a macroscopic disproof is stated separately; its existence for infinitely many primes is **unproved**.
4. For the natural random-target Bernoulli indicators, the standard Arratia–Goldstein–Gordon neighborhood error is at least `1` for **every choice** of neighborhoods. Even the weaker error that conditions only on the outside *sum* is at least `5/8`. Thus these particular published Poisson bounds cannot prove the scalar limit in this representation. These are limitations of sufficient bounds, not impossibility of the scalar Poisson law.

All results proved below are unconditional. Their external inputs include Weil's character-sum bound, the cited factorial character-sum bound, Dirichlet's theorem, and Chebotarev; the literature assessment also cites the theorems named there. No GRH is assumed. There is no claim of literature-wide novelty. No change was made to `Submission/Spec.lean`.

## 1. Exact model, first collisions, and the scale of the problem

Let `p` be an odd prime, `q=p-1`, `G=F_p^*`, and

\[
 f_n=n!\pmod p\quad(0\le n\le q),\qquad
 r(a)=\#\{1\le n\le q:f_n=a\},\qquad
 A_p=\{f_1,\ldots,f_q\},\quad S=|A_p|,\quad \Delta=q-S.
\]

If `U` is uniform on `G`, put `X_n=1_{U=f_n}` and `W=sum_(n=1)^q X_n=r(U)`. Then `E W=1` and

\[
 \Pr(W=0)=\frac{q-S}{q},\qquad \frac{S}{p}=\frac qp\bigl(1-\Pr(W=0)\bigr). \tag{1}
\]

Thus `Pr(W=0) -> e^(-1)` is exactly the requested support limit. A `Poisson(1)` law for `W`, or convergence of all binomial moments, is stronger than that single zero-probability statement.

For `1<=d<=q-1`, let

\[
 P_d(X)=\prod_{j=1}^d(X+j),\qquad
 c_d=\#\{1\le i\le q-d:f_i=f_{i+d}\}.
\]

The exact recurrence gives `f_(i+d)/f_i=P_d(i)`. Since `P_d(X)-1` is a nonzero polynomial of degree `d<p`,

\[
 c_d\le d,\qquad
 C_2:=\sum_a {r(a)\choose2}=\sum_{d=1}^{q-1}c_d,\qquad
 \sum_{d\le H}c_d\le \frac{H(H+1)}2. \tag{2}
\]

Consequently, if a starting index `I` is uniform on `1,...,q`, the probability that its factorial value is hit again within `H` forward steps is at most `H(H+1)/(2q)`. The same bound holds if `I` and a uniform target `U` are chosen independently and one conditions on `U=f_I`; that conditioning leaves `I` uniform. This is a true arithmetic anti-clustering estimate for `H=o(sqrt(p))`. It is only an **averaged** short-return estimate. It does not control the distinguished phase or returns at macroscopic gaps.

For example, the known stronger moment route would require

\[
 C_2=\frac{q-1}{2}+o(q),                                      \tag{3}
\]

where `(q-1)/2=sum_(d=1)^(q-1) (q-d)/q` is the independent-word baseline. The known unconditional bound `C_2=O(p^(3/2))` does not give (3). When `H=o(sqrt(p))`, (2) shows that the entire short-gap contribution is `o(p)`, so any proof of (3) by gap summation must control the long gaps. Equation (3) is **not asserted** and is not necessary for the support conjecture itself.

## 2. Unconditional rare-event theorem on quotient targets

Let `m|q`, `m>=2`, and let `theta:G -> mu_m` be a multiplicative character of exact order `m`. Let `1<=L<q`, and let `J` be an arithmetic progression, interpreted as distinct least representatives in `[1,q-L]`, of length `M`. Its common difference is nonzero modulo `p`. Choose `I` uniformly from `J`.

### 2.1 A uniform joint-character estimate

There is an absolute constant `C` such that, for every `k>=1`, every distinct `1<=d_1<...<d_k<=L`, and every `z_1,...,z_k in mu_m`,

\[
 \left|\Pr\bigl(\theta(P_{d_j}(I))=z_j\ \text{for all }j\bigr)-m^{-k}\right|
 \le C\frac{(L+1)\sqrt p\log(2p)}{M}.                         \tag{4}
\]

The bound is uniform in `m`, the requested pattern, the offsets, and the progression. It is an absolute-error estimate, so it can be useless for very small pattern probabilities.

**Proof.** Expand each target condition by character orthogonality. For an exponent vector `e_j in {0,...,m-1}`, the resulting character is

\[
 \theta\!\left(\prod_{j=1}^k P_{d_j}(X)^{e_j}\right).
\]

If the vector is nonzero and `j_*` is its largest nonzero index, every factor `X+r` with `d_(j_*-1)<r<=d_(j_*)` has exponent `e_(j_*)`, not divisible by `m`; take `d_0=0`. Since `L<p`, all the relevant linear factors are distinct. Hence this polynomial is not an `m`th power over the algebraic closure, and it has at most `L` distinct roots. The mixed multiplicative/additive Weil bound gives `O((L+1)sqrt(p))` for every completed sum, uniformly in the additive frequency and `m`. Completing the progression contributes the standard `O(log(2p))` factor. The all-zero exponent vector contributes exactly `m^(-k)`; averaging the errors over the `m^k` exponent vectors gives (4). All products are nonzero on `J`, so there is no zero-character ambiguity on the sampled indices. □

### 2.2 Palm and random-coset Poisson laws

Fix `0<epsilon<1/2`. Along any sequence of odd primes for which

\[
 m=m(p)\mid p-1,\quad m\to\infty,\quad \log m/\log p\to0,\quad
 M\ge p^{1/2+\epsilon},                                      \tag{5}
\]

let `J` be any progression as above. Fix `t>=0` and `L=floor(t m)`; when `t=0` the conclusion is trivial. There are two versions.

* **Palm target.** Take the target coset to be `f_I ker(theta)` and count
  \[
   N_{\rm Palm}(t)=\#\{1\le d\le L: f_{I+d}\in f_I\ker\theta\}.
  \]
* **Independent target.** Choose a coset `C` of `ker(theta)` uniformly and independently of `I`, and count
  \[
   N_{\rm ind}(t)=\#\{1\le d\le L:f_{I+d}\in C\}.
  \]

Both counts converge in distribution to `Poisson(t)`. Counts in any fixed collection of disjoint intervals of offsets scaled by `m`, contained in `[0,t]`, converge jointly to independent Poisson variables of the corresponding interval lengths. For the Palm version, one may equivalently choose `I` and `C` independently, then condition on `f_I in C`: the conditioning leaves `I` uniform and forces `C=f_I ker(theta)`.

**Proof.** Write

\[
 E_{p,L,M}=C(L+1)\sqrt p\log(2p)/M,
 \qquad (x)_k=x(x-1)\cdots(x-k+1).
\]

By (4), for every fixed `k>=1`,

\[
 \left|\mathbb E(N_{\rm Palm})_k-\frac{(L)_k}{m^k}\right|
 \le (L)_k E_{p,L,M}.                                         \tag{6}
\]

For the independent target, the first specified hit costs exactly `1/m`; after anchoring it at the smallest selected offset, the other `k-1` conditions are ratio conditions of the form (4), with a translated progression. Hence for `k>=2`,

\[
 \left|\mathbb E(N_{\rm ind})_k-\frac{(L)_k}{m^k}\right|
 \le \frac{(L)_k}{m}E_{p,L,M},
 \qquad \mathbb E N_{\rm ind}=L/m.                            \tag{7}
\]

Under (5), `(L)_k E_(p,L,M)=O(m^(k+1) p^(-epsilon) log p)=o(1)` for each fixed `k`; also `(L)_k/m^k -> t^k`. The factorial-moment method gives the stated Poisson laws. The same calculation with offsets from disjoint intervals gives all joint factorial moments and the joint law. □

The hypotheses are nonvacuous: for each growing integer `m`, Dirichlet gives arbitrarily large primes `p=1 (mod m)`; choose them diagonally so that `log m/log p -> 0`.

**Scope.** This theorem uses the actual multipliers `i+1,i+2,...`, not a randomized multiplier word. Nevertheless, it samples the starting phase, and its target coset contains `q/m` residues. At the requested singleton scale `m=q`, the error in (4) is useless for a horizon of order `q`; the subpower assumption is violated. At a nonwrapped horizon `L=q` there is not even a nonempty set of starting indices of the type used above. The theorem therefore does not imply (1).

### 2.3 Why the quotient theorem cannot determine singleton support

The gap is not merely a matter of taking a limit in notation. The individual factorial character-sum theorem of Garaev–Luca–Shparlinski, `/corpus/src/math_0403422/math0403422.tex`, gives uniformly in nonprincipal `chi`

\[
 \left|\sum_{n=1}^{q}\chi(f_n)\right|
 \ll p^{7/8}(\log p)^{1/4}.                                  \tag{8}
\]

For the actual quotient itinerary and `m` as in (5), character orthogonality therefore gives, uniformly in the `m` cosets,

\[
 N_C:=\#\{n: f_n\in C\}=h+o(h),\qquad h=q/m.                 \tag{9}
\]

Now construct two **synthetic** lifts of this very same quotient itinerary. In each coset, the first lift uses one fixed representative for all its occurrences; its support has size `m`. The second uses as many distinct representatives as possible; its support is

\[
 \sum_C\min(N_C,h)=q-o(q).                                  \tag{10}
\]

Every quotient value, every quotient ratio, and every quotient-return statistic is identical for the two lifts and for the actual factorial word. Their singleton support densities tend respectively to `0` and `1`. Since `h` tends to infinity, both lifts can be chosen with first entry different from `1`, so neither is the factorial word. They need not, and cannot both, obey `x_(n+1)=(n+1)x_n` in the full field; they are not counterexamples to the conjecture. They show exactly what additional full-field arithmetic a quotient-only proof must use. Likewise, multiplying the entire factorial word by a common random phase merely relabels its support and does not change its size.

## 3. Reflection, explicit arithmetic laws, and an infinite-prime construction

### 3.1 Exact reflection rules out independent target multiplicities

Wilson gives, for `0<=n<=q`,

\[
 f_n f_{q-n}=(-1)^{n+1}.                                     \tag{11}
\]

Let `r_o(a)` count odd `n` in `[1,q]` and `r_e(a)` count even `n` there. Reflection maps odd indices to odd indices and even indices to even indices. Accounting for the extra index `0` in the even reflected list,

\[
 r_o(a)=r_o(a^{-1}),\qquad
 r_e(a)-r_e(-a^{-1})=1_{a=-1}-1_{a=1}.                        \tag{12}
\]

In particular, for **every** `a in G`, including the exceptional values,

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).                             \tag{13}
\]

Let `U` be uniform in `G`. The law of

\[
 (r(U),r(-U),r(U^{-1}),r(-U^{-1}))
\]

is supported on the equality event in (13). Four independent `Poisson(1)` variables give that event probability

\[
 e^{-4}\sum_{k=0}^{\infty}\frac{4^k}{(k!)^2}=0.2070019\ldots.
\]

Hence their total-variation distance from the actual four-vector is at least

\[
 1-e^{-4}\sum_{k\ge0}\frac{4^k}{(k!)^2}=0.7929980\ldots       \tag{14}
\]

for every odd `p`. This does **not** disprove a Poisson marginal: if `X,Y,Z,V` are independent `Poisson(1/2)`, the synthetic vector `(X+Z,Y+V,X+V,Y+Z)` satisfies (13) and each coordinate is `Poisson(1)`. It is a consistency model, not a factorial construction.

### 3.2 Fixed-gap laws and parity

For `p>5`,

\[
 c_1=0,\qquad c_2=1+\left(\frac5p\right),\qquad
 c_3=\#\{y\in F_p:y^3-y-1=0\}.                              \tag{15}
\]

Indeed, `P_2(X)-1=X^2+3X+1` has discriminant `5`; and with `y=X+2`, `P_3(X)-1=y^3-y-1`. The roots at which a product factor is zero cannot solve either equation, and for `p>5` neither equation has the excluded starting index `X=0` as a root. Thus `c_2` is `0` for primes `p=2,3 (mod 5)` and `2` for primes `p=1,4 (mod 5)`.

The cubic is irreducible over `Q` with discriminant `-23`, hence its splitting group is `S_3`, with unique quadratic subfield `Q(sqrt(-23))`. It is linearly disjoint from `Q(sqrt(5))`. Chebotarev therefore gives the ordinary prime densities

\[
 \Pr_p(c_2=0,c_3=0)=\frac16,\qquad
 \Pr_p(c_2=2,c_3=3)=\frac1{12}.                              \tag{16}
\]

These are densities of primes, not probabilities over targets. The first family has no collisions of gaps `1,2,3`; the second has five such collision pairs. For example, the second family's five starting indices are distinct: a common root of `P_2-1` and `P_3-1` would have `X+3=1`, hence `X=-2`, where `P_2=0`. Both families are infinite, but the fixed number of collisions cannot give a positive-proportion support deviation.

More generally, for even `d` with `2<=d<=q-2`, the involution `x -> q-d-x` preserves `P_d(x)=1`. Pairing its roots, including the endpoint `x=0` before removing it, gives

\[
 c_d\equiv
 1_{\,(-1)^{d/2}((d-1)!!)^2\equiv 2^d\ (\bmod p)}
 -1_{\,d!\equiv1\ (\bmod p)}\pmod2.                         \tag{17}
\]

For each fixed even `d`, the two relevant integer differences are nonzero, so `c_d` is even for all sufficiently large primes. A naive `Poisson(1)` law for each individual fixed-gap collision count is therefore false. This still does not rule out Poisson multiplicities of a **uniformly chosen target**.

### 3.3 Simultaneous maximal short-gap roots

For every integer `H>=2`, there is a positive-density set of primes, depending on `H`, on which

\[
 c_d=d\quad(2\le d\le H),\qquad
 \Delta\ge\sum_{d=2}^{H}d=\frac{H(H+1)}2-1.                 \tag{18}
\]

The starts realizing these roots may be chosen pairwise distinct across all the displayed gaps.

**Proof.** Put `F_d(X)=P_d(X)-1`. For `d>=2`, `F_d` is irreducible over `Q`: if `F_d=AB` with nonconstant monic integer factors, then `A(-j)B(-j)=-1` for `1<=j<=d`, so `A(-j)+B(-j)=0` at `d` distinct integers, impossible for the nonzero polynomial `A+B` of degree less than `d`. Thus each `F_d` is separable, and different degrees have nonzero pairwise resultants.

Let `K_H` be the compositum of their splitting fields, and let `D_H` be the nonzero integer

\[
 D_H=\prod_{d=2}^{H}(d!-1)\;
      \prod_{d=2}^{H}\operatorname{disc}(F_d)\;
      \prod_{2\le d<e\le H}\operatorname{Res}(F_d,F_e).        \tag{19}
\]

For a prime `p>H+1` that splits completely in `K_H` and does not divide `D_H`, each `F_d` has `d` distinct roots modulo `p`; no two such root sets intersect, and no root is `0`. A root cannot be one of `p-d,...,p-1`, where a product factor vanishes. Its least representative is therefore a valid start `1<=i<=q-d`. Each distinct start has a later equal factorial, so these starts are among the `Delta` nonfinal occurrences. This proves (18). Chebotarev supplies a set of density `1/[K_H:Q]` before finitely many exclusions. □

Choosing a prime for each `H` diagonally, with `p` arbitrarily large relative to `H`, gives an infinite sequence with arbitrarily large `Delta` and with all these actual collision polynomials split. The forced quantity in (18) can be made `o(p)`; there is no upper estimate on the actual deficit and no contradiction with `Delta~p/e`. This also shows why an average over all ratio targets cannot be substituted for the marked target `1`: on these primes the short-gap root count at `1` is about `H^2/2`, while the average over all nonzero ratio targets is only about `H` when `H^2=o(p)`.

### 3.4 A root-overlap caveat and an unconditional aggregate correction

Write `S_p` for the value of `S` at prime `p`, and let `rho_d(p)` be the number of roots of `F_d` in `F_p`. The Klurman–Munsch corpus source, `/corpus/src/1505.01198/factorialsfinal.tex`, uses the translated variable `t=x+1` and displays a prime-average comparison with a sum of these root counts in the equation labeled `missing`. One tempting pointwise justification is **false**: at `p=23`, for odd `d=3,5,...,21`,

\[
 \sum_{d=3,5,\ldots,21}\rho_d(23)=8>7=23-S_{23}.
\]

The respective root counts are `(2,0,2,0,1,1,0,1,0,1)`. For example, the same start `x=1` is a root for both gaps `3` and `7`, and `x=0` is a root for gaps `11` and `21` but is not a starting index in `[1,q]`. A repeated start does not automatically yield two distinct nonfinal positions. This finite counterexample refutes the naive **per-prime** inequality, not the source's prime-average theorem or its displayed averaged inequality.

The overlap issue can, in fact, be corrected at the aggregate level without assuming root independence. Using the nonzero integer `D_H` from (19), for every `x>=2` and `H>=2`,

\[
 \sum_{p\le x}(p-S_p)\ge
 \sum_{d=2}^{H}\sum_{p\le x}\rho_d(p)
 -O\!\bigl(H^6\log(2H)\bigr).                                \tag{19a}
\]

Indeed, for every prime `p>H+1` not dividing `D_H`, the roots of all `F_d`, `2<=d<=H`, are mutually disjoint valid starts; no splitting hypothesis is needed, so `p-S_p>=sum_(2<=d<=H) rho_d(p)`. On every exceptional prime the entire root sum is `O(H^2)`. To count exceptional primes, each complex root of `F_d` lies within distance `1` of some `-j`, hence has modulus at most `H+1`. The product formulas give `|Res(F_d,F_e)| <= [2(2H+1)^H]^H` and `|disc(F_d)| <= [H(2H+1)^(H-1)]^H`. Hence `log|D_H|=O(H^4 log(2H))`, so `D_H` has `O(H^4 log(2H))` prime divisors; the primes `p<=H+1` are absorbed as well. This proves (19a). For `H` of order `log log x / log log log x`, the correction is `o(pi(x))`. Thus overlap is not by itself a refutation of the published prime-average lower bound; (19a) does not verify that source's separate analytic estimates, and neither result gives a linear all-prime law.

### 3.5 A hypothetical macroscopic splitting family

A **noncircular but unproved disproof scenario** is explicit. If infinitely many primes satisfied

\[
 H_p=\lfloor\sqrt p\rfloor,\qquad
 p\nmid D_{H_p},\qquad p\text{ splits completely in }K_{H_p}, \tag{20}
\]

then (18) would give `S/p <= 1/2+o(1)` on that subsequence, disproving the conjecture. No existence of even an infinite family satisfying (20) is established. Chebotarev with each `H` fixed does **not** provide the needed relation `H~sqrt(p)` as the splitting field grows, and the exclusions in (19) also have to be controlled. The scenario is not assumed anywhere else in this report.

## 4. Why published Chen–Stein bounds do not isolate this orbit

This section proves two no-go results for the **natural** indicators `X_i=1_{U=f_i}`. In fact, they hold for every deterministic word of length `q` on a `q`-element alphabet. Neighborhoods may be chosen after inspecting the entire word, but are fixed before sampling the target.

### 4.1 Full outside-sigma conditioning: a sharp lower bound

For each `i`, let `B_i` be any subset of `[q]` containing `i`. Define the standard Arratia–Goldstein–Gordon quantities

\[
 \begin{aligned}
 b_1&=\sum_i\sum_{j\in B_i}\Pr(X_i=1)\Pr(X_j=1),\\
 b_2&=\sum_i\sum_{j\in B_i\setminus\{i\}}\mathbb E[X_iX_j],\\
 b_3&=\sum_i\mathbb E\left|
       \mathbb E[X_i-1/q\mid\sigma(X_j:j\notin B_i)]\right|.
 \end{aligned}                                                \tag{21}
\]

Then the following is an exact, universal obstruction:

\[
 \boxed{\ b_1+b_2+b_3\ge1\ }.                                \tag{22}
\]

The constant `1` is sharp: for a permutation word and `B_i=[q]`, one has `b_1=1`, `b_2=b_3=0`.

**Proof.** Let `O_i={f_j:j notin B_i}` and `s_i=|O_i|`. If `f_i in O_i`, the outside indicators reveal `X_i`, so the `i`th contribution to `b_3` is `2(q-1)/q^2`. If `f_i notin O_i`, the outside observations identify each label in `O_i` and otherwise leave a uniform target among the `q-s_i` remaining labels. Direct conditioning gives

\[
 b_{3,i}=\begin{cases}
 2(q-1)/q^2,&f_i\in O_i,\\
 2s_i/q^2,&f_i\notin O_i.
 \end{cases}                                                   \tag{23}
\]

Let `a` be the number of labels of multiplicity exactly one; equivalently there are `a` singleton positions. For every `i`, `|B_i|+s_i>=a`: each singleton label is either represented outside `B_i` or its unique index lies inside `B_i`.

At a singleton position, `f_i notin O_i`, so `b_(1,i)+b_(3,i)>=(|B_i|+2s_i)/q^2>=a/q^2`. At a nonsingleton position with `f_i notin O_i`, all its other occurrences are inside `B_i`, so `b_(2,i)>=1/q` and the total is at least `(q+a)/q^2`. At a nonsingleton position with `f_i in O_i`, (23) is already at least `(q+a)/q^2`, since the existence of a nonsingleton gives `a<=q-2`. Summing over the `a` singleton and `q-a` nonsingleton positions yields exactly the lower bound `1`. □

The form in Fang–Siegmund, `/corpus/src/1403.4692/1403.4692.tex`, §3, theorem labeled `t3` in the source, bounds the scalar Poisson total-variation distance by `(1 wedge 1/lambda)(b_1+b_2+b_3)`. Here `lambda=1`; its right side is never smaller than `1`. Chen–Röllin, *Approximating dependent rare events*, Bernoulli 19 (2013), arXiv:1306.4158, §2, gives the related AGG bound. No choice of neighborhoods makes this direct bound tend to zero.

### 4.2 Even conditioning only on the outside count cannot make the standard bound vanish

A weaker bound displayed in Novak's corpus survey, `/corpus/src/1901.01847/1901.01847.tex`, §2.2, theorem labeled `T37` in the source, replaces `b_3` by

\[
 \delta_3=\sum_i\mathbb E\left|
  \mathbb E[X_i-1/q\mid V_i]\right|,\qquad
 V_i=\sum_{j\notin B_i}X_j;
 \quad \delta_1=b_1,\ \delta_2=b_2.                         \tag{24}
\]

For **every** word and **every** such collection of neighborhoods,

\[
 \boxed{\ \delta_1+\delta_2+\delta_3\ge\frac58\ }.           \tag{25}
\]

**Proof.** Let `t_i` be the number of occurrences of `f_i` outside `B_i`, and let `h_i` be the number of target labels whose outside multiplicity equals `t_i`. Since `U` is uniform, conditioning on `V_i` gives the exact formula

\[
 \delta_{3,i}=\frac{2(q-h_i)}{q^2}.                           \tag{26}
\]

Let `S` be the number of occupied labels, `z=q-S` the number of empty labels, `a` the number of singleton labels, `u=z/q`, and `alpha=a/q`. The total length is `q`, so `z=sum_(r>=2)(r-1)N_r`, where `N_r` is the number of multiplicity-`r` labels. Thus the number of nonsingleton positions is at most `2z`, and

\[
 \max(0,1-2u)\le\alpha\le1-u.                                \tag{27}
\]

For a singleton position `t_i=0`, with `s_i` the number of labels seen outside `B_i`, (26) gives `delta_(3,i)=2s_i/q^2`. Every occupied label either appears outside or has an index in `B_i`, so `|B_i|+s_i>=S`; that position contributes at least `S/q^2=(1-u)/q` to `delta_1+delta_3`.

For a nonsingleton position with `t_i=0`, all other occurrences lie in `B_i`, contributing at least `1/q` to `delta_2`. If instead `t_i>0`, none of the `z` globally empty labels can have outside multiplicity `t_i`, so `delta_(3,i)>=2z/q^2=2u/q`. Summing gives

\[
 \delta_1+\delta_2+\delta_3
 \ge \alpha(1-u)+(1-\alpha)\min(1,2u).                        \tag{28}
\]

Using (27), the right side is at least `1-3u+6u^2>=5/8` for `0<=u<=1/3`, at least `1-2u+3u^2>=2/3` for `1/3<=u<=1/2`, and at least `1-u(1-u)>=3/4` for `1/2<=u<=1`. This proves (25). □

The coefficients in the cited count-conditioned Poisson bound are positive constants at `lambda=1`, so (25) also prevents that bound from tending to zero. This does **not** rule out a different coupling, different random variables, grouping into blocks, or a Stein argument that retains signed cancellations instead of taking these absolute values.

### 4.3 These no-go results are not a disproof

There are deterministic `q`-letter words with all the desired Poisson binomial moments, to which (22) and (25) still apply. For instance, take `K=floor(log log(q+3))`, initially give `floor(q/(e k!))` labels multiplicity `k` for each `1<=k<=K`, and give the other labels multiplicity zero. The number `R` of remaining occurrences is `o(q)`, while the number of zero labels is `~q/e`; put one extra occurrence on each of `R` zero labels. The resulting word has length exactly `q` and, for every fixed `j`,

\[
 \frac1q\sum_a {r(a)\choose j}\longrightarrow\frac1{j!}.
\]

This is a synthetic word, not a factorial word. It shows that failure of the displayed sufficient error bounds is compatible even with the full moment hypothesis.

There is also an information-theoretic warning about demanding microscopic **vector** independence. The random vector `(X_1,...,X_q)` has at most `q` possible values, while a product of `q` independent `Bernoulli(1/q)` variables puts probability `1-2/e+o(1)` on vectors with at least two ones. Each such vector has probability `O(q^(-2))`, so at most `O(1/q)` of that mass lies in the actual support. Consequently

\[
 d_{\rm TV}\bigl(\mathcal L(X_1,\ldots,X_q),
              \operatorname{Ber}(1/q)^{\otimes q}\bigr)
 \ge 1-2/e-o(1).                                             \tag{29}
\]

This does not preclude Poisson convergence of `W`, or weak convergence after macroscopic time rescaling. It only rules out total variation of the entire fine-grained indicator vector.

## 5. Finite dynamics and the corpus assessment

To make a periodic nonzero-base skew product, let `t in Z/qZ` use representatives `0,...,q-1`, and define

\[
 T(t,y)=(t+1,(t+1)y),\qquad y\in G,                           \tag{30}
\]

where the first coordinate is reduced modulo `q` and the second is in `F_p`. Starting at `(0,Y)`, its first `q` ordinates are `Y f_1,...,Y f_q`. Wilson gives

\[
 T^q(t,y)=(t,-y),\qquad T^{2q}=\mathrm{id}.                   \tag{31}
\]

The uniform measure on the full finite state space is stationary, but the system is not mixing: its base-phase events recur exactly every `q` steps. The fixed-phase measure with `Y` uniform, which is the one giving (1), is not stationary under `T`.

This is more than an unverified technical hypothesis. For a fixed singleton ordinate, let `W_{4q}` count its visits in `4q` steps, either from uniform full state or from phase `0` and uniform `Y`. Equation (31) gives `W_{4q}=2W_{2q}` identically, while `E W_{4q}=4`. Therefore

\[
 d_{\rm TV}(\mathcal L(W_{4q}),\operatorname{Poisson}(4))
 \ge \Pr(\operatorname{Poisson}(4)\text{ is odd})
 =\frac{1-e^{-8}}2.                                           \tag{32}
\]

Thus an all-times singleton Poisson process theorem cannot hold for this periodic extension. This does not rule out the single time `q`, which is all the support conjecture needs.

The following corpus results were checked at the theorem level, not inferred from their titles.

* Grebennikov–Sagdeev–Semchankau–Vasilevskii, *On the sequence `n! mod p`*, `/corpus/src/2204.01153/2204.01153.tex`, prove `|A_p A_p|=p-O(p^(13/14)(log p)^(4/7))` and hence `|A_p| >= (sqrt(2)+o(1))sqrt(p)`. Their strong ratio/product-set estimates are not singleton fibre multiplicity estimates.
* Garaev–Luca–Shparlinski, *Character sums and congruences with n!*, `/corpus/src/math_0403422/math0403422.tex`, prove (8) and an averaged second-moment bound yielding the known `O(p^(3/2))` collision energy. Neither gives the `O(p)` asymptotic (3), let alone all higher marked moments.
* Klurman–Munsch, *Distribution of factorials modulo p*, `/corpus/src/1505.01198/factorialsfinal.tex`, state an unconditional lower bound of order `log log x / log log log x` for the prime-average number of omitted residues. Section 3.4 above identifies a root-overlap issue with a pointwise reading of their root-count comparison and gives an unconditional aggregate correction; it does not recheck their separate analytic estimates. Even taken as stated, the result is an unnormalized prime average, not an all-prime linear asymptotic.
* Cobeli–Zaharescu, *Factorials mod p and the average of modular mappings*, `/corpus/src/2011.07582/OnFactorialsModp.tex`, prove Poisson occupancy for almost all members of a space of **random mappings/tuples** and state the corresponding factorial behavior as a conjecture. The exceptional set can contain the factorial map; their averaging theorem is not a quenched factorial theorem.
* Chazottes–Collet, `/corpus/src/1007.0171/1007.0171.tex`, prove Poisson visits under nonuniform hyperbolicity, an exponential-tail Young tower, and typical-center hypotheses. Abadi–Saussol, `/corpus/src/1003.4856/1003.4856.tex`, assume a fixed stationary alpha-mixing process and use a normalizing factor `lambda(A)` that need not tend to `1`. The periodic skew product and the fixed-phase law above meet neither set of hypotheses, and (32) explicitly excludes their all-times conclusion here.
* The dependent-array theorem in Novak, `/corpus/src/1901.01847/1901.01847.tex`, §1.2, assumes the limiting zero-event probability itself in one formulation. Taking that hypothesis at `lambda=1` would assume precisely the conclusion in (1); it is not an independent proof. The noncircular error-bound versions are addressed in §4.

This is an assessment of the named corpus results, not a claim that every publication has been exhaustively searched.

## 6. Explicit remaining gaps and verification

The unproved steps that would be needed for the original question are:

1. **Singleton resolution:** obtain genuinely new full-field information at `m=q`; (4) and (9) only handle cosets of size tending to infinity. Individual fixed gaps already exhibit the arithmetic anomalies in (15)–(17).
2. **Distinguished phase / long returns:** control the actual phase `0` through `q` steps, not merely an average over a long progression of starting phases. In the moment approach even the long-gap estimate (3) is presently missing; (3) by itself would still not prove the support limit.
3. **Adaptive dependence:** find a usable signed or otherwise weaker long-range mechanism for the actual word. The nonnegative, absolute neighborhood errors in (21) and (24) are provably too large. No such alternative estimate is claimed here.
4. **Disproof alternative:** prove an infinite family with a fixed positive support deviation. The explicit splitting scenario (20) would suffice but is wholly unproved; the fixed-`H` Chebotarev construction is far too weak.

For finite checks, `Submission/check_rare_event_factorial_new478.py` exhausts all words and all per-index neighborhood choices for `q=2,3,4,5` (optimizing independently in each index), checks (22) and (25), independently checks the conditional-expectation partition formula, and verifies the Wilson, gap-2/gap-3, and even-gap parity identities for all 94 odd primes through 500 and 10,626 even gaps. It also checks that `p=449` has `(c_2,c_3,c_4)=(2,3,4)` with nine disjoint starts, verifies the `p=23` root-overlap counterexample, and checks quotient lifts and recurrence ratios at `p=1009`. These are checks of finite formulas only, not proofs of Weil, Chebotarev, a limit, or (20).

`Submission/Spec.lean` had SHA-256 `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc` before and after this investigation.
