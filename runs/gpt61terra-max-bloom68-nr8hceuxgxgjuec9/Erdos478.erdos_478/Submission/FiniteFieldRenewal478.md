# Finite-field phase and renewal attempt for factorial support

## Status

The factorial support limit in Erdős 478 is **not proved or disproved** here. The argument below gives exact renewal/PGF equations, an unconditional character-mixing theorem after a bounded *local* nonhit condition, an unconditional sparse-spectrum bound for the genuinely adaptive first-hit discrepancy, and a precise remaining marked long-gap estimate. The bounded-memory and independently rephased models do **not** transfer to the actual factorial word by the estimates proved here. In particular, no iid or real-factoradic independence assumption is used for the factorial results. `Submission/Spec.lean` was not edited.

Let `p` be an odd prime, `q=p-1`, `G=F_p^*`, and `f_n=n! mod p` for `0<=n<=q`. For `1<=n<=q`, set

\[
 A_n=\{f_1,\ldots,f_n\},\quad A_0=\varnothing,\quad s_n=|A_n|,\quad u_n=q-s_n,\quad
 \epsilon_n={\bf1}_{f_n\notin A_{n-1}}.
\]

For a uniform `a in G`, put `X_n(a)=1_{a=f_n}` and `r_n(a)=sum_{j<=n} X_j(a)`, with `r=r_q`. Then `E r=1` and

\[
 \mathbb P(r=0)=u_q/q=1-|A_q|/q.
\]

The desired support limit is thus `u_q/q -> exp(-1)`. The limiting marginal distribution `r -> Poisson(1)` would be stronger.

## 1. Exact renewal and occupancy equations

For `d>=1` define the *ordered* gap product and its return indicator

\[
 P_d(x)=\prod_{h=1}^d(x+h),\qquad R_{i,j}={\bf1}_{P_{j-i}(i)=1}={\bf1}_{f_i=f_j}\quad(i<j),\qquad R_{i,i}=1.
\]

Let `T_1` be the first hit of the random target, with `T_1=infinity` if there is none. Exactly,

\[
 \mathbb P(T_1=i)=\epsilon_i/q,\qquad
 1=\epsilon_j+\sum_{i<j}\epsilon_i R_{i,j}.                 \tag{1}
\]

The latter is the first-source renewal equation: if `f_j` occurred before, there is exactly one first index `i` with `f_i=f_j`. It involves the **true** first-source weights `epsilon_i`.

For `i<j`, define the first-return kernel and the no-later-return indicator

\[
 H_{i,j}=R_{i,j}\prod_{i<k<j}(1-R_{i,k}),\qquad
 K_i=\prod_{i<k\le q}(1-R_{i,k}).
\]

The kernels are `0` or `1`, not independent geometric probabilities. Their exact renewal equation is

\[
 R_{i,j}=H_{i,j}+\sum_{i<k<j}H_{i,k}R_{k,j}.              \tag{2}
\]

If `T_h` is the `h`th hit, then for `i_1<...<i_h`

\[
 \mathbb P(T_1=i_1,\ldots,T_h=i_h)
 =\frac{\epsilon_{i_1}}q\prod_{v=1}^{h-1}H_{i_v,i_{v+1}},
\]

and multiplying the summand by `K_{i_h}` and summing gives `P(r=h)`. These identities are exact because conditioning on `X_i=1` fixes the target to `f_i`.

There is also a direct support recurrence. Put

\[
 e_n={\bf1}_{f_n\in A_{n-1}}-s_{n-1}/q,\qquad
 t=1-1/q,\qquad w_n=t^{q-n}.
\]

Then

\[
 u_n=t u_{n-1}+e_n,\qquad
 \boxed{\frac{u_q}{q}=t^q+\frac1q\sum_{n=1}^q w_n e_n.}     \tag{3}
\]

Consequently the support theorem is **equivalent** to the signed estimate

\[
 D_p:=\sum_{n=1}^q w_n e_n=o(q).                           \tag{4}
\]

This signed cancellation is necessarily substantial for *every* word of length `q` on `q` labels, independently of the conjecture. If `S=s_q`, the `S` new-label steps contribute exactly `S(S-1)/(2q)` to `sum |e_n|`; the `q-S` repeat steps contribute at least `(q-S)^2/q`. Minimizing the resulting quadratic and using `w_n>=t^{q-1}` gives

\[
 \sum_{n=1}^q w_n|e_n|\ge t^{q-1}\left(\frac q3-\frac12\right)
 =\left(\frac1{3e}+o(1)\right)q.                           \tag{4a}
\]

Thus proving (4) by taking absolute values at each actual conditional step is impossible.

From (1), its exact marked arithmetic form is

\[
 \boxed{D_p=\sum_{d=1}^{q-1}\sum_{i=1}^{q-d}
 \epsilon_i w_{i+d}\left({\bf1}_{P_d(i)=1}-\frac1q\right).} \tag{5}
\]

This is a concrete sufficient estimate as well as an equivalent reformulation, not an established cancellation bound.

For all `0<=z<=1`, with `0^0=1`, set `F_n(z)=q^{-1} sum_a z^{r_n(a)}` and `alpha_z=1+(z-1)/q`. The exact PGF update and its solution are

\[
 F_n(z)=F_{n-1}(z)+\frac{z-1}{q}z^{r_{n-1}(f_n)},
\]
\[
 \boxed{F_q(z)=\alpha_z^q+\frac{z-1}{q}\sum_{n=1}^q
 \alpha_z^{q-n}\bigl(z^{r_{n-1}(f_n)}-F_{n-1}(z)\bigr).} \tag{6}
\]

Thus the signed residual in (6) being `o(q)` for each fixed `z in [0,1)` would yield the Poisson(1) marginal law; `z=0` is precisely (3). The marked quantity `z^{r_{n-1}(f_n)}` is not an independent sample from the empirical distribution `F_{n-1}`.

As another sufficient route, let `C_k=sum_a binom(r(a),k)`. Then `C_0=q`, `C_1=q`,

\[
 C_k=\sum_{i_1<\cdots<i_k}\prod_{v=1}^{k-1}R_{i_v,i_{v+1}}\quad(k\ge1),\qquad
 \mathbb P(r=0)=\frac1q\sum_{k=0}^{q}(-1)^k C_k.         \tag{7}
\]

If `C_k/q -> 1/k!` for every fixed `k`, Bonferroni gives the support limit. This is only a sufficient route: support convergence alone need not imply all moment asymptotics.

## 2. What conditioning and a common field phase really do

Let `Z_n=f_n/a`, with the same uniform target `a` throughout. For `u_{n-1}>0`, conditioning on all earlier nonhits makes `Z_n` uniform on

\[
 G\setminus \{f_n/b:b\in A_{n-1}\}.
\]

Thus its total-variation distance from the uniform law on `G` is exactly `s_{n-1}/q`. For a nonprincipal multiplicative character,

\[
 \mathbb E[\chi(Z_n)\mid T_1\ge n]
 =-\frac{\chi(f_n)}{q-s_{n-1}}\sum_{b\in A_{n-1}}\overline{\chi(b)}. \tag{8}
\]

The corresponding hazard is

\[
 \mathbb P(X_n=1\mid T_1\ge n)=\frac{\epsilon_n}{q-s_{n-1}}. \tag{9}
\]

Parseval makes the loss in a one-mode estimate explicit. With `s=s_{n-1}`, the nonprincipal conditional Fourier coefficients in (8) satisfy

\[
 \sum_{\chi\ne1}|\mathbb E[\chi(Z_n)\mid T_1\ge n]|^2=\frac{s}{q-s},
\]

while their *marked* sum is exactly

\[
 \sum_{\chi\ne1}\chi(f_n)\sum_{b\in A_{n-1}}\overline{\chi(b)}
 =q{\bf1}_{f_n\in A_{n-1}}-s.
\]

Hence small individual coefficients do not control the value of the conditioned phase distribution at the singleton 1.

For a fixed `n,d`, `Z_{n+d}=P_d(n)Z_n`; multiplication by the deterministic product is a permutation and preserves total-variation distance. It is not a mixing transition. In particular, if the conjectured support limit holds, the conditioned phase distribution immediately before the last step stays a positive distance, tending to `1-exp(-1)`, from uniform.

Equivalently, multiply the entire word by one uniform `Z`. For fixed sets `A,B subset G`,

\[
 \mathbb P(1\in ZA)=|A|/q,\quad
 \mathbb P(1\in ZA,1\in ZB)=|A\cap B|/q.
\]

A common phase does not randomize their overlap. If `A` is actual past support and `B` a future block of `b` distinct labels, the conditional block-hit probability is exactly

\[
 \frac{b-|A\cap B|}{q-|A|}
 =\frac bq-\frac{|A\cap B|-|A|b/q}{q-|A|}.               \tag{10}
\]

Therefore uniform block hitting would require cancellation of the *adaptive* overlap discrepancy in (10); it does not follow from uniform initial phase or from character estimates for a fixed test set.

## 3. What bounded memory does and does not prove

Let

\[
 \epsilon_n^{[L]}={\bf1}_{f_n\notin\{f_i:\max(1,n-L)\le i<n\}},\quad
 E_L=\sum_{n=1}^q(1-\epsilon_n^{[L]}).
\]

For a fixed gap `d`, `P_d(x)-1` has degree `d`, so `c_d:=sum_i R_{i,i+d}<=d`. Consequently

\[
 E_L\le\sum_{d=1}^L c_d\le L(L+1)/2.                    \tag{11}
\]

For `L=o(sqrt(q))`, a current hit with no hit in the last `L` steps has total first-hit mass

\[
 \sum_n\mathbb P(X_n=1,\ X_i=0\text{ for }n-L\le i<n)
 =\frac1q\sum_n\epsilon_n^{[L]}=1-o(1).
\]

By contrast, the corresponding full-history first-hit mass is `s_q/q`, and their **exact** difference is

\[
 \frac1q\sum_n(\epsilon_n^{[L]}-\epsilon_n)
 =\frac{q-s_q-E_L}{q}.                                    \tag{12}
\]

Hence under the desired conclusion this discarded old-memory contribution tends to `exp(-1)`, not zero. Bounded-memory nonhits alone cannot replace full-history nonhits in the first-hit calculation. The same obstruction holds directly at the level of conditional hazards. Let `B_n={f_i:max(1,n-L)<=i<n}`, let `h_n` be the full-history hazard (9), and let

\[
 h_n^{[L]}=\frac{\epsilon_n^{[L]}}{q-|B_n|}
\]

be the hazard conditioned only on the last `L` nonhits. For `p>=5` all these conditional laws exist because `f_1=f_{q-1}=1`, so at least one residue is unvisited even at the end. At every globally old but locally new index, `h_n=0` and `h_n^[L]>=1/q`. Therefore

\[
 \boxed{\sum_{n=1}^q|h_n-h_n^{[L]}|\ge\frac{q-s_q-E_L}{q}.} \tag{12a}
\]

In particular, if the desired support theorem holds and `L=o(sqrt(q))`, the left side has limit inferior at least `exp(-1)`: one cannot justify multiplying local conditional hazards by proving their accumulated absolute difference from the true hazards is `o(1)`.

There is a valid but different delayed-history reduction. Define

\[
 D_{p,L}=\sum_{d>L}\sum_{i=1}^{q-d}\epsilon_i w_{i+d}
 \left({\bf1}_{P_d(i)=1}-1/q\right).
\]

Dropping *recent* support while keeping the entire older support gives

\[
 \boxed{|D_p-D_{p,L}|\le L(L+1)/2+L.}                      \tag{13}
\]

Indeed the recent-hit indicator differs from the full one at no more than `E_L` positions, and the baseline support changes by at most `L` at each of `q` positions. Thus for `L=o(sqrt(q))`, it suffices, equivalently, to estimate the genuinely adaptive long-gap sum `D_{p,L}=o(q)`. No old first-source weights have been discarded.

## 4. Actual finite-field mixing after *local* nonhits

The following is a genuine unconditional mixing result, but it is weaker than singleton or full-history mixing.

Choose `J` uniformly in `{1,...,q-D}` and independently choose the target `a` uniformly in `G`. Condition on `a=f_J` and on the preceding `L` nonhits. Write `d_1,...,d_k>=1`, `D=d_1+...+d_k<q`, `D_0=0`, `D_v=d_1+...+d_v`, and

\[
 Y_v=\frac{f_{J+D_v}}{f_{J+D_{v-1}}}=P_{d_v}(J+D_{v-1}).
\]

Set `M=q-D-L(L+1)/2`. If `M>0`, then for every character tuple with at least one nonprincipal entry,

\[
 \boxed{\left|\mathbb E\!\left[\prod_{v=1}^k\chi_v(Y_v)\mid
       a=f_J,\ a\ne f_{J-h}\ (1\le h\le L,\ J-h\ge1)\right]\right|
 \le\frac{(D-1)\sqrt p+D+1+L(L+1)/2}{M}.}                 \tag{14}
\]

Thus every individual mixed character moment tends to zero uniformly in the characters when `D=o(sqrt(p))` and `L=o(sqrt(p))`.

**Proof.** The condition selects `J` uniformly from the indices with `epsilon_J^[L]=1`; by (11) it removes at most `L(L+1)/2` of the `q-D` starts. On the full field, the distinct gap polynomials have disjoint simple roots in `{-1,...,-D}`. Express all characters as powers of a generator. For any nontrivial tuple the resulting product is not a perfect `(p-1)`st power; the multiplicative Weil bound is `(D-1)sqrt(p)`. At most `D` roots in principal-character factors and the endpoint `J=0` must be removed. Finally remove the at most `L(L+1)/2` locally repeated starts, and divide by the number retained. This proves (14).

For one gap the sharper bound is

\[
 \left|\mathbb E[\chi(P_d(J))\mid\text{local condition}]\right|
 \le\frac{(d-1)\sqrt p+1+L(L+1)/2}
          {q-d-L(L+1)/2},                                \tag{15}
\]

because `chi(P_d(x))=0` at its `d` excluded roots and the only extra nonzero field point is `x=0`.

The conclusion is *not* iid or singleton mixing:

* For `k>=2`, the whole vector `(Y_1,...,Y_k)` has at most `q-D` possible values, so its total-variation distance from uniform on `G^k` is at least `1-(q-D)/q^k`, which tends to 1. All the individual nontrivial Fourier coefficients can tend to 0 while the joint law remains almost singular.
* For `p>=5`, `c_2=1+(5/p)` (Legendre symbol): `P_2(x)-1=x^2+3x+1`, whose discriminant is 5. Along primes `p=2,3 mod 5` it is **identically zero**, even after the local conditioning. Along primes `p=1,4 mod 5` the unconditioned root count is 2 (local conditioning may discard roots). Both prime classes occur infinitely often. Therefore the marked singleton `P_2(J)=1` does not have relative probability `1/q+o(1/q)` even though all the low-complexity character estimates hold.
* If one conditions on *all* previous nonhits and `a=f_J`, the starting weight is `epsilon_J`, not `epsilon_J^[L]`. For `J<=m`, the two conditional start laws are uniform on nested sets and their exact total-variation distance is
  \[
  1-\frac{s_m}{m-E_{L,m}},\qquad E_{L,m}=\sum_{n<=m}(1-\epsilon_n^{[L]}).
  \]
  If the support conjecture holds, `m=q-o(q)` and `L=o(sqrt(q))`, this distance tends to `exp(-1)`. In particular the local estimate cannot be transferred to true first sources by a small-TV argument.

Also, even *unweighted* gapwise absolute errors cannot be summed to `o(q)`. Each `c_d` is an integer, whereas the uniform comparator `(q-d)/q` lies in `(0,1)`. Since `q` is even,

\[
 \sum_{d=1}^{q-1}\left|c_d-\frac{q-d}{q}\right|
 \ge\sum_{d=1}^{q-1}\frac{\min(d,q-d)}q=\frac q4.       \tag{16}
\]

The same lower bound up to `O(L)` remains after deleting `d<=L`. It does not assert an absolute lower bound for the differently weighted sum in (5); it shows why taking absolute errors gap by gap cannot prove the relevant unweighted second-moment asymptotic. The missing mechanism must use signed, inter-gap cancellation and the first-source dependence.

## 5. A genuine adaptive sparse-spectrum estimate

For a set `T` of `K>=1` nonprincipal multiplicative characters, possibly selected after examining the complete factorial word, put

\[
 D_{L,T}=\frac1q\sum_{\chi\in T}\sum_{\substack{i<j\\j-i>L}}
 \epsilon_i w_j\chi(f_j/f_i).
\]

Character orthogonality gives `D_{p,L}=D_{L,all}`. Unconditionally and uniformly in `L` and `T`,

\[
 \boxed{|D_{L,T}|\ll \log(2K)\min\{p^{7/8}\sqrt K,\ p^{5/4}\}.} \tag{17}
\]

In particular any `K=o(p^{1/4}/log^2 p)` selected modes contribute `o(p)`, even with the actual adaptive `epsilon_i`. This does not bound the remaining almost-full spectrum.

**Proof sketch with all needed estimates.** First, for every nonprincipal `chi`, every index interval `I`, and every real `theta`,

\[
 \left|\sum_{n\in I}\chi(f_n)e^{2\pi i\theta n}\right|\ll p^{7/8}. \tag{18}
\]

Average `K_0=floor(p^{1/4})` shifts and apply Cauchy. In the resulting complete square, the off-diagonal correlation of `P_u` and `P_v`, `u>v`, is `O((u-v)sqrt(p)+v)` by the multiplicative Weil bound and the at most `v` cancelled roots. Thus the right side is bounded by `p/sqrt(K_0)+p^{3/4}sqrt(K_0)+O(K_0+p^{1/2}sqrt(K_0))`. Abel summation extends (18) to the monotone weights `w_n`.

On the time group of size `2q`, the interval kernel `1_{L<j-i<q}` has normalized Fourier coefficients `O((1+dist(t,0))^{-1})`. Let

\[
 A_\chi(t)=\sum_i\epsilon_i\overline{\chi(f_i)}e_{2q}(-ti),\quad
 B_\chi(t)=\sum_jw_j\chi(f_j)e_{2q}(tj),\quad
 E(t)=\sum_{\chi\in T}|A_\chi(t)|^2.
\]

The first-source labels are distinct, so character and time orthogonality give

\[
 E(t)\le q s_q,\qquad\sum_t E(t)=2qK s_q.                \tag{19}
\]

Splitting time frequencies at distance `K` and using Cauchy in the tail yields

\[
 \sum_t|\widehat H_L(t)|\sqrt{E(t)}\ll\sqrt{q s_q}\log(2K). \tag{20}
\]

By (18), `||B(t)||_2 << p^{7/8}sqrt(K)`. Alternatively character orthogonality and `w_j<=1` give `||B(t)||_2^2<=q sum_a r(a)^2`. The elementary window bound using `c_d<=d` is

\[
 \sum_a r(a)^2\le\frac{q+H-1}{H^2}\left(qH+2\sum_{d<H}(H-d)c_d\right)
 \ll p^{3/2}
\]

on taking `H=floor(sqrt(q))`. Inserting the better of the two bounds for `||B(t)||_2` into (20), and using `s_q<=q`, proves (17).

For the complete spectrum the bound (17) is only `O(p^{5/4} log p)`, larger than the required `o(p)`. Controlling individual modes is therefore not a substitute for the remaining adaptive high-spectrum cancellation in (5)/(13). Even `C_2/q -> 1/2` alone would not settle support: an abstract Wilson-compatible occupancy with half the generic inverse/sign orbits entirely empty and half entirely of multiplicity 2 has mean 1 and `C_2/q -> 1/2`, but support density `1/2`. This is a nonfactorial illustration, not a counterexample to the conjecture.

## 6. Wilson correlation and a deliberately randomized comparison

Wilson gives, for `0<=n<=q`,

\[
 f_n f_{q-n}=(-1)^{n+1}.                                  \tag{21}
\]

Write `r_o,r_e` for multiplicities from odd and even indices `1,...,q`. Reflection gives

\[
 r_o(a)=r_o(a^{-1}),\quad
 r_e(a)+{\bf1}_{a=1}=r_e(-a^{-1})+{\bf1}_{a=-1},
\]
\[
 \boxed{r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).}                  \tag{22}
\]

Outside at most four labels with `a^4=1`, the orbit `{a,-a,a^{-1},-a^{-1}}` has four distinct labels and cannot contain exactly one occupied label. Thus iid occupancies across distinct labels are impossible. Nevertheless a Poisson(1) **single-label** limit is compatible with (22): independent `U,V,C,D ~ Poisson(1/2)` give generic-orbit counts `(U+C,V+D,U+D,V+C)`, each Poisson(1), with the required equality and nontrivial shared components. This is a consistency model, not a factorial proof.

For contrast, partition the true word into consecutive blocks of lengths `<=H` and let `B_j` be each block's distinct values, `b_j=|B_j|`. Independently multiply each entire block by a new uniform field phase `U_j`. This **artificial** randomized word has, for every fixed target, independent block-hit indicators of success probabilities `b_j/q`. Its total within-block duplicate deficit satisfies

\[
 E=\sum_j(|I_j|-b_j)\le\sum_{d<H}c_d\le H(H-1)/2.       \tag{23}
\]

Couple the total visit count to the sum of the block indicators, use Le Cam and `|1-sum_j b_j/q|=E/q`, and obtain

\[
 d_{TV}(\mathcal L(\widetilde r(a)),\operatorname{Poisson}(1))
 \le\frac{2H+2E}{q}=O(H^2/q+H/q).                         \tag{24}
\]

The no-hit probability is exactly `prod_j(1-b_j/q)`. Moreover the randomized support concentrates around its mean since changing block `j` alters the union size by at most `b_j` and `sum b_j^2<=Hq`. Thus this model genuinely has Poisson support when `H=o(sqrt(q))`.

It is not the actual word. One common random phase gives the same support as the original word, and the vector of `J` block phases then has total-variation distance exactly `1-q^{1-J}` from `J` independent phases. Proving a much weaker comparison specifically for the void statistic is precisely the missing task; (24) does not supply it.

## 7. Finite checks

`python3 Submission/check_finite_field_renewal_478.py` verifies the integer and rational renewal identities, PGF updates, Wilson relations, local-memory bounds, gap-integrality bound, examples of mixed-character bounds, and exact independently rephased block expectations on small primes. It also prints numerical values; for example:

| `p` | `|A|/q` | `(q-|A|)/q` | `C_2/q` | local repeats at `L=round(q^(1/3))` |
|---:|---:|---:|---:|---:|
| 101 | 0.6400000 | 0.3600000 | 0.4700000 | 6 |
| 103 | 0.6862745 | 0.3137255 | 0.4019608 | 4 |
| 10007 | 0.6344193 | 0.3655807 | 0.4939037 | 22 |
| 100003 | 0.6324174 | 0.3675826 | 0.5024600 | 43 |
| 1000003 | 0.6322817 | 0.3677183 | 0.5001440 | 92 |

For `p=101` and `103`, the exact `d=2` counts are respectively `2` and `0`; their normalized sums of absolute gap discrepancies are `0.581800` and `0.613899`, both above `1/4`. These finite calculations check identities and illustrate the expected scale only; they do not prove any limiting law.
