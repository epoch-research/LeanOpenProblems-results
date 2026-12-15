# Causal self-averaging with arithmetic first-source pair masks

## Status

The bound `D=o(p)` for the actual factorials is **not proved** here.  The
main result is instead a finite, unconditional inequality for `D` in terms
of a *signed average of distinct-first-source correlations*.  The inequality
is accompanied by unconditional arithmetic bounds that remove large,
adaptively chosen ratio and product blocks from those correlations.  It is a
sufficient self-averaging criterion, not an equivalent rewriting of `D=o(p)`:
Section 6 gives a true-first-occurrence word with `D=O(1)` but a positive
linear residual correlation.  That word is not a factorial word and does not
satisfy full Costas.

In particular, the new estimates below control the entire pair block
`f_j f_l in {1,-1}` at every lag with error `O(p^(2/3))`, and control ratio
blocks `f_l/f_j in B` for any `|B|=o(p)` with a suitable growing time window.
These masks can involve all first-source labels and need not be concentrated
on a small set of multiplicative characters.  They are second-order blocks in
an inequality for the original `D`, not a claim that the corresponding part
of `D` is a separately bounded linear projection.  No independence assumption
is used.  No literature-wide novelty claim is made.  `Submission/Spec.lean`
was not modified.

## 1. Exact causal variables and the self-averaging inequality

Let `p` be an odd prime, `q=p-1`, `u=1-1/p`,

\[
 f_k=k!\pmod p\quad(1\le k\le q),\quad
 A_k=\{f_1,\ldots,f_k\},\quad s_k=|A_k|,\quad A_0=\varnothing,
\]
\[
 \epsilon_k={\bf1}_{f_k\notin A_{k-1}},\qquad
 \rho_k=1-\epsilon_k,\qquad w_k=u^{q-k}.
\]
Every label in `A_(k-1)` has exactly one first-source index `j<k`, so the
user's discrepancy is

\[
 D=\sum_{k=1}^q a_k,\qquad
 a_k=w_k Z_k,\qquad Z_k=\rho_k-\frac{s_{k-1}}p.             \tag{1}
\]
In particular `|a_k|<=1`.  The geometric identity
`w_j+p^(-1) sum_(k>j) w_k=1` also gives the useful check

\[
 D=W-s_q,\qquad W=\sum_{k=1}^q w_k=p(1-u^q).              \tag{2}
\]

A **mask** `M` is any subset of ordered pairs `(a,b)` of *distinct* elements
of `F_p^*`.  It may be chosen after the entire factorial word is known.  For
`1<=h<q`, set

\[
\begin{aligned}
 T_h(M)={}&\sum_{k=1}^{q-h}w_kw_{k+h}
 \sum_{\substack{j<k,\;\ell<k+h\\ j\ne\ell,\;(f_j,f_\ell)\in M}}
 \epsilon_j\epsilon_\ell
 \left({\bf1}_{f_j=f_k}-\frac1p\right)
 \left({\bf1}_{f_\ell=f_{k+h}}-\frac1p\right),\\
 \Lambda_H(M)={}&\frac2{H^2}\sum_{h=1}^{H-1}(H-h)T_h(M),\qquad
 2\le H\le q.
\end{aligned}                                                \tag{3}
\]
The two first-source indices are **ordered**, and `M^c` below is taken inside
the ordered distinct-label pairs.  Since two distinct first indices have
distinct labels, (3) partitions all off-diagonal source pairs exactly.

**Theorem 1 (finite causal self-averaging).** For every such mask and every
`2<=H<=q`, with `x_+=max(x,0)`,

\[
 \boxed{\displaystyle
 D^2\le(q+H-1)\left[
 \frac qH+\frac{H^2-1}{3H}+\frac{H-1}{H}
 +\bigl(\Lambda_H(M^c)\bigr)_++|\Lambda_H(M)|\right].}       \tag{4}
\]
This is a genuine inequality in the original causal variables, not a
factorial random model.  In particular, only the positive part of the **signed
lag aggregate** of the unremoved block matters; no estimate of every
individual lag is being assumed.

**Proof.** Extend `a_k` by zero outside `[1,q]`.  Averaging `H` shifts and
applying Cauchy to the `q+H-1` resulting window sums gives

\[
 H^2D^2\le(q+H-1)\left[
 H\sum_k a_k^2+
 2\sum_{h=1}^{H-1}(H-h)\sum_{k=1}^{q-h}a_ka_{k+h}\right]. \tag{5}
\]
Here `sum a_k^2<=q`.  Expanding `Z_k Z_(k+h)` by first sources, the
shared-source term is exactly

\[
 G_h=\sum_{k=1}^{q-h}w_kw_{k+h}\left[
 {\bf1}_{f_k=f_{k+h}}\rho_k
 -\frac{\rho_k+\nu_{k,h}}p+\frac{s_{k-1}}{p^2}\right],
 \qquad \nu_{k,h}={\bf1}_{f_{k+h}\in A_{k-1}}.              \tag{6}
\]
Thus `sum_k a_k a_(k+h)=G_h+T_h(M)+T_h(M^c)`.  The equality
`f_(k+h)=f_k` implies

\[
 P_h(k)=1,\qquad P_h(X)=\prod_{r=1}^{h}(X+r),              \tag{7}
\]
which has at most `h` roots.  The negative part of (6) has magnitude at most
`2`, and the last positive term contributes at most `1`; hence
`|G_h|<=h+1` for `h>=1`.  Finally

\[
 \frac2{H^2}\sum_{h=1}^{H-1}(H-h)(h+1)
 =\frac{H^2-1}{3H}+\frac{H-1}{H}.
\]
Insert this in (5), and majorize the remaining signed mask terms as in (4).
The use of `1/p`, including in the shared-source term, is exact.  □

## 2. A completely elementary inequality removing ratio and product blocks

For arbitrary, possibly adaptive sets `B,C subset F_p^*`, write
`K_B=|B|`, `K_C=|C|`, and define

\[
 M(B,C)=\{(a,b):a\ne b,\ b/a\in B\ \hbox{or}\ ab\in C\}.   \tag{8}
\]
The case of an empty set is allowed.  Define target counts

\[
 n_h(B)=\#\{1\le k\le q-h:P_h(k)\in B\},\quad
 N_h(C)=\#\{1\le k\le q-h:f_kf_{k+h}\in C\}.               \tag{9}
\]
The following estimates are uniform in `h`, `B`, and `C`:

\[
 n_h(B)\le hK_B,\qquad
 N_h(C)\le K_C+3(pK_C)^{2/3}.                              \tag{10}
\]
Consequently, writing `R_H(B,C)=Lambda_H(M(B,C)^c)`, the following completely
explicit finite inequality is unconditional:

\[
\boxed{\begin{aligned}
 D^2\le(q+H-1)\bigg[&\frac qH+\frac{H^2-1}{3H}+\frac{H-1}{H}
       +\bigl(R_H(B,C)\bigr)_+\\
 &+3K_B+\frac{H^2-1}{3H}K_B
       +4K_C+3(pK_C)^{2/3}\bigg].
\end{aligned}}                                               \tag{11}
\]
The terms involving an empty set are zero.  The last two lines are **proved
error bounds**, while `R_H(B,C)` is the still-uncontrolled correlation.  In
fact the proof gives the stronger one-sided statement without a positive part:
if `Err_H(B,C)` denotes everything in the brackets in (11) except `(R_H)_+`, then

\[
 \boxed{\displaystyle R_H(B,C)\ge
 \frac{D^2}{q+H-1}-\operatorname{Err}_H(B,C).}                \tag{11a}
\]
This lower bound is unconditional, even when the residual is negative.

**Proof of the mask bounds.** For a mask, expand the centered product into
four nonnegative pieces `U-V-W+Z`, with `V,W` divided by `p` and `Z` by
`p^2`.  For a fixed `k`, first-source labels in either past are distinct.
For the product condition `ab in C`, the positive double-hit piece `U` is at
most `1` and is zero unless `f_k f_(k+h) in C`; its total is at most
`N_h(C)`.  In either single-hit piece, fixing the hit label leaves at most
`K_C` possible labels for the other first source; summing over `k` and
including `1/p` gives at most `K_C` each.  The baseline has at most `qK_C`
source pairs per `k`, and its total is at most `K_C` after division by
`p^2`.  Therefore

\[
 |T_h(M_C^\times)|\le N_h(C)+3K_C,\quad
 M_C^\times=\{(a,b):a\ne b,\ ab\in C\}.                      \tag{12}
\]
Exactly the same argument for `b/a in B` gives

\[
 |T_h(M_B^/)|\le n_h(B)+3K_B,\quad
 M_B^/=\{(a,b):a\ne b,\ b/a\in B\}.                          \tag{13}
\]
For the union in (8), **each of the four nonnegative pieces** is bounded by
the sum of the corresponding pieces for the two masks.  This proves the
union bound needed below; it does not use the generally false assertion
`|T_h(M union N)|<=|T_h(M)|+|T_h(N)|`.

The first inequality in (10) is the degree bound on `P_h(X)-b`.  To prove
the second, put `g_h(k)=f_k f_(k+h)`.  If two positions distance `t` apart
have the same `g_h` value, then

\[
 P_t(k)P_t(k+h)=1,                                           \tag{14}
\]
a nonzero monic polynomial equation of degree `2t` in `k`.  For every fixed
`c in C`, order its occurrences in `g_h`.  For an integer `L>=1`, there are
at most `2t` consecutive equal-value gaps of length `t`; thus at most
`sum_(t<=L)2t=L(L+1)` short consecutive gaps altogether.  The total span of
long consecutive gaps is at most `pK_C`, so their number is at most
`pK_C/(L+1)`.  Including the first occurrence in each fiber gives

\[
 N_h(C)\le K_C+\frac{pK_C}{L+1}+L(L+1).                     \tag{15}
\]
If `K_C>0`, choose `L=floor((pK_C)^(1/3))`; the two last terms are at most
`3(pK_C)^(2/3)`.  If `K_C=0`, the count is zero.  This proves (10).
Combining (10)--(13), summing with the positive weights in (3), and using
`2 H^(-2) sum_(h<H)(H-h)h=(H^2-1)/(3H)` bounds the union-mask contribution.
Keeping the complementary term signed in (5) then proves (11a), which implies
(11) on replacing the residual by its positive part.  □

The smallest product block already has genuine arithmetic content.  Take
`C={1,-1}` and any `B`, put `K=|B|`, and choose

\[
 H=\max\{2,\lfloor\sqrt{p/(K+1)}\rfloor\}.                 \tag{16}
\]
Then `2<=H<=q`, and (11) implies the particularly simple bound

\[
 \boxed{\displaystyle
 |D|\le\sqrt{2p\,\bigl(R_H(B,\{1,-1\})\bigr)_+}
       +O\!\left(p^{5/6}+p^{3/4}(K+1)^{1/4}\right).}        \tag{17}
\]
Thus every adaptive ratio set `B=o(p)` and all inverse/negative-inverse
source pairs are removed with `o(p)` error.  A power-size example is
`K<=p^(1-delta)`, for which the error in (17) is
`O(p^(5/6)+p^(1-delta/4))`.  The unconditional signed form (11a) gives the
more precise normalized lower bound

\[
 \boxed{\displaystyle
 \frac{R_H(B,\{1,-1\})}{p}\ge
 \left(\frac Dp\right)^2
 -O\!\left(\sqrt{\frac{K+1}{p}}+p^{-1/3}\right).}           \tag{17a}
\]
In particular, if `K=o(p)` and `|D|>=delta p` along any prime sequence,
then the unremoved marked correlation is at least `(delta^2-o(1))p`.
This is an unconditional constraint on any possible failure of the target,
not a proof that such a failure occurs.

This mask is not a small set of source labels: for every `a in F_p^*` it
contains at least one pair `(a, +/-a^(-1))`.  Moreover Wilson gives
`f_j f_(q-j)=(-1)^(j+1)` whenever both indices are in range, so (17) includes
all such reflected first-source pairs with distinct indices.  For
`p=3 mod 4`, the quotients of the distinct-pair product-mask graph are
`F_p^*` minus `{1}`: before excluding the diagonal they are
`{+/-a^(-2):a in F_p^*}=F_p^*`.  Thus its definition is not a sparse quotient set.
The estimate applies to actual first sources without requiring all those
graph vertices to occur in the factorial word.

## 3. Full-lag Costas and a small-doubling improvement

The numerical order provides more than the collision degree bound.  With
`v_h(k)=f_k f_(k+h)` and all indices in range,

\[
 \frac{P_h(k+t)}{P_h(k)}=\frac{P_t(k+h)}{P_t(k)},\qquad
 \frac{v_h(k+t)}{v_h(k)}=P_t(k)P_t(k+h).                    \tag{18}
\]
For any nonzero `z`, the first quotient takes the value `z` at at most `t`
starts, and the second at at most `2t` starts.  For the first claim,
`P_t(X+h)-zP_t(X)` is a nonzero polynomial of degree at most `t`: its leading
coefficient is nonzero if `z!=1`; for `z=1`, the two nonempty proper interval
root sets cannot be invariant under the nonzero translation by `h` in the
prime-order additive group.  The second claim follows from its monic
polynomial of degree `2t`.  In particular, at `t=1`,

\[
 \frac{P_h(k+1)}{P_h(k)}=\frac{k+h+1}{k+1}
\]
is injective in `k`: this is the full-lag Costas relation for the ordered
multipliers, not just a multiplier-permutation hypothesis.

For a nonempty set `E`, put `Delta(E)=|E/E|`.  A short-block argument applied
to (18) gives the uniform, all-lag refinements

\[
 \boxed{\begin{aligned}
 n_h(B)&\le 4p^{2/3}\Delta(B)^{1/3},\\
 N_h(C)&\le 5p^{2/3}\Delta(C)^{1/3}.
 \end{aligned}}                                             \tag{19}
\]
Consequently the respective distinct-source blocks satisfy

\[
 |T_h(M_B^/)|\le3K_B+4p^{2/3}\Delta(B)^{1/3},\quad
 |T_h(M_C^\times)|\le3K_C+5p^{2/3}\Delta(C)^{1/3}.          \tag{20}
\]
These may be substituted in (4), or used for the union by bounding the four
nonnegative pieces as above.  For example, if `B` or `C` is a coset of a
subgroup of size `K`, then its quotient set has size `K`, and its block is
`O(K+p^(2/3)K^(1/3))` **for every h**, even for very large time windows.
It is `o(p)` whenever `K=o(p)`.

**Proof of (19).** Let a sequence of length at most `p` have at most `ct`
starts at which its lag-`t` quotient equals any given target; here `c=1` for
`P_h` and `c=2` for `v_h`.  Split it into `b<=ceil(p/L)` blocks of length
`L`, and let `m_i` be the number of hits in `E` in block `i`.  Since each
hit-pair quotient lies in `E/E`,

\[
 \sum_i\binom{m_i}{2}
 \le\Delta(E)\sum_{t=1}^{L-1}ct
 =\frac{c\Delta(E)L(L-1)}2.
\]
Writing `m=sum m_i` and using Cauchy,
`m^2/b-m<=c Delta(E)L(L-1)`, hence
`m<=b+sqrt(b c Delta(E)L(L-1))`.  Choose
`L=ceil((p/Delta(E))^(1/3))`.  Since `Delta(E)<=p-1`, one has `L<=p`,
`b<=2p/L`, and `L<=2(p/Delta(E))^(1/3)`.  It follows that
`m<=(2+2 sqrt(c))p^(2/3)Delta(E)^(1/3)`, proving (19).  □

## 4. Mixed-gap correlation hierarchy for a fixed large window

The elementary bound in (11) can be sharpened when one wants to average over
a prescribed larger window.  Put

\[
 \rho_h(a)=\#\{1\le k\le q-h:P_h(k)=a\},\quad
 V_T(a)=\sum_{h=1}^{T}\rho_h(a),\quad
 E_T=\sum_{a\ne0}V_T(a)^2.                                  \tag{21}
\]
For every `B` and `H`, Cauchy yields the exact finite estimate

\[
 \frac2{H^2}\sum_{h=1}^{H-1}(H-h)n_h(B)
 \le\frac2H\sqrt{K_B E_{H-1}}.                               \tag{22}
\]
The arithmetic mixed-gap estimate proved in
`Submission/MultidimensionalLargeSieve478.md`, Section 8.2, is

\[
 E_T\ll pT^2\log(2T)+p^{1/2}T^4.                            \tag{23}
\]
For completeness, its proof uses all actual gap polynomials: the curve
`P_d(X)=P_e(Y)` has at most `gcd(d,e)` geometric components.  Indeed, at a
place above `Y=infinity`, the identity forces `d v(X)=e v(Y)`, so each
component has `X`-degree at least `d/gcd(d,e)`; the sum of those degrees is
`d`.  The curve polynomial is squarefree, since it is monic in `X` and its
`Y`-derivative is the nonzero `-P_e'(Y)`.  Normalization, Hasse--Weil, and
Bezout for components not defined over `F_p` give at most
`p gcd(d,e)+O(max(d,e)^2 sqrt(p))` field points.
Summing over `d,e<=T` and using
`sum gcd(d,e)<<T^2 log(2T)` proves (23).  The degree dependence in the error
is retained, and `d,e<p`.

In (11), the factor `(H^2-1)K_B/(3H)` may therefore be replaced by the
smaller of itself and `(2/H)sqrt(K_B E_(H-1))`.  In particular, for
`H=floor(p^(1/4))`, `C={1,-1}`, and any adaptive `B` of size at most
`p^(1-delta)` (`0<delta<=1`),

\[
 |D|\ll p^{7/8}+p^{1-\delta/4}(\log p)^{1/4}
       +\sqrt{p\,\bigl(R_H(B,\{1,-1\})\bigr)_+}.             \tag{24}
\]
Unlike (17), this retains the same `p^(1/4)` window for every such set `B`.
The all-target energy (23) does **not** by itself bound the residual in (24):
that residual is marked by two actual first-source supports.

## 5. A uniform product-character estimate

There is a complementary structured-set bound.  For every nonprincipal
multiplicative character `chi`, valid lag `h`, index interval
`I subset [1,q-h]`, and real `theta`,

\[
 \boxed{\displaystyle
 \left|\sum_{k\in I}\chi(f_kf_{k+h})e^{2\pi i\theta k}\right|
 \le 5p^{7/8}.}                                              \tag{25}
\]
In particular, if `C` is a union of `r` cosets of one multiplicative
subgroup, then uniformly in `h`

\[
 N_h(C)\le K_C+5p^{7/8}\sqrt r,\qquad
 |T_h(M_C^\times)|\le4K_C+5p^{7/8}\sqrt r.                  \tag{26}
\]
The estimate may be better or worse than (15) or (19), so one can use the
minimum.  For one coset it gives an `O(K_C+p^(7/8))` block, uniformly even
when the coset is selected after seeing the factorial word.

**Proof of (25).** Extend the summand by zero outside its valid range and let
`M=floor(p^(1/4))`.  Average the shifts `0<=t<M`; translating an interval
by `t` costs at most `2t`, so the total boundary cost is at most `M(M-1)`.
By (18), Cauchy reduces the shifted second moment to

\[
 \sum_{x\in F_p}\left|\sum_{t=0}^{M-1}e^{2\pi i\theta t}
       \chi\!\left(P_t(x)P_t(x+h)\right)\right|^2.            \tag{27}
\]
For `t>s`, removing the common factors, the cross sum differs at no more
than `2s` zeros from the complete character sum of

\[
 Q_{s,t}(X)=P_{t-s}(X+s)P_{t-s}(X+s+h).
\]
Its two root sets are translates of the same nonempty proper interval in
`F_p`.  They cannot be equal under a nonzero translation, so `Q_(s,t)` has a
simple root.  It is therefore not an `ord(chi)`-th power, and Weil's
multiplicative-character bound is `(2(t-s)-1)sqrt(p)` for its complete sum.
After summing diagonal and cross terms, (27) is at most

\[
 Mp+\frac23 M(M^2-1)\sqrt p
       +\frac23 M(M-1)(M-2).
\]
Thus

\[
 |S_I|\le \frac p{\sqrt M}
  +\sqrt{\frac23}\,p^{3/4}\sqrt M
  +\sqrt{\frac23}\,p^{1/2}\sqrt M+M-1
  <5p^{7/8},
\]
since `p^(1/4)/2<=M<=p^(1/4)`.  This proves (25), with arbitrary real phase
and interval.

For (26), let the subgroup have index `m`.  The multiplicative Fourier
expansion of `1_C` is supported on `m` characters, and Parseval gives the
coefficient `l1` bound `sqrt(m K_C/q)=sqrt(r)`.  The principal contribution
is `K_C(q-h)/q<=K_C`; applying (25) at `theta=0` to the other characters
proves the count and then (12) gives the second inequality.  □

## 6. Why the residual criterion is not an equivalent restatement

We give a deterministic nonfactorial example.  Let `S=floor(W)`,
`R=q-S`, and, for sufficiently large `p` so that `R<=S`, define the word

\[
 x_i=i\quad(1\le i\le S),\qquad
 x_{S+i}=i\quad(1\le i\le R).                               \tag{28}
\]
Apply the **same** first-occurrence rule, weights, and `1/p` centering to
this word.  It has `S` distinct labels, hence `D=W-S in [0,1)`.  Every
repetition has gap exactly `S`, and its count `R` is at most `S`; hence all
the degree-style caps `c_h<=h` hold.  Nevertheless, for any
`H->infinity` with `H=o(p)`,

\[
 \frac{\Lambda_H(\text{all distinct source pairs})}{p}
 \longrightarrow I=0.06548605597072449\ldots>0.              \tag{29}
\]
Indeed, with `c=1-e^(-1)`, the weighted causal summand in (1) converges in
Riemann-sum sense to `-t e^(t-1)` on `[0,c]` and to
`(1-c)e^(t-1)` on `[c,1]`.  Its total variation is `O(1)`, so for all
`h<=H=o(p)` its lag-`h` autocorrelation divided by `p` has the same limit
as its square average.  The shared-source contribution is `O(1)` since
`h<S`.  Thus

\[
 I=\int_0^c t^2e^{2(t-1)}\,dt
   +(1-c)^2\int_c^1 e^{2(t-1)}\,dt>0.
\]
Also, for `C={1,-1}` and every `h<S`, within each block of (28) the equation
`x_k x_(k+h)=+/-1` is quadratic, while at most `h` pairs cross the block
boundary.  Hence `N_h(C)<=8+h` and, by the general four-piece argument,
`|Lambda_H(M_C^times)|=O(H+1)=o(p)`.  Consequently the **complement** in
(17), with `B=empty`, has `R_H/p->I`, despite `D=O(1)`.

This example also has good *unmarked* ratio energy.  For `H<=sqrt(p)`,
within either block the ratio `(i+h)/i` is injective as `i` varies, so the
within-block ratio histogram has maximum at most `2H` and total at most
`pH`.  There are at most `H(H+1)/2` boundary-crossing pairs.  Splitting the
histogram into those two parts yields

\[
 \sum_{a\ne0}\left(\sum_{h\le H}\#\{k:x_{k+h}/x_k=a\}\right)^2
 \le 6pH^2.                                                 \tag{30}
\]
The matching Cauchy lower bound is `(1-o(1))pH^2` when `H<=sqrt(p)` and
`p->infinity`.  Thus even true first hits, the collision-degree caps, and
near-optimal *unmarked* mixed ratio energy do not make the self-averaging
condition necessary.  This word fails the genuine factorial update and full
Costas; (28) is not a counterexample to Erdos 478.

## 7. Finite verification

Run

```sh
OPENBLAS_NUM_THREADS=1 python Submission/check_causal_self_averaging_478.py --large
```

The checker uses exact rational arithmetic for the original `D`, the
first-source diagonal, the four masked pieces, (4), the union treatment, and
all windows at odd primes `p<=43`.  It also checks the full-lag root caps and
short-block pair counts there, finite mixed-gap counts, and the product
character cross sums and coset Fourier normalization at selected primes up to
`257`.  Larger checks below use floating point and are only sanity checks.
For `H=floor(p^(1/4))`, the normalized full distinct-source average is:

| word | p | H | D/p | Lambda_H(all)/p |
|---|---:|---:|---:|---:|
| factorial | 1,009 | 5 | 0.0224238 | -0.00081176 |
| factorial | 10,007 | 10 | -0.00225377 | -0.00024630 |
| factorial | 100,003 | 17 | -0.00029231 | -0.00000214 |
| factorial | 1,000,003 | 31 | -0.00016073 | 0.00003904 |
| (28) | 100,003 | 17 | 0.00000768 | 0.06161967 |
| (28) | 1,000,003 | 31 | 0.00000027 | 0.06337072 |

For the synthetic word and `H=floor(sqrt(p))`, the checked ratio-energy
values `E_H/(pH^2)` are approximately `1.01117`, `1.00474`, and `1.00164`
for `p=1009,10007,100003`, respectively.  These experiments are not evidence
of a proof for arbitrary primes.  The unresolved task is to control the
positive part of the actual marked residual in (11), (17), or (24).
