# Causal first occurrences and the odd time spectrum for Erdős 478

## Status

The requested full discrepancy `D=o(p)` is **not proved or disproved** here.
In particular there is no claimed fixed-epsilon counterexample for the actual
factorials. The results below are unconditional reductions and power-saving
bounds for *parts* of the actual causal discrepancy. They do not assume an
iid model, conditional independence, or randomness of the factorials. No
literature-wide novelty claim is made. `Submission/Spec.lean` was not edited.

The main points are:

* Any `J` selected multiplicative character modes contribute at most
  `O(p^(7/8) sqrt(J) log(2J))`, even if selected after the entire word is
  known. This improves the number of removable common modes to
  `J=o(p^(1/4)/log^2 p)`.
* The actual first-occurrence update yields an exact even/odd **time**
  decomposition. Its odd part can be restricted to `p^(1/2+eta)` time
  frequencies with a power-saving error, and the same `J` multiplicative
  characters can simultaneously be removed. The remaining aggregate still
  contains almost all multiplicative characters and is not evaluated.
* The desired limit would force that remaining odd-time aggregate to be
  **positive and linear**, not `o(p)`. Its normalized real part would lie
  between `0.0458885+o(1)` and `0.1179962+o(1)`.
* An explicit nonfactorial word has the genuine first-occurrence update,
  exact Wilson reflection, all factorial-style collision bounds, and
  individually much stronger multiplicative-character/time-twist estimates.
  Nevertheless its discrepancy tends to `(1/4-1/e)p`. It fails the
  multiplier permutation and full Costas, and is not a counterexample for
  the factorials. It shows why the preceding properties alone cannot finish
  the argument.

## 1. Exact causal update and telescoping

Let `p` be an odd prime, `q=p-1`, `u=1-1/p`,

\[
 x_n=(n!)^{-1}\in\mathbb F_p^*,\quad
 A_n=\{x_1,\ldots,x_n\},\quad A_0=\varnothing,\quad
 \epsilon_j={\bf1}_{x_j\notin A_{j-1}},\quad
 w_k=u^{q-k}.
\]

Put `S=|A_q|=sum_j epsilon_j`, `W=sum_k w_k=p(1-u^q)`, and let `D`
be the weighted discrepancy in the question. Since each previously seen
label has exactly one first index,

\[
 \boxed{\quad
 D=\sum_{j<k}\epsilon_jw_k
       \left({\bf1}_{x_j=x_k}-{1\over p}\right).\quad}     \tag{1}
\]

Moreover

\[
 w_j+\frac1p\sum_{k>j}w_k=1,
 \qquad
 \boxed{\quad D=W-S.\quad}                                 \tag{2}
\]

Indeed, apply the identity to each `epsilon_j` after writing
`1_{x_k in A_(k-1)}=1-epsilon_k`. Thus `D=o(p)` is exactly equivalent to
`S/p -> 1-1/e`. Formula (1) uses the *true* causal first index; no
conditioning is involved.

For a fixed gap `d`, equality `x_j=x_(j+d)` implies

\[
 (j+1)\cdots(j+d)=1\pmod p,
\]

so its number `c_d` is at most `d` by the nonzero monic polynomial of degree
`d`. Padded windows of length `H` give

\[
 \sum_a r(a)^2\le{q+H-1\over H^2}
 \left(qH+{H^3-H\over3}\right)\ll p^{3/2},               \tag{3}
\]

where `r(a)=#{1<=n<=q:x_n=a}`; take `H` of order `sqrt(p)`.

## 2. Projection onto arbitrarily selected characters

Let `T` be any `J>=1` nonprincipal multiplicative characters, allowed to be
chosen using the entire factorial word. Let `B subset F_p^*` contain `K`
labels actually seen, and set

\[
 \mathcal F_{T,B}={1\over q}\sum_{\chi\in T}
 \sum_{\substack{j<k\\x_j\in B}}\epsilon_jw_k\chi(x_k/x_j).
\]

**Projection theorem.** Uniformly in all such `T,B`,

\[
 \boxed{\quad
 |\mathcal F_{T,B}|\ll\sqrt K\,\log(2J)
       \min\bigl(p^{3/8}\sqrt J,\ p^{3/4}\bigr).\quad}   \tag{4}
\]

In particular, for the full true source `B=F_p^*`,

\[
 \boxed{\quad |\mathcal F_{T,F_p^*}|
   \ll p^{7/8}\sqrt J\,\log(2J).\quad}                    \tag{5}
\]

Thus any `J=o(p^(1/4)/log^2 p)` modes contribute `o(p)`, and any
`J<=p^(1/4-delta)` contribute `O(p^(1-delta/2) log p)`. The same estimate
holds for the odd time contribution defined below and for its smoothed
version. The proof also applies to an arbitrary nested unit-growth support:
the inserted labels, not necessarily factorial values, are still distinct.
This generality is a reason (5) cannot control the full tail by itself.

**Proof.** We first recall a uniform factorial estimate: for every
nonprincipal `chi`, index interval `I`, and real `theta`,

\[
 \left|\sum_{n\in I}\chi(x_n)e^{2\pi i\theta n}\right|
 \ll p^{7/8}.                                              \tag{6}
\]

For completeness, replace `chi` by its conjugate to use `n!`. Average
`K_0` shifts of the interval sum. With
`P_j(X)=prod_(1<=v<=j)(X+v)`, Cauchy and a complete field sum give

\[
 K_0|S_I|\le
 \left(p\sum_{x\in F_p}\left|\sum_{j<K_0}
 e^{2\pi i\theta j}\chi(P_j(x))\right|^2\right)^{1/2}+O(K_0^2).
\]

For `u>v`, the correlation differs at at most `v` roots from the complete
character sum of `prod_(r=v+1)^u(X+r)`. The distinct roots and Weil's bound
make it `O((u-v)sqrt(p)+v)`. Hence
`|S_I| << K_0+p/sqrt(K_0)+p^(3/4)sqrt(K_0)`; choose
`K_0=floor(p^(1/4))`. Abel summation also gives (6) with the monotone weights
`w_k`. This is an all-prime deterministic estimate.

Set `M=2q`, `e_M(z)=exp(2 pi i z/M)`, and let `H(d)=1` for
`1<=d<=q-1` on `Z/M`, zero elsewhere. Then `H(k-j)=1_(j<k)` for the
index range, and its normalized time Fourier coefficients satisfy
`|Hhat(t)| << 1/(1+dist(t,0))`. Put

\[
 A_{\chi,B}(t)=\sum_{j:x_j\in B}\epsilon_j
       \overline{\chi(x_j)}e_M(-tj),\qquad
 G_\chi(t)=\sum_k w_k\chi(x_k)e_M(tk).
\]

The selected first labels are distinct. Orthogonality in characters and in
all `M` time frequencies gives, for `E(t)=sum_(chi in T)|A_(chi,B)(t)|^2`,

\[
 E(t)\le qK,\qquad \sum_t E(t)=MKJ.                        \tag{7}
\]

Splitting at `dist(t,0)=J` and using Cauchy on the tail yields

\[
 \sum_t|\widehat H(t)|\sqrt{E(t)}
 \ll\sqrt{qK}\log(2J).                                    \tag{8}
\]

By (6), `|G_chi(t)| << p^(7/8)`. Independently, character orthogonality
and (3) imply

\[
 \sum_{\chi\in T}|G_\chi(t)|^2
 \le q\sum_a\left|\sum_{k:x_k=a}w_ke_M(tk)\right|^2
 \le q\sum_a r(a)^2\ll p^{5/2}.                            \tag{9}
\]

Combining the time Fourier expansion, (8), and the better of the two
bounds on the `G`-vector proves (4). The Fourier coefficients of the odd
sign kernel, and those multiplied by the smoothing multipliers in section 3,
satisfy the same `1/(1+dist(t,0))` bound. This proves the additional odd
and smoothed versions. No independence between `T`, `B`, the source labels,
or the factorials is assumed. □

### Sparse-source control over the *entire* spectrum

There is a stronger direct first-occurrence bound. Restrict (1) to sources in
`B` and call the resulting sum `D_B`. Order the occurrences in each of the
`K` selected fibers. The total span of their consecutive gaps is at most
`K(q-1)`, and the number of consecutive gaps of a given length `d` is at
most `c_d<=d`. Thus, for every integer `H>=1`,

\[
 \sum_{a\in B}(r(a)-1)_+
 \le {K(q-1)\over H}+{H^2-1\over6},\qquad
 \boxed{\quad |D_B|\ll(pK)^{2/3}+K.\quad}                  \tag{10}
\]

For example `K<=p^(1/2-delta)` implies `D_B=O(p^(1-2delta/3))`.
There is also an exact labelwise form: with
`R_w(a)=sum_(k:x_k=a) w_k`, geometric telescoping for each first source gives

\[
 \boxed{\quad D_B=\sum_{a\in B\cap A_q}(R_w(a)-1).\quad}  \tag{10a}
\]

A source contributes at least `-(1-w_1)`, and if `r(a)>=3` it contributes
strictly positively because `3w_1>3/e>1`. Thus a linear negative
contribution needs linearly many singleton or doubleton source labels; a
linear positive contribution needs at least `Omega(sqrt p)` sources by
(10). These statements concern the true update, but they do not control the
macroscopic bulk of sources.

The grouping in (10a) also makes signed source cancellation unavoidable if
the desired limit holds. Let `r_1` be the number of singleton fibers, and
let `N_fib=sum_(a in A_q)(1-R_w(a))_+`. Since `q>=2S-r_1`,
`r_1>=2S-q`. The singleton weights are bounded above by the largest `r_1`
weights, so

\[
 N_{\rm fib}\ge r_1-p(1-u^{r_1}).                         \tag{10b}
\]

If `D=o(p)` then `S/p->c=1-1/e`, so `r_1/p>=1-2/e+o(1)` and the
right side of (10b) is at least `0.0320295076p+o(p)`. Equation (10a) with
`B=F_p^*` shows that the positive part is just as large up to `o(p)`.
Therefore

\[
 \sum_{a\in A_q}|R_w(a)-1|\ge0.0640590153p+o(p).          \tag{10c}
\]

This is a universal conditional obstruction to replacing the true source
sum by absolute values; it is not a proof of `D=o(p)`.

## 3. Exact odd-time split and a power-saving time cutoff

Define `F=sum_j epsilon_j w_j`, and

\[
 \mathcal O={1\over2}\sum_{j,k}\epsilon_jw_k
 \left({\bf1}_{x_j=x_k}-{1\over q}\right)\operatorname{sgn}(k-j).
\]

Since `1_(j<k)=(1-1_(j=k)+sgn(k-j))/2` and every `x_k` has one first
source, (1) becomes

\[
 \boxed{\quad
 D={1\over2}\left[W\left(1-{S\over q}\right)
             -\left(1-{1\over q}\right)F\right]+\mathcal O+R,
 \quad R={1\over pq}\sum_{j<k}\epsilon_jw_k,\quad 0\le R<1.\quad}
                                                            \tag{11}
\]

Define the odd periodic sign function `s` on `Z/M` by
`s(d)=1` for `1<=d<=q-1`, `s(d)=-1` for `q+1<=d<=2q-1`,
and `s(0)=s(q)=0`. Its normalized Fourier coefficients vanish at every
even frequency, while for odd `t` with `|t|<q`,

\[
 \widehat s(t)=-{i\over q}\cot\!\left({\pi t\over2q}\right).  \tag{12}
\]

Consequently, with `A_chi=A_(chi,F_p^*)`,

\[
 \boxed{\quad
 \mathcal O={1\over2q}\sum_{\substack{|t|<q\\t\ {\rm odd}}}
 \widehat s(t)\sum_{\chi\ne1}A_\chi(t)G_\chi(t).\quad}     \tag{13}
\]

The hard quantity is the collective sum in (13), not any one summand.

### Positive Jackson smoothing

Fix an integer `r>=1`, a degree `1<=K<q`, and put `H=floor(K/r)+1`.
On `Z/M` let

\[
 D_H(d)=\sum_{a=0}^{H-1}e_M(ad),\quad
 Z_r={1\over M}\sum_d|D_H(d)|^{2r},\quad
 J_r(d)={|D_H(d)|^{2r}\over Z_r},\quad
 \kappa_{r,K}(t)=\widehat J_r(t).
\]

The kernel is nonnegative, even, and has mean 1. Its Fourier coefficients
are real, between 0 and 1, vanish when `dist(t,0)>K`, and satisfy
`kappa(0)=1`. For `r=1` this is ordinary Fejer smoothing. Let
`O_(K,r,T^c)` denote the right side of (13) with the additional factor
`kappa_(r,K)(t)` and with the characters in `T` removed.

**Causal cutoff theorem.** For `2<=L<=q/2`,

\[
 \boxed{\quad
 |\mathcal O-\mathcal O_{K,r,\varnothing^c}|
 \le {L(L-1)\over2}+5(L-1)
 +{4r\over(2r-1)2^{2r}}\,p
      \left({2q\over H(L-1)}\right)^{2r-1}.\quad}          \tag{14}
\]

For any `T` of `J>=1` nonprincipal characters, the additional deletion
cost is `O(p^(7/8) sqrt(J) log(2J))`.

**Proof.** Let `s_K=s*J_r/M`. It is odd and satisfies `s_K(0)=s_K(q)=0`,
`|s_K|<=1`. Put `a=2r-1`. Since `r(H-1)<=K<q`, there is no wrap in
the expansion of `|D_H|^(2r)`, and Cauchy on its `H^r` coefficient
representations gives `Z_r>=H^a/r`. Also
`|D_H(d)|<=M/(2 dist(d,0))` for `d!=0`. Thus the normalized kernel tail at
distance at least `L` is at most

\[
 {2r\over(2r-1)2^{2r}}\left({M\over H(L-1)}\right)^a.
\]

Away from distance `L` of `0` and `q`, `s` is constant across shifts of
size below `L`, so `|s-s_K|` is at most twice this tail. The total absolute
mass of the two nonnegative pieces `1_(x_j=x_k)` and `1/q` against
`epsilon_j w_k` is at most `2p`; the factor `1/2` in `O` gives the last
term of (14).

For `0<|k-j|<L`, collision mass is at most `sum_(d<L)c_d<=L(L-1)/2`.
For `q-|k-j|<L`, a collision has `k>j` because `j` is the first source,
and there are at most `L-1` possible endpoints `k`, each with one source.
The baseline mass on both boundary regions is at most `4(L-1)`. At `j=k`
the two odd kernels vanish. Since `|s-s_K|<=2`, this proves the boundary
part of (14). The character deletion follows from section 2. □

Take `K=floor(p^(1/2+eta))`, `0<eta<1/2`, and

\[
 L=\left\lfloor p^{1/2-((2r-1)/(2r+1))\eta}\right\rfloor.
\]

Then

\[
 \boxed{\quad
 \mathcal O=\mathcal O_{K,r,T^c}
 +O_{r,\eta}\!\left(p^{1-\frac{2(2r-1)}{2r+1}\eta}
       +p^{7/8}\sqrt J\log(2J)\right).\quad}                \tag{15}
\]

Thus both restrictions have a power-saving error if, for instance,
`J<=p^(1/4-delta)`. With fixed `r`, any time cutoff `K/sqrt(p)->infinity`
and `K<q` yields an `o(p)` time truncation by a suitable `L`. Increasing
fixed `r` makes the power saving in (15) arbitrarily close to `2 eta`.
The cutoff does **not** prove the remaining aggregate is small or has the
required leading value.

## 4. The odd bulk cannot simply be discarded

If `tau_i` is the first occurrence time of the `i`th new label, then
`i<=tau_i<=q-S+i`. Since `w_j` increases,

\[
 p u^{q-S}(1-u^S)\le F\le p(1-u^S).                       \tag{16}
\]

Let `c=1-1/e`. If `D=o(p)`, then `S/p->c`, and (11), (16) imply

\[
 \boxed{\quad
 0.0458885142\,p+o(p)\le\mathcal O
                   \le0.1179961184\,p+o(p).\quad}         \tag{17}
\]

The exact endpoint constants are respectively
`(e^(-1/e)-1/e-c/e)/2` and `(1-e^(-c)-c/e)/2`. By (15) these bounds
also hold for the real part of `O_(K,r,T^c)` when its two errors are `o(p)`;
the imaginary part is then `o(p)`. If `T` is closed under conjugation, the
truncated aggregate itself is real.

More generally the bounds in (16) and the exact split yield, uniformly for
`y=S/p in [0,1]`,

\[
 {\mathcal O\over p}\ge
 g(y)+o(1),\qquad
 g(y)={1-2/e+e^{y-1}-(1+1/e)y\over2}.                     \tag{18}
\]

`g` is strictly decreasing and has its unique zero at
`y_*=0.7796709975...`. Consequently, an estimate `O_(K,r,T^c)=o(p)`
with `o(p)` truncation/deletion errors would **force**
`D/p<=-0.1475504387+o(1)`, the opposite of the requested estimate.
That premise is **not proved**. The viable target is a precise linear
asymptotic for the odd bulk that cancels the explicit even term in (11),
not a claim that the odd bulk vanishes.

There is also a universal obstruction to absolute-value estimates. For any
word, not just factorials, define

\[
 L_{\rm abs}=\sum_{k=2}^q w_k
 \left|{\bf1}_{x_k\in A_{k-1}}-{ |A_{k-1}|\over p}\right|.
\]

For fixed `S`, (2) is independent of order and the negative part is
`(1/p) sum_(i=1)^S (i-1)w_(tau_i)`. Since `tau_i>=i`, the absolute sum is
minimized by making all `S` labels new first. If `S/p->y`, this gives

\[
 {L_{\rm abs}\over p}\ge
 {1\over e}+(1-y)(1-2e^{y-1})+o(1).
\]

The minimum over `0<=y<=1` is `0.2231124431...`, attained at
`y e^y=e/2`. If `D=o(p)`, the sharper bound is
`L_abs/p >= (2/e)(1-e^(-1/e))+o(1)=0.2264661223+o(1)`, so each of its
positive and negative parts is at least `0.1132330611p+o(p)`. Thus the
conjecture requires substantial **signed** cancellation.

## 5. A self-dual true-first-occurrence obstruction

The following example is deterministic and explicitly **not** the factorial
sequence. It is stronger than an arbitrary adaptive-set counterexample:
the sets are the actual first-occurrence supports of this word.

Let `p=1 mod 4`, `p>125`, `q=p-1`, `t=q/2` (even), and choose
`i in F_p` with `i^2=-1`. Define

\[
 y_0=1,\quad y_q=-1,\quad y_t=i,\quad
 y_n=n,\qquad y_{q-n}={(-1)^{n+1}\over n}\quad(1\le n<t).  \tag{19}
\]

Use the same first-occurrence rule, weights, and discrepancy as before.
The following are all rigorous.

1. `y_0=y_1=1`, `y_q=-1`, and
   `y_n y_(q-n)=(-1)^(n+1)` for every `n`: exact Wilson reflection.
2. Every fixed gap has at most `d` equal pairs. In fact it has at most six,
   and the gaps `1,...,5` have none for `p>125`.
3. Uniformly over nonprincipal `chi`, all intervals, and all real `theta`,
   \[
   \left|\sum_{n\in I}\chi(y_n)e^{2\pi i\theta n}\right|
      \ll\sqrt p\log p.                                   \tag{20}
   \]
4. Nevertheless, as `p->infinity` through `p=1 mod 4`,
   \[
   |\{y_1,\ldots,y_q\}|={3p\over4}+O(\sqrt p\log^2p),\quad
   D_y=\left({1\over4}-{1\over e}\right)p
       +O(\sqrt p\log^2p).                                \tag{21}
   \]
   Hence `D_y/p -> -0.1178794411...`, not zero.
5. Its distinct consecutive multipliers number
   `3p/4+O(sqrt(p) log^2 p)`, so it fails the actual multiplier
   permutation, and consequently also fails the full modular Costas property.

**Proof.** Wilson is immediate. Let `I={1,...,t-1}` and
`J_0={(-1)^(n+1)/n:n in I}`. Both sets have size `t-1`: an equality across
the two parities in `J_0` would require `n+m=p`, impossible for `n,m<t`.
The end value `-1` occurs nowhere else.

For a collision with one index in each half, write the indices as
`t-a,t+b`, with `a,b>=1`, and put `m=t-b`. At each fixed `d=a+b`, the
sum of the two half-indices is fixed; in each parity class of `m` the
collision equation is a quadratic. There are at most four such pairs,
plus at most two involving the midpoint. For `d<=5`, multiplying by four
shows a cross-half collision would require
`p | (2a+1)(2b+1)-4(-1)^(b+1)`, and a midpoint collision would require
`p | (2d+1)^2+4`. These are nonzero integers of size at most 125. Thus
there are no collisions at those gaps for `p>125`, and at larger gaps the
upper bound six is at most `d`.

In the first half, the character summand is `chi(n)`; in the second it is
`chi((-1)^(n+1)) conjugate(chi(n))` after reflecting time. The parity factor
is either constant or `(-1)^n`. Completion of an interval with an arbitrary
real linear phase and the Gauss sum bound gives (20); the midpoint and
endpoint cost `O(1)`.

For arithmetic progressions `A,B` in `F_p`, complete the inverse equation
`ab=1` and use the Kloosterman bound to obtain

\[
 \#\{a\in A:a^{-1}\in B\}
 ={ |A||B|\over p}+O(\sqrt p\log^2p),                     \tag{22}
\]

uniformly in both progressions. Splitting `I` by parity and applying (22)
with `B=I` or `B=-I` shows
`|I intersect J_0|=(t-1)^2/p+O(sqrt(p) log^2 p)`. The midpoint and endpoint
change the support by at most two, proving the first assertion in (21);
the second follows from (2).

Finally, for `2<=n<t`, the multiplier is
`y_n/y_(n-1)=1+1/(n-1)`. Reflection pairs all multipliers with their
negatives. If `B={1+1/m:1<=m<=t-2}`, then all multipliers lie in
`B union (-B)` apart from at most four. An intersection equality is
`(2m+1)(2n+1)=1`; (22) gives
`|B intersect (-B)|=(t-2)^2/p+O(sqrt(p) log^2 p)`, proving item 5.
Full Costas plus the nonzero Wilson reflection would force the multipliers
to be distinct: a repeated multiplier and its reflected pair would give
two zero differences at the same lag. □

The odd bulk of this example is also computable. Uniformity of (22) for
prefixes and Abel summation give

\[
 {F_y\over p}\to {1+e^{-1/2}\over2}-{1\over e},\qquad
 {\mathcal O_y\over p}\to
 {3\over8}+{e^{-1/2}\over4}-{11\over8e}
 =0.0207984333\ldots.                                     \tag{23}
\]

Because (20) is stronger than (6), the proof of (5) gives for this model
`|F_(T,F_p^*)| << sqrt(pJ) log p log(2J)`. Thus even after deleting any
`J=o(p/log^4 p)` characters chosen after seeing the word, its omitted
multiplicative-character tail still equals
`(1/4-1/e)p+o(p)`. After the causal time cutoff the omitted odd block still
has the linear value in (23). This does not disprove a statement using the
actual ordered factorial multipliers or the full Costas structure.

## 6. A stronger cyclic obstruction retaining the multiplier permutation

There is a complementary obstruction with **all multipliers distinct**. It
is an unconditional infinite family on abstract cyclic groups; embedding it
in prime fields requires a prime-pair condition whose infinitude is unknown.
It fails full Costas explicitly. The finite sign selection below is a
counting proof of existence of deterministic words; it is not an iid or
conditioning assumption about factorials.

Let `s>=7` be any prime, `t=s-1`, `q=2t`, and `P=q+1=2s-1`. Work in
`Z/q`, with its element `t` playing the role of `-1`. Choose a primitive
root `h` modulo `s` and put `z_n=log_h(n) in Z/t` for `1<=n<=t`. Select
bits `b_z`, with `b_0=0`, and define

\[
 b_n^{\rm word}=z_n+t b_{z_n}\quad(1\le n\le t),\qquad
 b_0^{\rm word}=0,\quad b_q^{\rm word}=t,\quad
 b_{q-n}^{\rm word}=(n+1)t-b_n^{\rm word}\quad(1\le n<t).
                                                            \tag{24}
\]

This satisfies exact Wilson reflection, including the midpoint because
`z_t=t/2`. The differences at `1<=n<=t`, reduced modulo `t`, consist of
`0` followed by

\[
 \log_h\!\left({n\over n-1}\right)\quad(2\le n\le t),
\]

which run through every nonzero residue modulo `t`. Reflection supplies
the other member of each pair `{v,v+t}`, so the **full multiplier sequence
is a permutation** of `Z/q`.

The first half and the reflected second half are each injective even
modulo `t`. A cross-half collision at fixed gap `d` corresponds to
`n+m=q-d` and `nm=1 mod s`; a quadratic has at most two roots. The final
value `t` occurs nowhere earlier, because `b_0=0`; for `d=1` the only
cross-half candidate has product `2`, not `1`. Thus every gap has at most
`min(d,2)` collisions.

For each generic pair `{z,-z}` in `Z/t` (excluding `0,t/2`), the two
reflected labels are new in numbers 0, 1, or 2. If the two indices
corresponding to `z,-z` have different parities, exactly one is new for
either choice of `b_z xor b_(-z)`. If their parities agree, this xor can
make either both new or neither new. Choose the xor to make both new for
half of the equal-parity pairs, rounded arbitrarily, and neither new for the
rest. One free common sign remains per pair. The first half contains `t`
labels, the generic reflected part contributes `(t-2)/2+O(1)` new labels,
and the final value contributes one. Hence, **independently of the remaining
sign choices**,

\[
 S={3q\over4}+O(1),\qquad
 D=\left({1\over4}-{1\over e}\right)P+O(1),                 \tag{25}
\]

where the weights use `u=1-1/P`. This is the genuine first-occurrence
discrepancy of the constructed word.

The remaining signs can be selected so that **all** nonprincipal group
characters, all time intervals, and all real linear phases satisfy

\[
 \left|\sum_{n\in I}\chi(b_n^{\rm word})e^{2\pi i\theta n}\right|
 \ll \sqrt P\log P.                                        \tag{26}
\]

Here characters are applied additively, i.e. `chi(z)=exp(2 pi i a z/q)`.
For an even `a`, (24) on the first half is a nonprincipal multiplicative
character of `F_s` evaluated at `n`; Gauss sums and interval completion give
`O(sqrt P log P)`. For odd `a`, after the xor choices each free pair sign
contributes a complex coefficient of modulus at most two. There are only
`O(P^6)` tests consisting of a character, an interval, and a `P^-3` net of
phases. For any fixed test, the elementary identity

\[
 \sum_{\boldsymbol\sigma\in\{\pm1\}^m}
 e^{\lambda\sum_j\sigma_j a_j}
 =2^m\prod_j\cosh(\lambda a_j)
 \le 2^m e^{\lambda^2\sum_j a_j^2/2}
\]

bounds the number of sign vectors violating a sufficiently large multiple of
`sqrt(P log P)` by less than `2^m/P^7`, separately for real and imaginary
parts. A union bound over the finite list leaves a deterministic sign
vector. The net error is `O(1)`, and Wilson reflection transfers the bound
to the second half. This proves (26) without postulating any stochastic
property of the factorials.

Full Costas nevertheless fails, already at lag one. Write `v_n` for the
multiplier exponents. For `2<=n<=t-1`, the reduction of `v_(n+1)-v_n`
modulo `t` is

\[
 \log_h(1-n^{-2}).
\]

If `n^2+m^2=1 mod s` with `n,m notin {0,+1,-1}`, then the four lag-one
differences at starts `n`, `s-n`, `q-m`, and `q-(s-m)` have the same
reduction modulo `t`, but only two possible lifts modulo `q`. Hence two
coincide. Here `chi_s` denotes the quadratic character of `F_s`. The
conic has `s-chi_s(-1)-4` such ordered points, yielding at least
`(s-chi_s(-1)-4)/2` duplicate lag-one differences. The signs cannot
repair this.

As `s` ranges over primes this supplies an infinite abstract cyclic family
with true first occurrence, exact Wilson, every factorial-style gap cap,
multiplier permutation, the much stronger (26), and the wrong limit (25).
If `P=2s-1` is prime, (24) embeds in `F_P^*` via a primitive root; several
small instances exist, but **infinitely many such prime pairs are not
established**. Thus the infinite-family obstruction is not claimed to be a
prime-field counterexample. It also does not satisfy the full Costas
constraint required of the actual factorials.

## 7. Checks and remaining target

`python3 Submission/check_causal_spectral_478.py` numerically checks the
exact discrepancy, character normalizations, cotangent sign, first-source
orthogonality, Fejer and higher Jackson cutoffs, sparse-source packing, and
several instances of the reflected model. The separate
`python3 Submission/check_causal_terrace_model_478.py` checks finite
instances of (24), including the multiplier permutation, collision bounds,
and the claimed lag-one Costas failure. Its fixed hash signs are numerical
examples, not the sign-vector existence proof. Separate exhaustive checks
on all three-symbol words satisfying `c_d<=d` verified (11)--(14) for 60,
294, and 894 words of lengths `q=4,6,8`, respectively, across the admissible
small smoothing parameters. For the cyclic construction, every one of the
32, 512, and 2048 sign choices at `s=7,11,13` obeyed the multiplier,
collision, Wilson, and lag-one-defect claims. For the actual factorials the
first script finds, for example:

| `p` | `S` | `D/p` | `O/p` |
|---:|---:|---:|---:|
| 1009 | 615 | 0.022423784 | 0.073944118 |
| 10007 | 6348 | -0.002253774 | 0.066466126 |
| 100003 | 63243 | -0.000292308 | 0.067717251 |
| 1000003 | 632283 | -0.000160728 | 0.067651729 |

These are finite sanity checks, not asymptotic evidence sufficient for a
proof. An extra check at `p=1000033` gives `S_y/p=0.749962251` and
`D_y/p=-0.117841876` for the nonfactorial model.

Equations (11) and (15) reduce the remaining actual-factorial problem to
proving, for some admissible cutoff and deleted family,

\[
 \mathcal O_{K,r,T^c}=
 {1\over2}\left[\left(1-{1\over q}\right)F
                -W\left(1-{S\over q}\right)\right]+o(p).
\]

No such evaluation, fixed-epsilon contradiction, or full discrepancy
power-saving is established here. The explicit model shows that obtaining
it requires more than the true first-occurrence rule, Wilson, the fixed-gap
root cap, and individually strong character sums; actual ordered
multipliers/full Costas or comparably strong arithmetic must enter.
