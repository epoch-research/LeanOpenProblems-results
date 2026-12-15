# Multidimensional large-sieve and transfer-operator tests for factorial collisions

## Outcome and scope

No power saving over `C2 = O(p^(3/2))` for the **full actual factorial
collision count** is proved here. In particular, neither `C2 = O(p)` nor
the support-density assertion of Erdős 478 is proved or disproved. The
results below identify a marked spectral estimate that would suffice,
prove a substantial exact cancellation in one of its four parity blocks,
and calculate the precise loss in several dense large-sieve, transfer,
Weil, and hyper-Kloosterman approaches. They use the genuine numerical
order `1,2,...,p-1` where explicitly stated. They do not imply that all
possible uses of full Costas structure are impossible.

The main actual-factorial results are:

* **New fourth-trace bound.** Section 8 proves unconditionally
  `||T||_op <= ||T||_{S4} << p^(5/3)`, improving the Frobenius exponent
  `7/4` by `1/12`. The proof uses a low-degree curve-component count,
  a factorial product-energy estimate `I2 << p^(19/6)`, and an exact
  centered trace formula. This is still above `p^(3/2)` and therefore
  does **not** improve the known exponent for `C2`.
* For every prime gap `ell<p`, the curve
  `(P_ell(X)-P_ell(Y))/(X-Y)=0` is geometrically irreducible. Consequently,
  the submatrix of columns at prime gaps `ell<=p^(1/6)` has all singular
  values `(1+o(1))q`; it contains `asymp p^(1/6)/log p` columns. This is
  an actual-factorial restricted-block theorem, not a full-matrix bound
  at that scale. Section 8 also bounds all short-gap columns and long-gap
  tails, and gives an explicit histogram relaxation saturating the new
  full-matrix `p^(5/3)` estimate from its aggregate inputs.
* The character-by-gap matrix `T` below satisfies the *exact* identity
  `C2-(q-1)/2 = (1/q) 1* T 1`. A bound `||T|| = O(q)` would imply
  `C2 = O(q)`; `||T|| = O(q^(3/2-delta))` would give a power saving. The
  marked, directional estimate is weaker than either operator-norm claim.
* The odd-character/odd-gap block satisfies `T[chi,d] = -chi(d!)` and has
  operator norm `O(q^(5/6))`; its contribution to the marked bilinear form
  is `O(q^(2/3))`. The other three parity blocks remain uncontrolled at
  the required scale.
* For the full-field multiplier word `v_x=log_g x`, the two-point
  Costas/Jacobi matrices have entrywise square-root cancellation but dense
  singular spectrum `1,...,1,1/q`. Every product of at most `q-2` of
  their nonprincipal compressions still has operator norm **exactly 1**.
  Weighted sums have an essentially exact additive-Fourier norm. Moreover,
  all their unmarked joint spectra are invariant under *any* relabeling of
  the multiplier permutation. Sparse coordinate blocks do mix, but this
  does not control the full marked factorial observable.
* In an exact rank-`d` hyper-Kloosterman expansion, bounding the inner
  sums separately is weaker even than the elementary degree bound. The
  missing cancellation is a correlated, target-specific outer sum.

A new explicit cyclic countermodel in Section 6 simultaneously has
multiplier permutation, Wilson reflection, all singleton bounds
`c_d <= d`, strong untwisted nonprincipal character cancellation, and
`C2 asy m^(3/2)`. It also has the exact odd/odd cancellation and optimal
all-target gap energy `sum_(d,u) rho_d(u)^2 = O(m^2)`; its full gap
matrix has bounded stable rank. It is *not* a counterexample for actual
factorials or for full Costas: it fails lag
one and some nonzero-target degree bounds. The infinite family is over
abstract cyclic groups; infinitely many of its group orders are not known
here to be one less than a prime. No literature-wide novelty claim is made.
`Submission/Spec.lean` was not edited.

Throughout, `p` is an odd prime, `q=p-1`, `G=F_p^*`,
`f_n=n! mod p` for `0<=n<=q`, and `g` is a primitive root. For `a in G`,

\[
 r(a)=\#\{1\le n\le q:f_n=a\},\quad
 C_j=\sum_a\binom{r(a)}j,\quad
 S_\chi=\sum_{n=1}^q\chi(f_n).
\]

Then `C1=q` and, with the principal character excluded,

\[
 \sum_{\chi\ne1}|S_\chi|^2=2q C_2.                         \tag{1}
\]

The known bound, including the explicit sine-window constant proved in
`Submission/DiscreteLogFourier478.md`, is

\[
 C_2\le {\pi\over4\sqrt2}q^{3/2}+O(q).                    \tag{2}
\]

`C2=O(q)` would yield a positive-proportion factorial image by Cauchy,
but it would not determine its density or higher moments; see Section 7.

## 1. The marked factorial gap matrix

For `1<=d<q` put

\[
 P_d(X)=\prod_{j=1}^d(X+j),\qquad
 \rho_d(a)=\#\{1\le n\le q-d:P_d(n)=a\},\qquad c_d=\rho_d(1).
\]

Thus `C2=sum_d c_d`. Let the rows of the `(q-1) by (q-1)` matrix `T`
be indexed by nonprincipal multiplicative characters and its columns by
`d=1,...,q-1`, with

\[
 T_{\chi,d}=\sum_{n=1}^{q-d}\chi(P_d(n)).                  \tag{3}
\]

Orthogonality on `G`, with the principal term included separately, gives

\[
 c_d-{q-d\over q}={1\over q}\sum_{\chi\ne1}T_{\chi,d},\qquad
 \boxed{\quad C_2-{q-1\over2}={1\over q}{\bf1}^*T{\bf1}.\quad} \tag{4}
\]

Consequently

\[
 \left|C_2-{q-1\over2}\right|
 \le {q-1\over q}\,\|T\|_{\rm op}.                       \tag{5}
\]

The bilinear form in (4) is real even though `T` is complex. In exact
Fourier terms,

\[
 \sum_{\chi\ne1}|S_\chi|^2
 =q(q-1)+2{\bf1}^*T{\bf1}.                               \tag{6}
\]

Thus, for `0<delta<=1/2`, a genuinely new bound
`||T|| = O(q^(3/2-delta))` would beat (2), and `||T|| = O(q)` would give
`C2=O(q)`. The Poisson *second factorial moment* prediction is equivalent
to the more directional condition `1* T 1 = o(q^2)`; it does not require
an operator norm bound.

A useful calibration is that `||T||=o(q)` is impossible. Parseval gives

\[
 \|T\|_F^2
 =q\sum_{d=1}^{q-1}\sum_{a\in G}\rho_d(a)^2
   -\sum_{d=1}^{q-1}(q-d)^2.                               \tag{7}
\]

Since the `rho_d(a)` are nonnegative integers,
`sum_a rho_d(a)^2 >= sum_a rho_d(a) = q-d`. Hence

\[
 \|T\|_F^2\ge\sum_{d=1}^{q-1}d(q-d)={q(q^2-1)\over6},\qquad
 \boxed{\ \|T\|_{\rm op}\ge\sqrt{q(q+1)/6}.\ }            \tag{8}
\]

In particular one must use cancellation in the **marked direction** to
obtain `C2=(q-1)/2+o(q)`; an `o(q)` full operator norm cannot do it.

### 1.1 An unconditional, but insufficient, Frobenius upper bound

Let

\[
 E_h=\sum_{d,a}\#\{n,n+h\in[1,q-d]:P_d(n)=P_d(n+h)=a\}.
\]

All targets are nonzero. The ordered factorial identity gives the exact
bijection

\[
 E_h=\#\{1\le x<y\le q-h:P_h(x)=P_h(y)\}.                 \tag{9}
\]

Indeed take `x=n`, `y=n+d` and use
`P_d(n+h)P_h(n)=P_d(n)P_h(n+d)`. For each fixed `d`, the difference
`P_h(X+d)-P_h(X)` has degree `h-1` and leading coefficient `hd != 0`
modulo `p`. Thus `E_h <= (q-1)(h-1)` for `1<=h<q`.

Apply Cauchy to all zero-padded length-`H` windows of each root list.
Writing `N=sum_d(q-d)=q(q-1)/2`, for `1<=H<=q`,

\[
 \begin{aligned}
 \sum_{d,a}\rho_d(a)^2
 &\le {q+H-1\over H^2}\left(NH+
                 2\sum_{h=1}^{H-1}(H-h)E_h\right)\\
 &\le {q+H-1\over H}\left[
       {q(q-1)\over2}+{(q-1)(H-1)(H-2)\over3}\right].   \tag{10}
 \end{aligned}
\]

Choosing `H` nearest `sqrt(3q/2)` gives

\[
 \sum_{d,a}\rho_d(a)^2\le\sqrt{2/3}\,q^{5/2}+O(q^2),\qquad
 \|T\|_{\rm op}\le\|T\|_F
   \le (2/3)^{1/4}q^{7/4}+O(q^{5/4}).                    \tag{11}
\]

This alone is *worse* than (2). If `srank(T)=||T||_F^2/||T||_op^2`, then
(11) plus `srank(T) >> q^(1/2+2delta)` would imply the power-saving
operator estimate in (5). With (11) alone this rank hypothesis is possible
only for `delta<=1/4`, since the rank is at most `q-1`. At the linear
endpoint one also needs improved
all-target energy: `||T||=O(q)` necessarily implies
`sum_(d,a) rho_d(a)^2=O(q^2)` by (7) and the rank bound. Conversely, such
an all-target `O(q^2)` bound alone gives only `||T||_F=O(q^(3/2))`; it
does not exclude a coherent large singular direction. Section 6 constructs
an explicit reflected permutation for which this all-target energy is
indeed `O(q^2)` but `C2 asy q^(3/2)` and the gap matrix has bounded stable
rank. That model fails full Costas, so it is not an actual-factorial
counterexample. Linear `C2` might still hold even if this stronger operator
route fails.

Equation (9) also measures the limits of a standard fixed-degree curve
estimate. Even granting, *hypothetically for every* `h<H`, the favorable
bound `E_h << p+h^2 sqrt(p)` suggested by square-root point counting with
genus `O(h^2)`, (10) would yield only

\[
 \sum_{d,a}\rho_d(a)^2\ll p^3/H+p^2+p^{3/2}H^2.           \tag{12}
\]

For `H=p^alpha`, its best exponent is `5/2`, at `alpha=1/2`. This is a
calculation under the stated hypothesis, not a claim that every relevant
curve is irreducible. In particular it does not provide the marked
singleton estimate in (4).

### 1.2 An exact singleton cancellation: odd characters and odd gaps

Write `chi` odd if `chi(-1)=-1`. For `d` odd, reflection on the
**inclusive** start interval `0<=n<=q-d` gives

\[
 P_d(q-d-n)=(-1)^d P_d(n).
\]

Pairing its terms and then deleting `n=0` proves the exact identity

\[
 \boxed{\quad T_{\chi,d}=-\chi(d!)
       \qquad(\chi\text{ odd},\ d\text{ odd}).\quad}      \tag{13}
\]

Let `T_oo` be this block, and let `r_o(a)` count odd `d` in
`1,...,q-1` with `d!` congruent to `a` modulo `p`. Orthogonality over the odd characters gives

\[
 \begin{aligned}
 \|T_{oo}\|_{\rm op}^2
   &= {q\over2}\max_{a\in G}\bigl(r_o(a)+r_o(-a)\bigr)
      \ll q^{5/3},                                         \tag{14}\\
 {1\over q}\sum_{\substack{\chi\text{ odd}\\d\text{ odd}}}T_{\chi,d}
   &= -{r_o(1)-r_o(-1)\over2}=O(q^{2/3}).                 \tag{15}
 \end{aligned}
\]

For (14), the Gram matrix is `q/2` times
`1_{f_d=f_e}-1_{f_d=-f_e}`. Each antipodal class contributes a rank-one
block with eigenvalue `q/2` times its multiplicity. The elementary uniform
factorial-fiber bound `r(a)<<q^(2/3)` supplies the last inequality: for a
fixed fiber, consecutive gaps `<=H` occur at most `sum_(d<=H)d` times,
and larger gaps at most `q/(H+1)` times; take `H` of order `q^(1/3)`.
Equation (15) is a genuine contribution at the **specific** targets
`1,-1`, not an average over targets. It also gives the exact partial
character aggregate

\[
 \sum_{\chi(-1)=-1}|S_\chi|^2
 ={q^2\over2}-q\bigl(r_o(1)-r_o(-1)\bigr)
  +2\operatorname{Re}\!\sum_{\substack{\chi\text{ odd}\\d\text{ even}}}
                    T_{\chi,d}.                             \tag{15a}
\]

The middle term is `O(q^(5/3))`. If the real part of the even-gap
remainder were `O(q^2)`, the odd-character aggregate would be `O(q^2)`;
if it were `o(q^2)`, that aggregate would be `q^2/2+o(q^2)`. Neither
estimate is established, and the two blocks of even characters would
still need control. Thus this partial aggregate does not improve full
`C2`.

## 2. Short-gap estimates and the actual exponent threshold

For `1<=H<=q`, zero-padded sliding windows yield

\[
 q+2C_2\le {q+H-1\over H^2}\left(qH+
      2\sum_{d<H}(H-d)c_d\right).                         \tag{16}
\]

Put `W_H=sum_(d<H)(H-d)c_d`. If `H=q^alpha` and `W_H << q^beta`, then

\[
 C_2\ll q^{\max(2-\alpha,\,1+\beta-2\alpha)}.             \tag{17}
\]

Thus a power saving follows when `alpha>1/2` and
`beta<1/2+2alpha`. In particular, if in the relevant range
`W_H << H^(3-delta)` with `0<delta<=1`, choosing
`H asy q^(1/(2-delta))` gives

\[
 C_2\ll q^{2-1/(2-\delta)}.                               \tag{18}
\]

The endpoint `delta=1` at `H asy q` is essentially equivalent to the
linear collision bound, not a free consequence of the window inequality.

For comparison, the actual-factorial all-target geometric estimate in
`Submission/GlobalCollisionInvestigation478.md` gives, even for a separately
chosen nonzero target in each gap,

\[
 \sum_{d\le H}\rho_d(a_d)\ll H+(pH)^{4/5}.                \tag{19}
\]

At `H=p^(3/4)` this is `O(p^(7/5))`, a genuine saving for that restricted
gap family compared with `p^(3/2)`. Inserting it in (16), however, gives
at best `O(p^(8/5))` for the full count, which is weaker than (2). In the
actual factorial problem, for every fixed `H` there are arbitrarily large
primes for which all `P_d-1`, `2<=d<=H`, split; therefore a uniform
short-gap saving cannot ignore the relationship of `H` to `p`.

## 3. Exact full-Costas/Jacobi large-sieve spectra

Write `e_p(z)=exp(2 pi i z/p)` and use the unitary multiplicative Fourier
matrix

\[
 F_{\chi,x}=q^{-1/2}\chi(x),\qquad \chi\in\widehat G,\ x\in G.
\]

Let `T_h` be the partial additive translation on functions on `G`,

\[
 (T_h u)(x)=\begin{cases}u(x+h),&x+h\ne0,\\0,&x+h=0,\end{cases}
 \quad h\in G,
\]

and put `M_h=F T_h F*`. Let `P` project to nonprincipal characters and
`A_h=P M_h P`, considered on that `(q-1)`-dimensional subspace. Explicitly,

\[
 (M_h)_{\chi,\psi}={1\over q}
 \sum_{x\in G,\,x+h\ne0}\chi(x)\overline{\psi(x+h)}.      \tag{20}
\]

For the actual word, `(x+h)/x=1+h/x` runs bijectively over
`G\{1}`. This is the full modular Costas property at every field lag,
and the Jacobi-sum evaluation gives, for nonprincipal `chi,psi`,

\[
 (M_h)_{\chi,\chi}=-1/q,\qquad
 |(M_h)_{\chi,\psi}|=\sqrt p/q\quad(\chi\ne\psi).          \tag{21}
\]

Nevertheless the exact dense singular values of `A_h` are

\[
 \boxed{\quad \underbrace{1,\ldots,1}_{q-2\text{ times}},\quad 1/q.\quad}
                                                                  \tag{22}
\]

For the proof, work in the mean-zero physical subspace and write `P_0`
for its projection. If `sum_G u=0`,

\[
 \|P_0T_hu\|^2=\|u\|^2-(1+1/q)|u(h)|^2.                   \tag{23}
\]

The evaluation functional at `h` has squared norm `1-1/q` on this
subspace, yielding (22). Thus entrywise `p^(-1/2)` cancellation does not
produce a dense operator gap.

There is a genuine sparse regime. For nonprincipal character sets
`A,B` of sizes `K,L`, respectively, (21) and the full norm give

\[
 \|P_A M_h P_B\|_{\rm op}^2\le
 \min\!\left(1,{pKL-(p-1)|A\cap B|\over q^2}\right).       \tag{24}
\]

The second expression is exactly the squared Frobenius norm of the
coordinate block. If `KL<=p^(1-2eta)`, (24) gives `O(p^(-eta))` in
operator norm. At full character density it gives no power saving, and
(22) shows that no such saving exists for this two-point operator.

### 3.1 All-lag weights and additive Fourier extremizers

For complex weights `c_h`, define

\[
 W=\sum_{h\ne0}c_h,\qquad
 B(c)=\max_{t\in F_p^*}\left|\sum_{h\ne0}c_h e_p(th)\right|.
\]

Then the exact two-sided spectral estimate is

\[
 \boxed{\quad
 {q-2\over q-1}B(c)-{|W|\over q(q-1)}
 \le\left\|\sum_{h\ne0}c_h A_h\right\|_{\rm op}
 \le B(c).\quad}                                          \tag{25}
\]

For the upper bound, extend a mean-zero function on `G` by zero at 0;
full-field additive convolution diagonalizes in additive characters and
its zero frequency vanishes. For the lower bound take
`u_t(x)=e_p(tx)+1/q`, which has mean zero. Direct computation gives

\[
 {\langle u_t,T_hu_t\rangle\over\|u_t\|^2}
 ={q-2\over q-1}e_p(th)-{1\over q(q-1)}.                   \tag{26}
\]

The normalized multiplicative Fourier coordinates of `u_t` have modulus
exactly `1/sqrt(q-1)` at **every** nonprincipal character, by Gauss sums.
This is a coherent dense direction invisible to sparse entrywise bounds.
For nonnegative `c_h` supported on `1<=h<=H=o(p)`, (25) yields

\[
 \left\|\sum_hc_h A_h\right\|
 =\left(1-O(H^2/p^2+1/p)\right)\sum_hc_h.                  \tag{27}
\]

For example, there is no power-sized norm saving for
`H<=p^(1-eta)`. At the other extreme `sum_(h!=0) A_h=-I`, so complete
lag cancellation can occur; it still does not estimate the marked factorial
product. There is also an exact weighted Frobenius identity:

\[
 \left\|\sum_hc_h A_h\right\|_F^2=
 {(q-1)|W|^2\over q^2}+
 {p(q-2)\over q^2}\left(q\sum_h|c_h|^2-|W|^2\right).       \tag{28}
\]

For (28), the diagonal terms use `-1/q`; every nontrivial character
`phi` occurs as `chi/psi` in exactly `q-2` off-diagonal nonprincipal
pairs, and multiplicative Parseval evaluates the sum over `phi`.

### 3.2 Products and an unmarked conjugacy obstruction

On the physical mean-zero space,

\[
 I-A_h^*A_h=(1+1/q)\,|P_0e_h\rangle\langle P_0e_h|.        \tag{29}
\]

Each factor is a contraction with a rank-one defect. Given any lags
`h_1,...,h_k`, imposing the `k` linear conditions that the input to
factor `j` vanish at `h_j` leaves a subspace of dimension at least
`q-1-k` on which the product is isometric. Therefore

\[
 \boxed{\quad
 \|A_{h_k}\cdots A_{h_1}\|=1\quad(1\le k\le q-2),
 \quad\text{and at least }q-1-k\text{ singular values equal }1.\quad}
                                                                  \tag{30}
\]

This holds for *every* ordering of lags, including one determined by the
actual multiplier word. It only rules out arguments that require a norm
contraction of these plain compressed two-point products; `T` in (3) is
not asserted to be such a product.

Averaging all `q` possible lags gives the exact identity

\[
 {1\over q}\sum_{h\ne0} A_h^*A_h
 =\left(1-{1\over q}-{1\over q^2}\right)I.               \tag{31}
\]

For independent uniform random lags this multiplies the expected squared
norm by the displayed factor at every step: `O(q)` steps give only a
constant contraction, whereas a power-sized contraction would require
`Omega(q log q)` steps. This random-lag calculation is not a replacement
for the deterministic factorial observable.

There is a stronger conceptual warning. If `w:G -> Z/qZ` is **any**
bijection, let
`(F_w)_(k,x)=q^(-1/2) exp(2 pi i k w(x)/q)`. Then all the compressed
lag operators `P F_w T_h F_w* P` are simultaneously unitarily conjugate
to the `A_h`. Consequently every unmarked joint singular spectrum,
weighted operator norm, or product norm of this full family forgets which
multiplier permutation was used. The actual Costas diagonal (21),
Jacobi-flat entries, sparse coordinate projections, and the specific
factorial bilinear form do retain basis/mark information. The conjugacy
statement therefore does **not** rule out a genuinely marked use of the
full arithmetic order.

## 4. Higher-dimensional Weil estimates: sparse versus dense

Fix `r>=2`, distinct shifts `h_1,...,h_r` in `F_p`, and put
`Omega={x: x+h_i != 0 for all i}`. For coefficient vectors indexed by
nonprincipal characters set

\[
 J(a^{(1)},...,a^{(r)})={1\over q}\sum_{x\in\Omega}
 \prod_{i=1}^r\left(\sum_{\chi\ne1}a^{(i)}_\chi\chi(x+h_i)\right).
                                                                  \tag{32}
\]

For a tuple of nonprincipal basis characters, the Kummer/Weil bound is

\[
 |J(e_{\chi_1},...,e_{\chi_r})|\le r\sqrt p/q.             \tag{33}
\]

If the coefficient supports have sizes `K_i`, Cauchy in each coordinate
therefore gives

\[
 |J(a^{(1)},...,a^{(r)})|
 \ll_r p^{-1/2}\prod_i\sqrt{K_i}\prod_i\|a^{(i)}\|_2.      \tag{34}
\]

For fixed `r`, `prod_i K_i<=p^(1-2eta)` is a power-saving sparse regime.
The dense multilinear operator norm is instead of order
`q^((r-2)/2)`. The upper bound is `(q-1)^((r-2)/2)` by two `L2` factors
and `r-2` `L-infinity` factors. To see the matching lower bound, take
`x0 in Omega`, `y_i=x0+h_i`, and

\[
 a^{(i)}_\chi={\overline{\chi(y_i)}\over\sqrt{q-1}}.
\]

Each resulting function equals `sqrt(q-1)` at `y_i` and
`-1/sqrt(q-1)` at every other nonzero input. Exactly,

\[
 J={ (q-1)^{r/2}+(q-r)(-1)^r(q-1)^{-r/2}\over q}
   \asymp_r q^{(r-2)/2}                                   \tag{35}
\]

for fixed `r` and large `p`. These flat character vectors represent
centered delta functions. Thus even arbitrarily high-dimensional
entrywise Weil estimates do not, by themselves, control dense
singleton-target spectral norms. This is not a no-go theorem for a
structured marked tensor with additional arithmetic correlations.

## 5. An exact hyper-Kloosterman expansion and its loss

For `2<=d<q` and `a!=0`, let
`N_d(a)=#{x in F_p:P_d(x)=a}`. The nonzero roots are precisely in
`0<=x<=q-d`, so the actual gap count is
`c_d=N_d(1)-1_{d! congruent to 1 mod p}`. Introduce `t_1,...,t_(d-1)` and the zero-sum
coefficient vector

\[
 u_1=-t_1,\quad u_i=t_{i-1}-t_i\ (2\le i\le d-1),\quad
 u_d=t_{d-1}.
\]

For `u=(u_1,...,u_d)` define

\[
 K_d(a;u)=\sum_{\substack{x_1,...,x_d\in G\\x_1\cdots x_d=a}}
 e_p(u_1x_1+\cdots+u_dx_d).
\]

Additive orthogonality for the consecutive constraints
`x_(i+1)-x_i=1` gives the exact multidimensional formula

\[
 \boxed{\quad N_d(a)=p^{1-d}\sum_{t_1,...,t_{d-1}\in F_p}
 e_p\!\left(-\sum_i t_i\right)K_d(a;u).\quad}              \tag{36}
\]

If every `u_i` is nonzero, scaling variables gives
`K_d(a;u)=Kl_d(a product_i u_i;p)`, and Deligne's hyper-Kloosterman
bound gives `|K_d|<=d p^((d-1)/2)`. If exactly `s>=1` of the `u_i`
are zero, character orthogonality gives the **exact** degenerate value

\[
 K_d(a;u)=q^{s-1}(-1)^{d-s}.                              \tag{37}
\]

The all-zero vector contributes `(q/p)^(d-1)` to (36). For each choice
of `r` nonzero coordinates the zero-sum constraint leaves at most
`p^(r-1)` tuples; a single nonzero coordinate is impossible. Hence the
remaining degenerate vectors contribute at most `2^d/p` in absolute
value after normalization. Bounding every nondegenerate hyper-Kloosterman
sum separately therefore gives

\[
 \left|N_d(a)-(q/p)^{d-1}\right|
 \le d\,p^{(d-1)/2}+2^d/p.                               \tag{38}
\]

For `d<=(1-epsilon) log_2 p` the degenerate error is `O(p^(-epsilon))`,
but the nondegenerate term is already worse than the elementary
`N_d(a)<=d` for every `d>=2`. At polynomially growing `d`, the Kloosterman
rank also grows; no uniform fixed-rank inference is available.

The outer phases can in principle save everything, but they are the
missing marked arithmetic. For instance `d=2` gives the exact identity

\[
 N_2(a)=1+\lambda(1+4a),\qquad
 \sum_{t\ne0} e_p(-t)Kl_2(-a t^2;p)=1+p\lambda(1+4a),      \tag{39}
\]

where `lambda` is the quadratic character and `lambda(0)=0`. The second
equality exhibits substantial correlated cancellation among Kloosterman
sums; their individual square-root bounds do not produce it. For growing
`d`, estimating the corresponding outer sums specifically at `a=1`, and
then across `d`, remains at least as hard as the marked problem exposed
in (4). In particular, averaging in `a` cannot be substituted for this.

## 6. A high-energy abstract model preserving several strong inputs

This construction is included to delimit relaxations, not as an actual
factorial or full-Costas disproof.

Let `r>=5` be an odd prime, `K=r-1`, `t=r^2-1`, and `m=2t`. Let `theta`
be primitive in `F_(r^2)` and use the Bose--Chowla set

\[
 B=\{b(z)=\log_\theta((\theta+z)/\theta):z\in F_r\}
       \subset Z/tZ,\qquad b(0)=0.
\]

Put `H=(r+1)Z/tZ`, of size `K`. All ordered nonzero differences of `B`
are distinct and lie outside `H`; the counts therefore show

\[
 (B-B)\setminus\{0\}=(Z/tZ)\setminus H,\quad
 B\cap H=B\cap(-B)=\{0\}.                                \tag{40}
\]

Indeed equality of two nonzero differences is equality of two ratios
`(theta+x)/(theta+y)`, and comparison of the `1,theta` coefficients forces
the ordered pairs to be equal. No nontrivial such ratio lies in `F_r^*`.
Take representatives `0<=b(z)<t`.

Define prefix exponents `s_0,...,s_m in Z/mZ` as follows. Set
`s_0=s_1=0` and, for `1<=a<=K`, `1<=j<=r`,

\[
 s_{1+(a-1)r+j}=b(aj\bmod r)+(a\bmod2)t.                 \tag{41}
\]

Let `B0=1+Kr=t-K+1`. Write the graceful sequence

\[
 (w_0,...,w_{K-1})=(0,K-1,1,K-2,2,\ldots,K/2)
\]

in `Z/KZ`, whose consecutive differences are the `K-1` nonzero residues.
For `1<=j<K`, set `s_(B0+j)=(r+1)w_j`; in particular `s_t=t/2`. Finally,
for `0<=n<t`, set

\[
 s_{m-n}=(n+1)t-s_n\pmod m.                               \tag{42}
\]

Let `v_i=s_i-s_(i-1)`, and for `u in Z/mZ` set
`tilde rho_d(u)=#{1<=n<=m-d:s_(n+d)-s_n=u}`. Put
`tilde c_d=tilde rho_d(0)`, `tilde C2=sum_d tilde c_d`, and
`tilde S_k=sum_(n=1)^m exp(2 pi i k s_n/m)`. Then

\[
 \begin{gathered}
 (v_1,...,v_m)\text{ is a permutation of }Z/mZ,\quad v_1=0,\quad
 v_{m+1-i}=v_i+t,\\
 s_n+s_{m-n}=(n+1)t,\qquad \widetilde c_d\le d\quad(1\le d<m),\\
 |\{s_1,...,s_m\}|={11K\over2},\qquad
 \boxed{\ \widetilde C_2={K^3\over2}+{K^2\over4}+3K
       \sim {m^{3/2}\over4\sqrt2}.\ }                     \tag{43}
 \end{gathered}
\]

Moreover all nonprincipal characters have strong **untwisted** cancellation:

\[
 \boxed{\quad
 |\widetilde S_k|\le
 \begin{cases}2K(\sqrt r+1),&k\ne0\text{ even},\\
                3K,&k\text{ odd},\end{cases}
 \qquad
 \sum_{k=1}^{m-1}|\widetilde S_k|^2=2m\widetilde C_2\asymp m^{5/2}.
 \quad}                                                   \tag{44}
\]

More strongly, the complete all-target gap energy has optimal order:

\[
 \boxed{\quad
 \sum_{d=1}^{m-1}\sum_{u\in Z/mZ}\widetilde\rho_d(u)^2
 \le40m^2.\quad}                                           \tag{44a}
\]

The matching `Omega(m^2)` lower bound is just the number of pairs. Thus
even this optimal-scale *all-target* second moment, the individual bound
`O(m^(3/4))`, permutation, reflection, and every singleton degree bound
do not imply an aggregate power saving in this abstract class. Reflection
also gives the exact odd/odd formula (13) in this model, and here its
block norm is only `O(m^(3/4))`. Its full gap matrix instead satisfies

\[
 \|\widetilde T\|_F\asymp m^{3/2},\quad
 \|\widetilde T\|_{\rm op}\asymp m^{3/2},\quad
 \operatorname{srank}(\widetilde T)=O(1),                  \tag{44b}
\]

using (4), (7), (43), and (44a). The large marked direction is therefore
genuinely coherent, not a loss caused only by estimating all-target
energy. No additive-twist or higher-Gowers bound is claimed for the model.

**Proof of the permutation and frequencies.** Modulo `t`, the first-half
increments through the rows (41) run through every nonzero difference in
`B-B` exactly once: for a fixed `a`, row-internal edges use all ordered
pairs with step `a` except the edge starting at `0`, and the row-entry
edge supplies that missing difference. The filler increments run through
all nonzero elements of `H`; `v_1=0` supplies the last class. Thus the
first half contains one lift of every residue modulo `t`; (42) supplies
the complementary lift and gives the reflection identities.

Among `s_1,...,s_m`, the `4K` nonzero lifts of the quotient sets
`B\{0}` and `-B\{0}` each occur `K/2` times. The two lifts of quotient
zero occur `3K/2+2` and `K/2+1` times. The filler contributes `K/2-1`
doubletons and `K-1` singletons, and no value overlaps the nonzero
`+/-B` values. This proves the range and collision formula in (43).

**Proof of `tilde c_d<=d`.** For `d>=t` use
`tilde c_d<=m-d<=d`. For `d<t`, collisions split into: `A(d)`, within
the first block or its reflected block; `F(d)`, between filler and
reflected filler; and `Z(d)`, between the two blocks at quotient zero.
No other cross type occurs by (40), and `s_m=t` creates no such short
collision. Directly from the row positions, with `v=d-r`,

\[
 A(d)=\begin{cases}d-1,&d<r\text{ odd},\\0,&d<r\text{ even},\\K,&d=r,
 \end{cases}\quad
 A(r+v)\le\begin{cases}r-2,&v\text{ even},\\2v-2,&v\text{ odd},\end{cases}
 \quad A(d)\le2K\ (d\ge2r).                              \tag{45}
\]

For example, below gap `r` only reflected pairs in consecutive rows can
coincide; when `d` is odd their allowed local positions number `d-1`.
For `r<d<2r`, a first-block pair uses rows two apart and contributes at
most `v-1`; reflected pairs use either rows one apart (`r-v-1` choices
when `v` is even) or rows two apart (`v-1` choices when `v` is odd).
For the uniform bound, at fixed `d` the equation
`a j=(a+k)j'` determines at most one row `a` for each local `j` unless
`j=j'`; in that exceptional case both are zero and there are at most
`K` pairs. Apply this once in each block.

The filler has `F(d)<=1`, supported on odd
`3<=d<=2K-5=2r-7`; explicitly its gaps are `2K-1-4a` for
`1<=a<K/2`. For the two blocks, their zero positions give

\[
 d=2t-2-(a+b)r,\qquad a\in\{0,2,...,K\},\quad 0\le b\le K.
\]

Consequently `Z(d)<=K/2+1`, `Z(d)=0` for `d<2r-4`, and in
`2r-4<=d<3r-4` the only nonzero value is `Z(2r-4)=1`. In particular
`F` and `Z` have disjoint support. For `d<2r`, (45) plus at most one
cross collision gives `tilde c_d<=d`. For `2r<=d<3r-4` there is no
cross collision and `A<=2K<=d`; for `d>=3r-4`,

\[
 A+Z\le 2K+K/2+1=(5r-3)/2\le3r-4\le d.
\]

This proves the singleton gap bounds.

**Proof of the character bounds.** For any nonprincipal character `psi`
of `Z/tZ`, (40) gives

\[
 \left|\sum_{b\in B}\psi(b)\right|^2
 =r-\sum_{h\in H}\psi(h)\in\{1,r\}.                       \tag{46}
\]

For even `k!=0`, the character factors through `Z/tZ`; the first block
and its reflection contribute `1+K A` and `1+K conjugate(A)`, where
`|A|<=sqrt r`. The remaining endpoint and filler contain `2K-2` terms,
which proves the even bound in (44). For odd `k`, the first block sums to
1. In its reflection, signs are `(-1)^(j+1)`; as `a` varies, the
nonzero `aj` terms cancel and the `j=r` terms contribute `K`. The
reflected block sums to `K+1`, the final endpoint to `-1`, and at most
`2K-3` filler terms remain. This proves the odd bound and (44) follows
from Parseval.

**Proof of the all-target energy (44a).** Work first modulo `t`, merging
the two lifts of each target; this can only increase the sum of squared
multiplicities. Call the `2Kr` positions in the rows (41) and their
reflections **core**. The remaining number of positions is exactly `2K`.
For a core row value `b(z)`, its position is

\[
 n_z(a)=1+(a-1)r+j_z(a),\qquad
 j_z(a)\in\{1,...,r\},\quad a j_z(a)=z\pmod r.
\]

By the Sidon property, a nonzero difference of two elements of `B` has
at most one ordered representation, and a sum of two elements of `B`
has at most two ordered representations. Fix a positive gap `d` and a
nonzero quotient target. For two positions in the same core block, the
row difference `k=a'-a` has at most two possible integer values, and

\[
 z'/(a+k)-z/a=d\pmod r.
\]

For each `k`, multiplying denominators gives a nonzero polynomial of
degree at most two in `a`; if `d=0 mod r`, it is nonzero because the
target is nonzero. Thus each same-block contribution is at most 4,
including the reflected block.

For a first-block point and a reflected-block point, the quotient target
is `-b(z)-b(z')`. Sidonicity leaves at most two ordered pairs `(z,z')`.
For fixed `d`, the ordinary sum `A=a+a'` has at most two possible values;
write `w=(m-d-2) mod r`. The condition on local positions is

\[
 z/a+z'/(A-a)=w\pmod r.                                  \tag{46a}
\]

After multiplying denominators this has at most two solutions, except
when the polynomial is identically zero. For a nonzero target, the only
exception is `z=z'!=0`, `A=0 mod r`, and `w=0`. Then `A=r`,
`j_z(a)+j_z(a')=r`, and necessarily

\[
 d=d_*:=m-B0-1=r^2+r-4,\qquad u=-2b(z).                 \tag{46b}
\]

There are `K` such nonzero exceptional targets, and the total core
multiplicity for each is at most `K+16`. They are distinct and nonzero:
`2b(z)=2b(z')` would put `b(z)-b(z')` in `{0,t/2} subset H`, which by
(40) forces `z=z'`; the same argument excludes `2b(z)=0` for `z!=0`.
For all nonzero targets at all
other gaps, the total core multiplicity is at most `4+4+8=16`. At
quotient target zero it is at most `3K`: each same-block contribution is
at most `K` by the local-position argument in (45), and a cross-block
contribution uses only `z=z'=0` and at most `K` row pairs.

Let `R_core(d,u)` and `R_special(d,u)` be these quotient multiplicities.
The core bounds give

\[
 \sum_{d,u} R_{\rm core}(d,u)^2
 \le 9mK^2+8m^2+K(K+16)^2.                               \tag{46c}
\]

For a fixed `d`, each of the `2K` special indices can appear in at most
one start and one end, so `R_special(d,u)<=4K`; across all gaps, at most
`2Km` pairs have a special endpoint. Hence
`sum R_special^2 <= 8mK^2`. Using `(x+y)^2<=2x^2+2y^2`,
`m=2K(K+2)`, and `K>=4`, the total quotient energy is at most

\[
 34mK^2+16m^2+2K(K+16)^2\le40m^2.
\]

The actual two-lift energy is no larger, proving (44a).

**Important limitations.** This word fails lag-one Costas. Row `a=1`
contains the consecutive triple `b(1),b(2),b(3)` with a common lift,
while row `a=K` contains the same triple reversed; their second
differences are equal. It also fails all-target degree bounds: the filler
has `s_(B0+2a)-s_(B0+2a-2)=r+1` for `1<=a<K/2`, giving more than two
solutions to a *nonzero* gap-2 target when `r>=11`. Neither phenomenon
occurs for the actual ordered factorial multipliers. When `m+1` happens
to be prime, the model can be represented in that field but is not the
factorial word. For example, at `r=11`, `m=240`, `p=241`, the model has
range 55 and `C2=555`, whereas actual factorials have range 146 and
`C2=141`. No infinitude of primes `2r^2-1` is asserted.

## 7. Higher moments and the support question

Even `C2=(q-1)/2+o(q)` does not determine the support. As a purely
combinatorial example, put two observations in each of half of the `q`
targets and none in the other half. This has `C2=q/2`, but support `q/2`
and `C3=0`, rather than Poisson support `(1-e^(-1))q` and `C3~q/6`.

The character aggregate needed at order `j` is genuinely multidimensional:

\[
 \sum_{\chi_1,...,\chi_{j-1}}
 S_{\chi_1}\cdots S_{\chi_{j-1}}
 S_{\overline{\chi_1\cdots\chi_{j-1}}}
 =q^{j-1}\sum_a r(a)^j.                                   \tag{47}
\]

Falling-factorial inversion recovers `j! C_j` from these raw moments.
Even hypothetically combining `C2=O(q)` with the known `max_a r(a)<<q^(2/3)`
gives only

\[
 C_j\le {2\over j!}(\max_a r(a))^{j-2}C_2
       \ll_j q^{1+2(j-2)/3} \qquad(j\ge2),               \tag{48}
\]

which is not the linear Poisson-scale higher-moment estimate. If one could
prove `C_j=q/j!+o(q)` for **every fixed** `j`, the finite
Bonferroni inequalities and then `j -> infinity` would yield the
`1-e^(-1)` support limit. The norm estimates here and previously known Gowers bounds do not
establish those correlated higher-character estimates.

## 8. Fourth trace, low-degree incidence, and a sharper operator bound

This section gives a new **unconditional full-matrix bound**, not just a
conditional trace criterion. All `O` and `<<` constants below are absolute
unless a subscript is displayed. The principal conclusions are

\[
 \boxed{\quad
 \|T\|_{\rm op}\le \|T\|_{S_4}\ll p^{5/3},\qquad
 I_2:=\frac1q\sum_\chi |S_\chi|^4\ll p^{19/6}.\quad}       \tag{49}
\]

Here `||T||_{S4}^4=tr((T* T)^2)`. The first bound improves the
`p^(7/4)` Frobenius exponent in (11) by `1/12`, but is **weaker** than
the `p^(3/2-delta)` operator estimate that would improve `C2`. The
second bound counts product/ratio coincidences of four factorials, not
collisions of a factorial at the singleton target. It improves the
`p^(13/4)` estimate obtained from the elementary `I_2` bound in the
Garaev--Luca--Shparlinski source cited below. No claim of literature-wide
novelty is made.

### 8.1. The exact centered trace and its four-walk interpretation

Let `L_d=q-d`, and let `A` be the `q by (q-1)` real nonnegative matrix
`A_(a,d)=rho_d(a)`, `a in G`. Put

\[
 N_{de}=\sum_a\rho_d(a)\rho_e(a),\quad
 B_{a,d}=\rho_d(a)-L_d/q,\quad
 \Phi_{de}=N_{de}-L_dL_e/q.                              \tag{50}
\]

Thus `N_de` counts **pairs of starts**, one for gap `d` and one for gap
`e`, with the same nonzero product; in particular `N_dd=sum_a rho_d(a)^2`.
Multiplicative Fourier orthogonality gives the exact identities

\[
 T^*T=qB^tB=qN-LL^t,\qquad
 \boxed{\quad\operatorname{tr}((T^*T)^2)
       =q^2\sum_{d,e}\Phi_{de}^2.\quad}                  \tag{51}
\]

More generally, for every integer `k>=1`, with `d_(k+1)=d_1`,

\[
 \operatorname{tr}((T^*T)^k)=q^k
 \sum_{d_1,\ldots,d_k}\sum_{a_1,\ldots,a_k}
 \prod_{j=1}^k B_{a_j,d_j}B_{a_j,d_{j+1}}.              \tag{52}
\]

This is a closed alternating gap/target walk with **signed, centered**
weights. For some fixed `0<eta<=2`, the explicit open estimate

\[
 \sum_{d,e}\Phi_{de}^2\ll q^{4-\eta}                   \tag{53}
\]

would imply `||T|| << q^(3/2-eta/4)`, and hence the same power saving for
`C2` via (5). It is not established. The weaker uncentered estimates
proved below give `sum Phi_de^2 << q^(14/3)`. Counting only positive
nonbacktracking walks does not automatically prove (53); Section 8.5
makes the necessary subtractions and an explicit obstruction precise.

### 8.2. A uniform short-gap incidence estimate

For `1<=H<q` let `V_H(a)=sum_(1<=d<=H) rho_d(a)`. Then

\[
 \boxed{\quad
 \sum_a V_H(a)^2=\sum_{d,e\le H}N_{de}
 \ll pH^2\log(2H)+p^{1/2}H^4.\quad}                      \tag{54}
\]

This is an all-target second-moment bound. Positivity gives a square-root
upper bound at `V_H(1)`, but (54) does not say that this prescribed target
is close to its average. The proof retains information about **different
actual gap polynomials**.
It uses the following component lemma.

**Lemma.** If `1<=d,e<p`, the plane curve
`P_d(X)-P_e(Y)=0` has at most `gcd(d,e)` geometrically irreducible
components. Writing `D=max(d,e)`, its number of `F_p` points is at most

\[
 p\gcd(d,e)+O(D^2\sqrt p).                               \tag{55}
\]

If `gcd(d,e)=1`, it is geometrically irreducible and its point count is
`p+O(D^2 sqrt(p))`.

*Proof.* Work over `k=Fbar_p`. Every irreducible factor has positive
`X`-degree: the difference is monic in `X`. For one factor, let `x` be
a root over `k(Y)`, and take a place above `Y=infinity`, with ramification
index `r`, so its normalized valuation has `w(Y)=-r`. Since
`P_d(x)=P_e(Y)`, the element `x` has a pole and

\[
 d\,w(x)=-er.
\]

Consequently `d/gcd(d,e)` divides `r`, and `r` is at most the degree of
this factor in `X`. The sum of those degrees, with multiplicities, is
`d`, proving the component bound. The polynomial is squarefree: a
repeated positive-`X`-degree factor would also divide the nonzero
`-P_e'(Y)`. Thus the coprime case is absolutely irreducible.

For point counting, normalization and Hasse--Weil give
`p+O(s^2 sqrt(p))` points for any absolutely irreducible affine
`F_p`-curve of degree `s`; singular and infinite points account for only
`O(s^2)`. Sum this over the components defined over `F_p`. A rational
point on a component not defined over `F_p` lies on two distinct Frobenius
conjugates, so Bezout bounds all such extra points by `O(D^2)`. The sum
of component degrees is at most `D`. This proves (55) and the coprime
asymptotic. □

Indeed `N_de` is no larger than the full-field point count in (55), even
before deleting zero products and the excluded start `0`. Finally,

\[
 \sum_{d,e\le H}\gcd(d,e)
 =\sum_{r\le H}\varphi(r)\lfloor H/r\rfloor^2
 \ll H^2\log(2H),
\]

which gives (54). The geometric error is uniform in growing `H`; it is
not a fixed-degree Weil estimate with its dependence on degree suppressed.

### 8.3. Product energy and the fourth trace

Define the **ordered** factorial quotient count

\[
 K(a)=\#\{1\le n,m\le q:f_m/f_n=a\},\qquad
 R(a)=\sum_d\rho_d(a).
\]

Then `K(a)=K(a^(-1))`, `K(1)=q+2C2`, and

\[
 K(a)=q\mathbf1_{a=1}+R(a)+R(a^{-1}),\quad
 I_2=\sum_a K(a)^2=\frac1q\sum_\chi|S_\chi|^4.          \tag{56}
\]

In particular, `sum_(d,e) N_de=sum_a R(a)^2<=I_2`.
To prove the bound for `I_2` in (49), partition the index interval
`1,...,q` into `b=ceil(q/H)` consecutive blocks of length at most `H`.
Let `K_i(a)` count quotients with their first index in block `i`. Cauchy
and expansion give

\[
 I_2\le b\sum_i\sum_{n,m\in I_i}K(f_n/f_m)
 \le b\left(qK(1)+2\sum_a K(a)V_H(a)\right).             \tag{57}
\]

The diagonal is `qK(1)`. For the off-diagonal, the two indices in a
block differ by less than `H`, and enlarging to **all** starts of each
such gap is legitimate because `K` and `rho` are nonnegative. There is
no use of average cancellation at a specified target. With (2), (54),
and Cauchy in the target variable, (57) becomes

\[
 I_2\ll {q^{7/2}\over H}
       +{q^2\over H^2}\left(pH^2\log(2H)+p^{1/2}H^4\right).
\]

Taking `H=floor(q^(1/3))` proves `I_2<<q^(19/6)`; the
`q^3 log q` term is smaller. This is not an assertion that every target
has close to its average number of representations.

We also need a **single-gap**, all-target estimate. Uniformly in `d`,

\[
 E_d:=N_{dd}=\sum_a\rho_d(a)^2\ll L_d^{3/2}.             \tag{58}
\]

For if two starts `n,n+h` have the same nonzero `P_d` value, the actual
factorial identity gives `P_h(n+d)=P_h(n)`. The difference is a nonzero
polynomial of degree `h-1`, with leading coefficient `hd`, so there are
at most `h-1` such starts. Sliding zero-padded windows of length
`J=ceil(sqrt(L_d))` and applying Cauchy gives

\[
 E_d\le {L_d+J-1\over J^2}
       \left(L_dJ+2\sum_{1\le h<J}(J-h)(h-1)\right)
 \le 4L_d^{3/2}.                                         \tag{59}
\]

By Cauchy, `N_de<=sqrt(E_d E_e)<<q^(3/2)`. Hence (56) and (49)'s
product-energy estimate imply

\[
 \sum_{d,e}N_{de}^2
 \le (\max_{d,e}N_{de})\sum_{d,e}N_{de}
 \ll q^{3/2+19/6}=q^{14/3}.                              \tag{60}
\]

Since `N_de` and `L_d L_e/q` are nonnegative,
`Phi_de^2<=N_de^2+(L_d L_e/q)^2`; the second terms sum to `O(q^4)`.
Inserting (60) in (51) yields
`tr((T* T)^2)<<q^(20/3)` and proves the operator bound in (49).
The baseline `C2<<q^(3/2)` remains stronger than the bound obtained by
inserting `||T||<<q^(5/3)` into (5).

**Other product moments, not occupancy moments.** The standard individual
bound `max_(chi!=1)|S_chi|<<q^(7/8)` follows, without a logarithm on the
full interval, by averaging `J=floor(p^(1/4))` shifts and applying the
Weil bound to the resulting consecutive products. Explicitly,
`sum_x |sum_(j<J) chi(P_j(x))|^2 << Jp+J^3 sqrt(p)+J^3`, with the last
term accounting for common zeroes; the shift boundary is `O(J)` after
normalization. Together with (49), for every fixed `k>=3`,

\[
 I_k:=\frac1q\sum_\chi|S_\chi|^{2k}
 =q^{2k-1}+O_k\!\left(q^{7k/4-1/3}\right).              \tag{61}
\]

For example `I_3=q^5+O(q^(59/12))`. If `F_3(a)` counts triples of
factorials with product `a`, then `sum_a(F_3(a)-q^2)^2=I_3-q^5`;
therefore, for fixed `epsilon>0`, all but `O(epsilon^(-2)q^(11/12))`
targets satisfy `|F_3(a)-q^2|<=epsilon q^2`. This does **not** prove the
statement at any prescribed singleton, and these product moments are not
the factorial occupancy moments `C_j` in Section 7.

### 8.4. Operator bounds on short, long, and prime-gap blocks

For the submatrix with **all** gaps `1<=d<=H<q`, (55) gives, for every
fixed `epsilon>0`,

\[
 \boxed{\quad
 \|T_{d\le H}\|_{\rm op}
 \ll_\epsilon qH^{1/2+\epsilon}+q^{3/4}H^{3/2}.\quad}   \tag{62}
\]

Indeed `B_H^t B_H<=A_H^t A_H=N_H` in the positive-semidefinite order.
Since `N_H` is nonnegative symmetric, its operator norm is at most its
largest row sum. By (55),

\[
 \sum_{e\le H}N_{de}\ll
 pH\tau(d)+p^{1/2}H^3,
\]

using `sum_(e<=H) gcd(d,e)<=H sum_(r|d) phi(r)/r<=H tau(d)` and the
standard divisor bound `tau(d)<<_epsilon d^epsilon`. Equation (62)
follows after adjusting `epsilon`. For example,
`||T_(d<=p^(1/3))||<<p^(5/4)`. At the opposite end, (59) gives

\[
 \|T_{q-M\le d<q}\|_{\rm op}
 \le\|T_{q-M\le d<q}\|_F\ll q^{1/2}M^{5/4}.           \tag{63}
\]

Thus both endpoint blocks have genuine power-saving norms for suitable
sublinear widths, but they leave the bulk of the gaps untreated.

There is a stronger near-isometry on a **prime-gap** block. Let
`P_D={ell<=D: ell is prime}`, `K=|P_D|`, with `2<=D<=p-2`.
For every prime `ell<p`, the divided-difference curve

\[
 H_\ell(X,Y)={P_\ell(X)-P_\ell(Y)\over X-Y}=0
\]

is geometrically irreducible. Consequently

\[
 \boxed{\quad
 \left\|q^{-2}T_{P_D}^*T_{P_D}-I_K\right\|_{\rm op}
 \ll {KD^2\over\sqrt p}.\quad}                            \tag{64}
\]

To prove irreducibility, use Burnside's prime-degree theorem: a transitive
permutation group of prime degree is either doubly transitive or a
subgroup of `AGL_1(ell)`; see the discussion in
`/corpus/src/1601.07316/KT16.tex`. For `ell>=5`, center the polynomial:

\[
 f(X)=X\prod_{j=1}^{(\ell-1)/2}(X^2-j^2)
     =X^\ell+AX^{\ell-2}+BX^{\ell-4}+\cdots.
\]

The geometric monodromy of `f(X)-t` is transitive of degree `ell`. Since
`p>ell`, its order divides `ell!` and the cover is tame. If it is not
doubly transitive, Burnside places it in `AGL_1(ell)`. A nonidentity
translation has index `ell-1`; an affine element with multiplier of order
`r>1` has one fixed point and index `(ell-1)(1-1/r)`. The sum of the
finite ramification indices minus one is `deg(f')=ell-1`. Therefore
either a single finite branch is totally ramified, or there are exactly
two finite branches, each with one unramified preimage and
`(ell-1)/2` simple ramified preimages.

In the first case `f=(X-u)^ell+b`; centering forces `u=0`, contrary to
`A!=0`. In the second case, for distinct branch values `b_1,b_2`,

\[
 (f-b_1)(f-b_2)=(X-u_1)(X-u_2)(f'/\ell)^2.
\]

The coefficients of `X^(2ell-1)` and `X^(2ell-2)` give
`u_1+u_2=0` and `u_1u_2=4A/ell`. The coefficient of `X^(2ell-4)` then
forces `2ell B=(ell-3)A^2`. But direct calculation gives

\[
 A=-{\ell(\ell^2-1)\over24},\qquad
 2\ell B-(\ell-3)A^2
 =-{\ell^2(\ell-3)(\ell-1)(\ell+1)(\ell+3)\over960},  \tag{65}
\]

which is nonzero modulo every prime `p>ell`: `ell+1` and `ell+3` are
even and less than `2p`, and `p>=7`. Thus the monodromy is doubly
transitive. Its point stabilizer is transitive on the other roots, which
is exactly the geometric irreducibility of `H_ell`. For `ell=2` the
quotient is a line; for `ell=3` it is the nonsingular conic
`X^2+XY+Y^2-1=0` after centering. This proves the claim.

For distinct prime degrees, the curve `P_ell(X)=P_m(Y)` is absolutely
irreducible by the coprime case of the lemma. On the diagonal there are
exactly two geometric components, `X=Y` and `H_ell=0`, which meet in at
most `ell-1` points. Thus their full-field counts are respectively
`p+O(D^2 sqrt(p))` and `2p+O(D^2 sqrt(p))`. Deleting `ell*m` zero-product
pairs and at most `ell+m` pairs using an excluded start `0`, and applying
(51), gives the entrywise form of (64); the operator norm is at most `K`
times the largest entry error.

At `D=floor(p^(1/6))`, the prime number theorem gives
`K asy p^(1/6)/log p` and the error in (64) is `O(1/log p)`. Hence every
one of these `K` singular values equals `(1+o(1))q`, and for fixed `k`,

\[
 \operatorname{tr}\big((T_{P_D}^*T_{P_D})^k\big)
 =Kq^{2k}(1+o(1)).                                        \tag{66}
\]

This is a polynomially growing block of the **actual** matrix, but
neither (64) nor (66) controls its other columns. The proof also covers
non-Morse reductions: for example at `(p,ell)=(29,5)` the centered
derivative is `5(X^2-16)^2`, yet the quotient is absolutely irreducible.
As a simple unconditional full-matrix lower bound, the gap-two column has

\[
 \|T_{\cdot,2}\|_2^2=q^2-2q-4\quad(p\ge5),\qquad
 \|T\|_{\rm op}\ge\sqrt{q^2-2q-4}=q-1-{5\over2q}+O(q^{-2}). \tag{67}
\]

For (67), the full equation `P_2(x)=P_2(y)` is the union of two lines
with `2p-1` points. Remove four zero-product pairs and three pairs with
an excluded start `0`, giving `N_22=2p-8`, then use (51).

### 8.5. Nonbacktracking walks and an explicit sharpness relaxation

Write `U=sum_(d,e)N_de^2`, `M=sum_d L_d^2`, and
`W(a)=sum_d L_d rho_d(a)`. Expanding (51) gives the exact subtraction

\[
 q^{-2}\operatorname{tr}((T^*T)^2)
 =U-{2\over q}\sum_a W(a)^2+{M^2\over q^2}.              \tag{68}
\]

The raw count `U` splits into strict nonbacktracking four-walks
`d!=e, a!=b`, the gap-backtracking term `sum_d E_d^2`, the
target-backtracking term `sum_a (sum_d rho_d(a)^2)^2`, and minus their
intersection `sum_(a,d)rho_d(a)^4`. Its principal background is
`M^2/q^2 asy q^4/9`. Merely showing `O(q^4)` raw or nonbacktracking
walks does not produce the power saving (53): the main term and the
mixed term in (68) must be handled with the necessary precision.

The following explicit **histogram relaxation**, not a factorial word,
shows that the scalar inputs used in (54), (58), and (60) cannot by
themselves improve the `5/3` operator exponent. Let `q` be sufficiently
large and even, `M_0=floor(sqrt(q))`, `K_0=floor(q^(5/6))`, and choose
`K_0` gaps in `[q/4,q/2]`. In each selected column distribute its exact
length `L_d=q-d` as evenly as possible among the **same** `M_0` targets.
In every other column put one count on each of `L_d` targets and zero
elsewhere. These nonnegative integer histograms satisfy

\[
 \begin{gathered}
 \sum_a\widetilde\rho_d(a)=L_d,\quad
 \widetilde\rho_d(a)\le d,\quad
 \sum_a\widetilde\rho_d(a)^2\ll L_d^{3/2}\quad(\text{each }d),\\
 \sum_{d,a}\widetilde\rho_d(a)^2\ll q^{7/3},\quad
 \max_a\widetilde R(a)\ll q^{4/3},\quad
 \sum_a\widetilde R(a)^2\ll q^{19/6}.
 \end{gathered}                                           \tag{69}
\]

They also obey the numerical upper bound (54) for every prefix `H`:
before the selected gaps all entries are at most 1, and once `H>=q/4`
the `p^(1/2)H^4` term dominates `sum_a tilde R(a)^2`. The formal symmetric
quotient count `q 1_(a=1)+tilde R(a)+tilde R(a^(-1))` has squared sum
`O(q^(19/6))` as well, although it need not come from a common word.

Let `tilde T` be the nonprincipal Fourier matrix of these histograms.
Testing its centered physical matrix against the normalized indicators
of the `M_0` targets and `K_0` selected gaps gives

\[
 \|\widetilde T\|\gg
 \sqrt q\,q\sqrt{K_0/M_0}\asymp q^{5/3}.
\]

The preceding trace argument gives the matching upper bound. Moreover,
strict nonbacktracking four-walks from the selected rectangle contribute
`asymp K_0^2 M_0^2 q^2=asymp q^(14/3)`. Thus even higher trace powers
cannot improve the exponent from just these aggregate constraints. This
relaxation does not impose the cross-gap factorial product identities,
full Costas, Wilson reflection, or even the existence of a single
underlying prefix word; it is **not** a counterexample for factorials.

Section 6 gives a different, much more structured cyclic word with
`sum_(d,a) tilde rho_d(a)^2=O(q^2)` and `||tilde T|| asy q^(3/2)`.
In that word (43)--(44) also imply the optimal-order product energy
`q^(-1)sum_chi |tilde S_chi|^4=O(q^3)`. Therefore even those two optimal
scalar averages alone cannot force a power saving below `q^(3/2)`; that
model fails full Costas. To reach (53), or the weaker marked estimate in
(4), one needs additional correlation information in the actual ordered
factorial gaps, not an average-over-target substitution.

## Verification and local references

The following are independent finite error checks, not proofs of any
asymptotic statement:

* `OPENBLAS_NUM_THREADS=1 python3 Submission/check_multidimensional_large_sieve_478.py`
  checks all Costas/Jacobi entries and singular values for odd primes
  `5<=p<=31`,
  weighted bounds, transfer-product isometries, permutation conjugacy,
  sparse and multilinear estimates, (4), (7), (10), (13)--(16), and
  actual gap-matrix singular values through `p=1009`.
* `OPENBLAS_NUM_THREADS=1 python3 Submission/check_trace_moment_operator_478.py`
  verifies the exact centered Gram/trace, quotient-energy, product-triple
  variance, block-Cauchy, gap-window, finite incidence, and nonbacktracking
  identities for all primes `5<=p<120` and also `p=197,401`. It independently
  checks the histogram relaxation at `q=32768`.
* `OPENBLAS_NUM_THREADS=1 sage Submission/check_trace_moment_geometry_478.sage`
  verifies the coefficient identity (65) symbolically, certifies 35 finite
  prime-gap quotient examples and 33 coprime-degree curve examples over all
  relevant finite extensions, checks 324 further component caps, and checks
  the non-Morse example `(p,ell)=(29,5)`. These finite factorizations do not
  replace the general component and monodromy proofs.
* `OPENBLAS_NUM_THREADS=1 python3 Submission/check_hyper_kloosterman_478.py`
  checks (36)--(39), including degenerate coefficients, for small primes.
* `OPENBLAS_NUM_THREADS=1 sage Submission/check_bose_collision_model_478.sage`
  checks (40)--(46), the gap-category bounds, lag-one and all-target
  failures, and examples through `r=97`; it also checks the all-target
  energy and core multiplicity bounds through `r=97`.

As a numerical illustration only, `||T||/q` is approximately `1.8207`,
`2.0696`, `1.9902`, and `2.0210` at `p=101,197,401,1009`; these data do
not bound the norm for large primes. For the baseline second moment and
individual character bounds see Garaev--Luca--Shparlinski,
*Character Sums and Congruences with n!* (`/corpus/src/math_0403422/`),
and the local investigations cited above. `Submission/Spec.lean` has
SHA-256 `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`,
unchanged from before this work.
