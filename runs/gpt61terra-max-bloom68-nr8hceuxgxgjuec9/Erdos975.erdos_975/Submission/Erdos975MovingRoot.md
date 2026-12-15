# Erdős 975: a moving-root estimate that applies, and its limit

`Spec.lean` is untouched. This note gives unconditional **mathematical**
consequences of standard published results; the analytic arguments below are
not Lean theorems. `Erdos975CutoffSmoothing.lean` kernel-checks the finite
pairing, cutoff-smoothing, and sparse-discrepancy identities used below,
without depending on the admitted conjecture. The subsequent note
`Erdos975SquareRoot.md` uses the actual `sqrt(f(n))` hyperbola to reduce the
cubic obstruction from moduli up to `x^2` to moduli up to `x^{3/2}`; its
exact hyperbola and fixed-band comparison is kernel-checked in
`Erdos975Hyperbola.lean`.

## 1. Inputs and a uniform moving-endpoint lemma

Let `f in Z[X]` be primitive and irreducible of degree `g >= 2`, with
positive leading coefficient `a`. It has no integral root. Put

\[
 \rho(q)=\#\{1\le r\le q:f(r)\equiv0\pmod q\},\qquad
 F_q(U)=\#\{1\le n\le U:q\mid f(n)\}.
\]

We use these established inputs:

* For some `kappa>0` and `C=C_f>0`,
  \(\sum_{q\le y}\rho(q)=Cy+O_f(y^{1-\kappa})\), and hence
  \[
    H(y):=\sum_{q\le y}\rho(q)/q
       =C\log y+B_f+O_f(y^{-\kappa}).                  \tag{1.1}
  \]
  The root count is `rho(q) <<_{f,eps} q^eps`. Ford--Qian,
  `/corpus/src/1910.02832/1910.02832.tex`, Lemmas 2.1 and 2.2
  (lines 228--236 and 278--300), states the underlying results; partial
  summation gives the second formula. The positive residue is also
  \(C=\prod_p(1-p^{-1})\sum_{j\ge0}\rho(p^j)p^{-j}\), with the
  product ordered by primes.
* Hooley's theorem gives, for each **fixed** nonzero integer `h`,
  \[
    \sum_{q\le y}\sum_{\substack{1\le r\le q\\f(r)=0\ (q)}}
       e(hr/q)=o_f(y).                                  \tag{1.2}
  \]
  This is stated in `/corpus/src/2003.13100/2003.13100.tex`,
  Theorem 1 and the Weyl-sum restatement in Section 2; see also
  `/corpus/src/2003.12965/2003.12965.tex`, Section 5.1. It concerns
  **root-weighted** aggregate equidistribution, not normalized counts per
  modulus.
* Martin--Sitar's moving-target Erdős--Turán inequality is Theorem 2 in
  `/corpus/src/0903.1834/0903.1834.tex`, lines 45--66. It bounds the
  discrepancy for intervals whose endpoints depend on the ordered points,
  using the total endpoint variation modulo 1 and maximum **partial** Weyl
  sums. We use it with a fixed truncation parameter before taking the limit.

These inputs imply the following useful estimate, with uniformity over an
entire family of moving endpoints.

**Lemma 1 (uniform moving roots).** Fix `K>0`. For integer `x -> infinity`,

\[
 \sup_{\substack{1\le B\le Kx\\
                   0\le U_1\le U_2\le\cdots\le U_B\le x}}
 \left|\sum_{q\le B}\left(F_q(U_q)-\frac{U_q\rho(q)}q\right)\right|
       =o_{f,K}(x),                                    \tag{1.3}
\]

where the `U_q` are integers. This is much stronger than summing the
individual `O(rho(q))` errors, but it is restricted to `q <= Kx`.

*Proof.* The complete-class formula gives individual error at most
`rho(q)`. The moduli `q <= epsilon*x` therefore contribute at most
`O_f(epsilon*x)+o_f(x)`. For the remaining moduli order all roots `r/q`
by increasing `q`. Write `t_q=U_q/q` and `b_q={t_q}`. Apart from the
finitely many `q | f(0)`, the discrepancy is the moving-target discrepancy
for the interval `[0,b_q]`, repeated for every root modulo `q`.

The variation modulo 1 of these endpoints is at most the variation of
`t_q`. For `Q=ceil(epsilon*x)`, monotonicity of `U_q` gives
\[
 \sum_{Q\le q<B}|t_{q+1}-t_q|
 \le\sum_{Q\le q<B}\frac{U_{q+1}-U_q}{q+1}
   +\sum_{Q\le q<B}\frac{U_q}{q(q+1)}
 \le 2/\epsilon+o(1).                                 \tag{1.4}
\]
The real-variation bound (1.4) is kernel-checked as
`Erdos975Variation.moving_endpoint_total_variation`. Skipping moduli with no
roots only decreases this variation by the triangle inequality. The number of root points is `O_{f,K}(x)`. For each
fixed `h`, (1.2) also gives a maximum partial Weyl sum `o_{f,K}(x)`:
partial sums ending within a single modulus introduce at most
`max_{q<=Kx} rho(q)=o(x)`. Apply the cited inequality with fixed `H`.
The large-modulus discrepancy is at most `O_{f,K}(x/H)+o_{f,K,epsilon,H}(x)`,
**uniformly in `B` and all the endpoints**. Let `x -> infinity`, then
`H -> infinity`, then `epsilon -> 0`. This proves (1.3). No growing-frequency
or shrinking-target estimate was used.  □

For any fixed `W in C^1([0,1])`, the same argument and summation by parts
give the weighted version, uniformly in the same `B,U_q`:
\[
 \sum_{q\le B}\left(\sum_{\substack{n\le U_q\\q\mid f(n)}}W(n/x)
  -\frac{x\rho(q)}q\int_0^{U_q/x}W(t)\,dt\right)=o_{f,K,W}(x). \tag{1.5}
\]
To see the uniformity directly, write
`W(n/x)=W(1)-integral_{n/x}^1 W'(t)dt` and use (1.3) for the monotone
endpoints `min(U_q,floor(t*x))`; the floor changes the expected sum by at
most `O_W(sum rho(q)/q)=O_W(log x)`. Finitely many nonpositive values of
`f(n)` can be omitted from these sums at total cost `O_f(1)`: each is nonzero
and has only finitely many divisors.

## 2. Uniform second-order switching and smoothing

Now suppose `g >= 3`. For integer `x` large, `1 <= B <= x`, set
`L_B=floor(f(x)/B)` and, summing only over positive values of `f(n)`, define
\[
 \begin{aligned}
 S_W(x)&=\sum_{n\le x}W(n/x)\tau(f(n)),\\
 A_{B,W}(x)&=\sum_{n\le x}W(n/x)\#\{d\mid f(n):d\le B\},\\
 T_{B,W}(x)&=\sum_{B<q\le L_B}\sum_{\substack{n\le x\\q\mid f(n)}}W(n/x),\\
 I_W&=\int_0^1 W(t)\,dt,\qquad
 J_W=\int_0^1 W(t)\log(1/t)\,dt.
 \end{aligned}
\]
The condition `f(n)>0` is also implicit in `T`; the difference from using
all `n` is `O_f(1)`. For `x` large, `f(n) <= f(x)` on `1<=n<=x` after
the harmless initial terms.

**Theorem 2 (all cutoffs, including weighted inputs).** Uniformly over
`B=B(x)` such that `B -> infinity` and `B <= x`,
\[
 \boxed{\begin{aligned}
 A_{B,W}(x)&=xI_W(C\log B+B_f)+o(x),\\
 T_{B,W}(x)&=S_W(x)-2CI_Wx\log B+(gCJ_W-2B_fI_W)x+o(x).
 \end{aligned}}                                                \tag{2.1}
\]
The `o(x)` is uniform on each range `B_0(x) <= B <= x` with
`B_0(x)->infinity`; constants depend only on `f,W`. Define the signed
root-density discrepancy
\[
 E_{B,W}(x)=T_{B,W}(x)-xI_W\sum_{B<q\le L_B}\frac{\rho(q)}q.
\]
Then, uniformly in the same range,
\[
 \boxed{E_{B,W}(x)=S_W(x)-gCI_Wx\log x+
       (gCJ_W-2B_fI_W-CI_W\log a)x+o(x).}              \tag{2.2}
\]
In particular, `E_{B,W}-E_{B',W}=o(x)` for **all** such `B,B'`. If
`w_x(B)>=0` is any probability distribution supported in the range,
\[
  \sum_B w_x(B)E_{B,W}(x)=E_{x,W}(x)+o(x).             \tag{2.3}
\]
So averaging this family of cutoffs does not automatically cancel the
missing error; estimating the averaged discrepancy is equivalent, to this
precision, to estimating the original one. This does not rule out more
sophisticated bilinear or `n`-dependent smoothing.

*Proof.* The first part of (2.1) follows from (1.5) with `U_q=x` and (1.1).
For a positive integer `m`, let
\[
 O_B(m)=\#\{r\mid m:r\le B,\ m/r\le B\},\qquad
 C_{B,L}(m)=\#\{r\mid m:r\le B,\ B<m/r\le L\}.
\]
Divisor complementation and inclusion-exclusion give the **exact** identity
\[
 \tau(m)+O_B(m)+C_{B,L}(m)
  =2\#\{r\mid m:r\le B\}+\#\{B<q\le L:q\mid m\},              \tag{2.4}
\]
provided `m < B(L+1)`. This holds even when `m <= B^2`.
`Erdos975CutoffSmoothing.fixed_band_inclusion_exclusion` and
`weighted_input_fixed_band` prove the finite and weighted identities in Lean.

The overlap contributes `o(x)`, uniformly for `B<=x`: it can occur only
when `f(n)<=B^2`, hence `n <<_f B^(2/g)+1`; use the elementary divisor bound
and choose its exponent so the resulting power is strictly less than 1.
The switching correction equals, up to `O_f(1)`,
\[
 \sum_{r\le B}\sum_{\substack{n\le x,\ r\mid f(n)\\
                   Br<f(n)\le f(x)r/B}} W(n/x).          \tag{2.5}
\]
On the eventually increasing branch of `f`, both endpoints in `n` are
nondecreasing in `r`, so (1.5) applies. Uniformly for `r<=B<=x`, the upper
endpoint is
\[
 U_r=x(r/B)^{1/g}+O_f(1),
\]
while the lower endpoint is `O_f((Br)^(1/g)+1)`. The expected lower
endpoint contributes `O_f(B^(2/g)+log B)=o(x)`; rounding the upper contributes
`O_f(log B)`. Thus (2.5) is
\[
 x\sum_{r\le B}\frac{\rho(r)}r
       \int_0^{(r/B)^{1/g}}W(t)\,dt+o(x).
\]
The root mean and a tail bound from partial summation show that the last
sum tends, as `B->infinity`, to
\[
 C\int_0^1\frac{1}{v}\int_0^{v^{1/g}}W(t)\,dt\,dv
 =gC\int_0^1W(t)\log(1/t)\,dt=gCJ_W.                 \tag{2.6}
\]
This convergence is uniform for `B>=B_0(x)->infinity`. Insert the overlap
and switching estimates into (2.4). Finally (1.1),
`log f(x)=g log x+log a+o(1)`, and `L_B=floor(f(x)/B)` give (2.2).
Equation (2.3) follows from the uniform `o(x)` in (2.2).  □

A diagonal alternative can also be compared to second order. Set
\[
 A_{\rm diag,W}=\sum_{n\le x}W(n/x)\#\{d\mid f(n):d\le n\},\qquad
 M_{\rm diag,W}=\sum_{n\le x}W(n/x)\#\{d\mid f(n):n<d<f(n)/n\}.
\]
Apply (1.5) with `B=x` and `U_q=q-1`, then use the root mean. This yields
\[
 A_{\rm diag,W}=CI_Wx\log x+(B_fI_W-CJ_W)x+o(x),          \tag{2.7}
\]
and exact diagonal pairing gives
\[
 \boxed{T_{x,W}-M_{\rm diag,W}=(g-2)CJ_W x+o(x).}          \tag{2.8}
\]
Thus the two middle decompositions are not merely `O(x)`-close: their
second-order difference is explicit. For the checked eligible cubic
`f=X^3-X-1`, with `W=1`, this difference is `C_f*x+o(x)`.

## 3. A complete two-term quadratic consequence

The moving-root lemma also recovers a known case of the problem and gives an
independent constant check. For any fixed `lambda>0` and `A>0`, Hooley's
root equidistribution and the root mean imply
\[
 \#\{(n,q):1\le n\le x,\ q\mid f(n),\ |q-\lambda n|\le A\}=o(x).
                                                                  \tag{3.1}
\]
Indeed, the moduli `q<=epsilon*x` contribute `O_{f,A,lambda}(epsilon*x)`:
for each root class there are only `O_{A,lambda}(1)` possible `n` in the
fixed-length interval. For `q>epsilon*x`, the normalized root `n/q` is
within `O(1/x)` of `1/lambda` modulo 1. Hooley bounds the number in any
fixed neighborhood of this point by `O(delta*x)+o(x)`; first let `x` tend
to infinity, then `delta,epsilon` tend to zero.

Let now `g=2` and `lambda=sqrt(a)`. Since
`sqrt(f(n))=lambda*n+O_f(1)`, divisor pairing, including the square term,
and (3.1) show that `S_W` differs by `o(x)` from twice the count with
`d<=lambda*n`. Use (1.5) with `B=floor(lambda*x)` and
`U_q=ceil(q/lambda)-1`; `K` is any fixed number exceeding `lambda`. The
root mean evaluates the moving lower endpoint. The result is
\[
 \boxed{S_W(x)=2CI_W x\log x+
   2\bigl(B_f I_W+C I_W\log\sqrt a-CJ_W\bigr)x+o(x).}  \tag{3.2}
\]
For `W=1` this is
\[
 \sum_{n\le x,\ f(n)>0}\tau(f(n))
   =2Cx\log x+2(B_f+C\log\sqrt a-C)x+o(x).
\]
This is not a claim of novelty for the classical quadratic problem; it is a
check that the moving-target estimate is genuinely applicable and that the
lower endpoint has been retained. Linear polynomials are handled by the
ordinary elementary hyperbola method, giving `C_f*x*log x+O_f(x)`.

## 4. The irreducible cubic obstruction

For the Lean-checked admissible `f(n)=n^3-n-1`, put
\[
 T(x)=\sum_{x<q\le x^2-2}\#\{1\le n\le x:q\mid n^3-n-1\}.
\]
Its small-root constant is `C=C_f>0`. Taking `W=1`, `B=x` in (2.1),
\[
 \boxed{S(x)=2Cx\log x+T(x)+(2B_f-3C)x+o(x).}             \tag{4.1}
\]
Thus the original *existence-only* limit for this cubic is equivalent to
existence of `T(x)/(x log x)`; if that limit is `v`, the desired constant
is `2C+v>0`. It is **not necessary** to assume the locally predicted value
`v=C`. More generally, for degree `g>=3`, the signed `E_{x,1}/(x log x)`
need only have a finite limit; showing it tends to zero would give the
stronger, prescribed constant `gC`.

There is an explicit quantitative obstruction to an absolute-error
strategy. Fix `1<u<v` and write
`N_q=F_q(x)`, `lambda_q=x*rho(q)/q` on `x^u<q<=x^v`. Then
`max lambda_q << x^{-delta}` for some `delta>0`. Since `N_q` is an integer,
for `0<=lambda_q<=1` the exact identity is
\[
 |N_q-\lambda_q|=N_q+\lambda_q-2\lambda_q\mathbf1_{N_q>0}.
\]
The divisor bound gives `sum N_q << x^(1+epsilon)`, so the total correction
is `o(x)` after choosing `epsilon<delta`. By (1.1),
\[
 \boxed{\sum_{x^u<q\le x^v}|N_q-\lambda_q|
       =\sum_{x^u<q\le x^v}N_q+C(v-u)x\log x+o(x).}      \tag{4.2}
\]
Therefore an `o(x log x)` sum of *absolute* errors is actually impossible.
The exact finite identity and its general sparse upper/lower bounds are
kernel-checked in `Erdos975CutoffSmoothing.lean`.

One precise **sufficient but unproved** Fourier route follows from the
same Martin--Sitar inequality. For `x<=Q`, set
\[
 R_f(h;q)=\sum_{r\bmod q:f(r)=0(q)}e(hr/q),\quad
 M_Q(h)=\max_{Q<t\le2Q}\left|\sum_{Q<q\le t}R_f(h;q)\right|
              +\max_{Q<q\le2Q}\rho(q).
\]
For every `Q<V<=2Q` and `H>=1`, ordering the roots by `q` and using target
`[0,x/q]` gives
\[
 \left|\sum_{Q<q\le V}\!\left(N_q-\frac{x\rho(q)}q\right)\right|
 \ll_f \frac Q{H+1}+\sum_{h\le H}
       \left(1+\frac{hx}{Q}\right)
       \left(\frac1{H+1}+\frac1h\right)M_Q(h).             \tag{4.3}
\]
The variation of `x/q` on the block is `O(x/Q)`. Thus an `o(x)` right-hand
side uniformly in the `O(log x)` dyadic blocks up to `f(x)/x` would prove
the **stronger** prediction `E_{x,1}=o(x log x)`. This is only a sufficient
condition, not something established here. For example take
`H=ceil((Q/x) log x)`; an overly strong sufficient condition is
`M_Q(h)=o(x/log x)` uniformly up to that `H`. In the cubic top block
`Q~x^2`, this asks for frequencies up to `~x log x` and errors at the
`x` scale, whereas Hooley gives only `o(Q)` for each **fixed** `h`.

Kowalski--Soundararajan's `/corpus/src/2003.12965/2003.12965.tex`, Theorem 1,
controls a different, normalized per-modulus discrepancy and yields at most
logarithmic macroscopic savings; Section 5.1 explicitly distinguishes it
from Hooley's root-weighted measures. Welsh's
`/corpus/src/1809.05211/draft3.tex` large sieve is for `X^3-2` and two root
coordinates; its projected bound gives no nontrivial control in the
frequency range `H=o(Q)` needed here. The fine-scale theorem of
Marklof--Welsh, `/corpus/src/2105.02854/roots_pair_correlation.tex`, is for
quadratic congruences and intervals with a **random** center, not the fixed
shrinking target at zero for this cubic. Ford--Qian's divisor-in-an-interval
results count presence rather than multiplicity and only have lower endpoint
`y<=x^(1-delta)`. None supplies (4.3) at the `x` scale for cubic large
moduli, nor an existence-only replacement.

## 5. Verification scope

* `lake build Submission.Erdos975CutoffSmoothing Submission.Erdos975Variation`
  checks (2.4), its weighted input and cutoff-average versions, the finite
  identity behind (4.2), and the deterministic variation bound (1.4).
  The printed axioms are `propext`, `Classical.choice`, and `Quot.sound`;
  there is no `sorryAx` in those lemmas. The cited analytic inputs and
  deductions (1.3)--(4.3) are not formalized in Lean.
* `python3 Submission/erdos975_cutoff_checks.py` checks finite pointwise,
  weighted, two-cutoff, monotone-variation, and discrepancy identities.
* Direct integer-root enumeration up to `x=100000` for `X^3-X-1` was used
  as a sanity check: at `B=x` the measured small-root error divided by `x`
  is about `0.000623`, and the switch divided by `x` is `0.8305`, consistent
  with the limiting `3C_f` (approximately `0.85485`) and slowly vanishing
  overlap. Separate checks for `X^2+1` and `2X^2+1` verified the finite
  hyperbola and moving-cutoff relations through `x=20000`. Reproducible
  programs are `erdos975_moving_checks.cpp` and
  `erdos975_quadratic_checks.cpp`; these computations do not prove any
  asymptotic.
* No proof or disproof of the cubic limit, or of the full specification, was
  obtained. The root-mean, Hooley, and moving-target results are cited, not
  silently promoted to a large-modulus estimate.
