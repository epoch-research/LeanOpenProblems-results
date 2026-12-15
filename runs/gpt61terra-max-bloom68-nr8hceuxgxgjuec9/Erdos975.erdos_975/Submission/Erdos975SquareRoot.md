# Erdős 975: the actual square-root hyperbola and a shorter frequency target

This note continues `Erdos975MovingRoot.md`. It does **not** prove the open
cubic limit. Its analytic statements are mathematical consequences of the
published root estimates cited there, not Lean theorems. The point is that
using the literal divisor-hyperbola cutoff leaves a substantially shorter
large-modulus range than the fixed-band reduction.

Let `f in Z[X]` be primitive irreducible of degree `g>=3` with positive
leading coefficient `a`. Let `rho(q)`, `F_q(U)`, `C=C_f>0`, and `B_f` be as
in `Erdos975MovingRoot.md`. We take `x` to be a sufficiently large positive
integer; finitely many nonpositive values of `f(n)` are omitted throughout.
Write

\[
 S(x)=\sum_{1\le n\le x,\ f(n)>0}\tau(f(n)),\qquad
 Y=\lfloor\sqrt{f(x)}\rfloor.
\]

On the eventual positive increasing branch, let `psi(q)` be the real solution
of `f(t)=q^2`, and put `U(q)=ceil(psi(q))-1`. For `x<q<=Y`, this branch is
relevant and `0<=U(q)<=x` once `x` is large. Define the **actual upper half of
the hyperbola**

\[
 R_f(x)=\sum_{x<q\le Y}\Bigl(F_q(x)-F_q(U(q))\Bigr).
                                                              \tag{H1}
\]

Equivalently, it counts pairs `n<=x`, `q|f(n)`, `x<q<=sqrt(f(n))`.
The equivalence is exact for all sufficiently large `x`: an initial
nonpositive or nonmonotone `f(n)` is fixed, nonzero, and is not divisible by
any `q>x` eventually.

## 1. Square values are a density-zero boundary

The number `Q_f(x)` of positive square values `f(n)`, `n<=x`, is `o(x)`.
This also holds for perfect `k`th powers with any fixed `k>=2` and uses no
hypothesis about the missing large-modulus discrepancy. For completeness:

For every sufficiently large prime `p` not dividing the discriminant or
leading coefficient, all `rho(p)` roots are simple. Each root modulo `p`
has exactly one lift to a root modulo `p^2`, so exactly
`rho(p)(p-1)` residue classes modulo `p^2` have `v_p(f(n))=1`. None can
produce a square (or a perfect `k`th power). For any fixed finite set `P` of
such primes, the Chinese remainder theorem gives

\[
 \limsup_{x\to\infty}\frac{Q_f(x)}x
 \le\prod_{p\in P}\left(1-\frac{\rho(p)(p-1)}{p^2}\right).
\]

Ford--Qian's prime-root Mertens formula,
`/corpus/src/1910.02832/1910.02832.tex`, lines 278--287, gives
`sum_{p<=z} rho(p)/p = log log z+O_f(1)`. Hence the product tends to zero as
`P` increases. Take `x->infinity` for each fixed `P`, then `P` increasing.
No uniformity of the CRT error in `P` is used.

## 2. Exact splitting and the signed root target

The pointwise hyperbola identity is

\[
 \tau(m)=2\#\{d\mid m:d^2\le m\}-\mathbf 1_{m\text{ square}}
 \qquad(m>0).                                                 \tag{H2}
\]

Let `A_x` count divisors `d<=x` of the positive `f(n)` with `n<=x`. The
small divisors `d<=x` that do not belong to the lower half of the hyperbola
force `0<f(n)<x^2`; their total number is `o(x)`, by the elementary divisor
bound and `n <<_f x^{2/g}+1`. The moving-root theorem (1.3) in the companion
note and its root mean give

\[
 A_x=Cx\log x+B_f x+o(x).
\]

Together with (H1), (H2), and the square-value lemma,

\[
 \boxed{S(x)=2Cx\log x+2R_f(x)+2B_fx+o(x).}                  \tag{H3}
\]

Define the local-density main term and its **signed** error by

\[
 M_f(x)=\sum_{x<q\le Y}\frac{\rho(q)}q\bigl(x-U(q)\bigr),\qquad
 \Delta_f(x)=R_f(x)-M_f(x).
\]

The root-count mean evaluates `M_f` to second order:

\[
 \boxed{M_f(x)=\frac{g-2}{2}Cx\log x+
        \frac C2(\log a-g)x+o(x).}                            \tag{H4}
\]

Indeed `U(q)=a^{-1/g}q^{2/g}+O_f(1)` uniformly for `q>x`. Partial summation
of `sum_{q<=z}rho(q)=Cz+O_f(z^{1-kappa})` gives

\[
 \sum_{x<q\le Y}\frac{\rho(q)U(q)}q
   =a^{-1/g}\frac{gC}{2}Y^{2/g}+o(x)
   =\frac{gC}{2}x+o(x),
\]

where the subtracted lower endpoint is `O_f(x^{2/g})=o(x)` and the rounding
cost is `O_f(log x)`. The remaining term is
`x(H(Y)-H(x))=Cx[(g/2-1)log x+(1/2)log a]+o(x)`.
Thus

\[
 \boxed{S(x)=gCx\log x+
        (2B_f+C\log a-gC)x+2\Delta_f(x)+o(x).}                \tag{H5}
\]

Consequently the specified limit exists for this `f` **if and only if**
`R_f(x)/(x log x)` has a finite limit, equivalently
`Delta_f(x)/(x log x)` has a finite limit. It need not be zero. If the first
limit is `r`, the positive constant in the specification is `2C+2r`.
Proving `Delta_f=o(x log x)` would establish the stronger prediction `gC`,
but (H5) does not assume it.

The absolute-error obstruction also survives this shorter hyperbola range.
Fix `1<u<v<g/2`, and on `x^u<q<=x^v` put
`N_q=F_q(x)-F_q(U(q))` and `lambda_q=(x-U(q))rho(q)/q`. Then

\[
 \boxed{\sum_{x^u<q\le x^v}|N_q-\lambda_q|
  =\sum_{x^u<q\le x^v}N_q+C(v-u)x\log x+o(x).}                \tag{H5a}
\]

Indeed `max lambda_q << x^{-delta}` for some `delta>0`, and `N_q` is an
integer, so the absolute-value identity in the companion note gives the left
side as `sum N_q+sum lambda_q-2 sum_{N_q>0}lambda_q`. The final sum is
`o(x)` using `sum N_q<<x^{1+epsilon}` and choosing `epsilon<delta`. The root
mean gives `sum x rho(q)/q=C(v-u)x log x+o(x)`; the lower endpoints cost
`sum U(q)rho(q)/q << x^{2v/g}+log x=o(x)`. Hence even on the literal
hyperbola, a sum of individual absolute errors cannot be `o(x log x)`.

For the Lean-checked irreducible cubic `f(n)=n^3-n-1`, (H1) only involves

\[
 x<q\le\lfloor\sqrt{x^3-x-1}\rfloor\asymp x^{3/2},
 \quad q\mid n^3-n-1,\quad q^2\le n^3-n-1.
\]

This is a concrete obstruction in a smaller range than the fixed band
`x<q<=x^2-2`. There is even an exact finite comparison. For `m>0` and
`m<B(L+1)`, let `C_{B,L}(m)` be the switching count in the companion note.
Then

\[
 \begin{aligned}
 &\#\{d\mid m:B<d\le L\}+
     \mathbf1_{m=\square,\ \sqrt m>B}\\
 &\qquad=2\#\{d\mid m:B<d\le\sqrt m\}+C_{B,L}(m).           \tag{H6a}
 \end{aligned}
\]

This follows by pairing the divisors in the band; the square on the diagonal
is the only fixed point. `Erdos975Hyperbola.band_hyperbola_exact` and
`sum_band_hyperbola_exact` kernel-check it for arbitrary finite families,
including `m=0` in the natural-divisor convention. If `T(x)` is the
fixed-band count of `Erdos975MovingRoot.md` (4.1), then (H6a), the
`gCx+o(x)` switching estimate, and the square-value lemma give

\[
 \boxed{T(x)=2R_f(x)+3Cx+o(x),\qquad
        E_{x,1}(x)=2\Delta_f(x)+o(x).}                         \tag{H6}
\]

More generally replace `3C` by `gC` in the first identity. These are
consequences of exact pairing, the moving-root and root-mean estimates, and
the square-value boundary above—not a large-modulus estimate. For this
cubic, (H4) is `M_f=(C/2)x log x-(3C/2)x+o(x)`.

### An exact geometric/bilinear reformulation of the cubic target

The special identity `f(n)+1=n(n-1)(n+1)` converts each pair counted by
`R_f(x)` into a determinant-minus-one point. Put `k=f(n)/q` and divide
`q=an+r`, `k=bn+s` with `1<=r,s<n`; the remainders cannot be zero because
`f(n)=-1 mod n`. Then `rs+1=nt` with `1<=t<n`, and direct expansion gives

\[
 n(n-ab)=as+br+t+1.                                            \tag{H6b}
\]

Conversely these equations imply `(an+r)(bn+s)=n^3-n-1`. Thus `R_f(x)` is
exactly the number of integer tuples satisfying

\[
 \begin{gathered}
 2\le n\le x,\quad a,b\ge1,\quad 1\le r,s,t<n,\\
 rs+1=nt,\quad n(n-ab)=as+br+t+1,\quad x<an+r\le bn+s.
 \end{gathered}                                                \tag{H6c}
\]

The half-hyperbola condition yields `a^2<n`; the equations also force
`ab<n<=ab+a+b`. The algebraic equivalence and cell bound are kernel-checked
in `Erdos975Farey.lean`. In normalized coordinates `u=r/n,v=s/n` and
`h=n-ab`, the extra equation is
`av+bu+uv=h-1/n-1/n^2` on the modular-inverse points `rs=-1 mod n`. A strip
of radius `1/(3n)` about this curve is an exact test, since the displayed
values on those points are spaced in multiples of `1/n`; its area is
`O(1/n)`. An area heuristic would predict only `O(1)` points per cell.
Generic single-modulus Kloosterman errors are much larger, so this is an
explicit possible cross-modulus/bilinear target, not a proof of its
asymptotic count.

## 3. What uniform root estimate would close the shorter range?

Let `R_f(h;q)` and `M_Q(h)` be the complete and maximal partial root Weyl
sums in (4.3) of the companion note. For a dyadic block
`x<=Q<V<=min(2Q,Y)`, the hyperbola count selects normalized roots in the
interval

\[
 [\psi(q)/q,\,x/q].
\]

Its upper endpoint decreases in `q`. Its lower endpoint also decreases
for large `q`: writing `t=psi(q)`, it is `t/sqrt(f(t))`, whose derivative
has the sign of `2f(t)-t f'(t)<0` for `g>2` and large `t`. Both endpoints
lie in `[0,x/Q]`, so their combined variation on the block is `O(x/Q)`.
The discrepancy between using `psi(q)` and the integer `U(q)` in the
expected count contributes only `O_f(1)` per block, since
`sum_{Q<q<=2Q}rho(q)/q=O_f(1)`. Martin--Sitar's inequality therefore gives

\[
 \begin{aligned}
 &\left|\sum_{Q<q\le V}\left(F_q(x)-F_q(U(q))-
                     \frac{(x-U(q))\rho(q)}q\right)\right|\\
 &\qquad\ll_f \frac Q{H+1}+
 \sum_{1\le h\le H}\left(1+\frac{hx}{Q}\right)
       \left(\frac1{H+1}+\frac1h\right)M_Q(h)+O_f(1).          \tag{H7}
 \end{aligned}
\]

As a precise **sufficient, unproved** target, let `Q` run through the
`O(log x)` dyadic blocks from `x` to `Y`, and put
`H_Q=ceil((Q/x)log x)`. If the sum, over these blocks, of the weighted Weyl
terms on the right of (H7) is `o(x log x)`, then (H5) gives the stronger
asymptotic `S(x)~gCx log x`. For example the stronger uniform bound

\[
 M_Q(h)=o(x/\log x)\quad(1\le h\le H_Q)                       \tag{H8}
\]

would suffice, but neither (H8) nor the weighted aggregate is proved here.
The `Q/(H_Q+1)` terms sum to `O(x)`. In the cubic the largest relevant
frequency is now `H_Q << x^{1/2} log x`, instead of `x log x` for the fixed
band reaching `x^2`. Hooley's fixed-frequency `o(Q)` estimate is still too
weak at `Q~x^{3/2}`; the published estimates discussed in the companion note
do not supply (H7) at the `x` scale. For `Q<=Kx` with fixed `K`, on the other
hand, the moving-root theorem in that note does yield `o(x)` for these
blocks, using the two monotone endpoints `U(q)` and `x`.

All of (H1)--(H8) are analytic reductions or conditional criteria; the
remaining signed aggregate and the original general theorem are open here.
The exact identities (H2), the fixed-cutoff hyperbola decomposition, and
(H6a) are kernel-checked without `sorryAx` in
`Submission/Erdos975Hyperbola.lean`. The square-value sieve, asymptotic
estimates, and Fourier criterion are not Lean-formalized. Run
`python3 Submission/erdos975_hyperbola_checks.py` for exact finite sanity
checks, including the cubic tuple bijection through `n=100`. The independent
`erdos975_hyperbola_numeric.cpp` enumerates cubic root densities and factor
pairs: for example at `x=1000` it gives `R=654`, `T=2040`, and switching
count `732`, verifying (H6a) in that finite case. These computations are not
evidence of an asymptotic proof.
