# Nested-prefix counterexamples to moment-only lower bounds

All representations are ordered, and all logarithms are natural.  Put

\[
 r_A(n)=\sum_{a+b=n}1_A(a)1_A(b),\qquad e(n)=r_A(n)-c\log n.
\]

## Conclusion

No universal \(\Omega(\log n)\) error bound is proved here, and the
Erdős 66 question remains open.  The following is a rigorous **failed
lemma**, including positivity and genuine compatibility of all prefixes.
It rules out a tempting route to such a bound; it is not a counterexample
to the bound itself.

### Theorem: all sublogarithmic moments can miss logarithmic spikes

Fix \(c>2\). There is a single \(A\subseteq\mathbb N\) such that

\[
 |A\cap[1,x]|\sim 2\sqrt{c/\pi}\sqrt{x\log x},                 \tag{1}
\]
\[
 0<d_c\log n\le r_A(n)\le D_c\log n\quad\text{for all sufficiently large }n, \tag{2}
\]
for positive constants \(d_c,D_c\), and, **simultaneously for every**
sequence of exponents \(p_N\ge1\) with \(p_N=o(\log N)\),

\[
 \frac1{\log N}\left(\frac1N\sum_{n=1}^N|e(n)|^{p_N}\right)^{1/p_N}
 \longrightarrow0.                                               \tag{3}
\]
In particular the same is true after subtracting the empirical mean of
\(e\).  Moreover, because the representation counts themselves are
nonnegative,

\[
 \frac1{\log N}\left(\frac1N\sum_{n=1}^N r_A(n)^{p_N}\right)^{1/p_N}
 \longrightarrow c.                                               \tag{4}
\]
The set can be chosen to satisfy still stronger uniform **fixed-relative**
approximation: for each \(0<\varepsilon<1\), if

\[
 \frac c2\min\bigl\{\varepsilon+(1-\varepsilon)\log(1-\varepsilon),
                  (1+\varepsilon)\log(1+\varepsilon)-\varepsilon\bigr\}>1,
                                                                  \tag{5}
\]
then (1)--(4) and
\[
 (1-\varepsilon)c\log n\le r_A(n)\le(1+\varepsilon)c\log n
 \quad\text{for every sufficiently large }n                       \tag{6}
\]
hold simultaneously.  Such a \(c\) exists for every fixed
\(\varepsilon>0\); for example \(c=100\), \(\varepsilon=1/2\) works.
For that example every sufficiently large \(a\in A\) is the center of
\((r_A(2a)-1)/2\ge25\log(2a)-1/2\) nontrivial 3-term progressions in
\(A\); the diagonal term is exactly 1.  This does **not** prove (6) for a
vanishing \(\varepsilon(n)\).

Thus no structural inequality based solely on the correct nested-prefix
mass, positivity, and any prescribed fixed relative error can force a
positive fraction of \(\log N\) in an empirical \(L^{p_N}\) norm when
\(p_N=o(\log N)\).  Equation (4) gives a version with uncentered,
nonnegative moments; no signed-moment positivity is assumed.  Rare
\(\asymp\log N\) outliers are compatible with (3), so this is not a
counterexample to a universal maximum-error lower bound.  A proof using
moments of order comparable to \(\log N\), or using the full hypothesized
\(o(\log n)\) error, is not ruled out.

### A separate centered Gaussian-moment failure

The same \(A\) may be chosen so that, with

\[
 \bar e_N=\frac1N\sum_{n=1}^Ne(n),\quad
 v_N=\frac1N\sum_{n=1}^N(e(n)-\bar e_N)^2,\quad
 w_N=\frac1N\sum_{n=1}^N(e(n)-\bar e_N)^4,
\]
for the nested ordinary prefixes \(N_j=\lfloor e^{\pi j}\rfloor\),

\[
 \boxed{\quad
 \lim_{j\to\infty}\frac{w_{N_j}}{v_{N_j}^2}
 =\frac{16202321427}{8360049841}<2<3.\quad}                    \tag{7}
\]
In particular the proposed lower bound \(w_N\ge3v_N^2\), or even
\(w_N\ge2v_N^2\), is false for positive logarithmic representation
counts with the correct macroscopic prefix profile, despite using the
**actual empirical mean**.  These are actual ordinary-sum counts of one
Boolean set, not cyclic templates or fractional weights.  The large
prefixes are restrictions of the same set.  The ratio is of nonnegative
moments; it is not obtained by discarding negative terms in an expansion.

## Construction and proof

Let
\[
 B=\mathrm B(\tfrac12+2i,\tfrac12)
  =\int_0^1 t^{-1/2+2i}(1-t)^{-1/2}\,dt,\quad
 \alpha=\sqrt{c/\pi},\quad b=3\sqrt\pi/|B|.
\]
Here \(B\ne0\), since \(B=\Gamma(1/2+2i)\Gamma(1/2)/\Gamma(1+2i)\)
and the gamma function has no zeros.  For each \(n\ge1\), independently
include \(n\) in \(A\) with probability

\[
 p_n=\left[
 \frac{\alpha\sqrt{\log(n+1)}+
       b\cos(2\log(n+1)-\arg B)}{\sqrt{n+1}}
 \right]_0^1,                                                     \tag{8}
\]
where \([\cdot]_0^1\) clips to \([0,1]\).  Set \(1_A(0)=0\).
Clipping affects only finitely many indices: the numerator is eventually
positive and the quotient tends to zero.  We prove that the desired
properties hold with probability one, so at least one deterministic set
has them all.

### Mean, variance, cumulants, and prefix mass

Let \(\mu_n=\mathbb E r_A(n)\), \(L_n=\log n\), and
\(D=2\alpha b|B|=6\sqrt c\).  Then

\[
 \boxed{\begin{aligned}
 \mu_n&=cL_n+D\sqrt{L_n}\cos(2L_n)+O_c(1),\\
 \operatorname{Var}(r_A(n))&=2cL_n+O_c(\sqrt{L_n}),\\
 \kappa_m(r_A(n))&=O_{c,m}(L_n)\quad(m\ge3).
 \end{aligned}}                                                   \tag{9}
\]
To see the first line, expand the unclipped convolution of the two terms
in (8).  The leading term is \(\alpha^2(\pi\log n+O(1))\).  The cross
term uses the exact beta integral:

\[
 \sum_{k=1}^{n-1}
 \frac{\sqrt{\log(n-k+1)}(k+1)^{2i}}
      {\sqrt{(k+1)(n-k+1)}}
 =B\,n^{2i}\sqrt{\log n}+O(1).                                  \tag{10}
\]
The square of the oscillatory term has absolute value \(O(1)\), and the
finite clipped indices change the convolution by \(o(1)\).  In (10),
replace the square root of the logarithm by \(\sqrt{\log n}\), at cost
\(O(1/\sqrt{\log n})\) by the integrable weight
\(|\log(1-t)|/\sqrt{t(1-t)}\); the Riemann-sum error for the beta
integrand is \(O(n^{-1/2})\).  The analogous arcsine estimate gives the
leading \(\pi\log n+O(1)\).  Diagonal Bernoulli terms contribute only
\(o(1)\) to the mean.

For each fixed \(n\), the unordered products
\(1_A(k)1_A(n-k)\), \(k<n/2\), are independent Bernoulli variables, and
\(r_A(n)\) is twice their sum plus an independent diagonal.  Also
\(\sum_{k<n/2}(p_kp_{n-k})^2=O_c((\log n)^3/n)=o(1)\).  These facts
prove the variance and cumulant estimates in (9).  The prefix mass (1)
follows from \(\sum_{n\le x}p_n\sim2\alpha\sqrt{x\log x}\) and a
Chernoff bound.  It implies, for each fixed \(t\ge0\),

\[
 \frac{|A\cap[1,tN]|}{\sqrt{N\log N}}\longrightarrow
 2\sqrt{c/\pi}\sqrt t,                                           \tag{11}
\]
with simultaneous convergence for all fixed \(t\) by monotonicity.

### Positivity and uniform fixed-relative error

Let \(V_n=\sum_{k<n/2}1_A(k)1_A(n-k)\). Its summands are independent
and \(\mathbb E V_n=(c/2)\log n+O_c(\sqrt{\log n})\).  Define
\(h_-(\varepsilon)=\varepsilon+(1-\varepsilon)\log(1-\varepsilon)\)
and \(h_+(\varepsilon)=(1+\varepsilon)\log(1+\varepsilon)-\varepsilon\).
Bernstein--Chernoff inequalities give, for fixed \(0<\varepsilon<1\),

\[
 \Pr\bigl(|r_A(n)-c\log n|>\varepsilon c\log n\bigr)
 \le 2n^{-\frac c2\min(h_-(\varepsilon),h_+(\varepsilon))+o(1)}.
                                                                  \tag{12}
\]
The diagonal is at most one.  Under (5) these probabilities are summable,
so Borel--Cantelli gives (6).  For any \(c>2\), choose a possibly much
larger lower-tail \(\varepsilon<1\) with \((c/2)h_-(\varepsilon)>1\),
and a sufficiently large upper-tail deviation.  This proves (2).

### The growing-moment assertion

The same independent-pair decomposition and Bernstein's inequality imply,
uniformly for \(n\le N\) and real \(p\ge1\),

\[
 \bigl(\mathbb E|e(n)|^p\bigr)^{1/p}
 \le C_c\bigl(\sqrt{p\log(N+2)}+p\bigr).                       \tag{13}
\]
The deterministic mean drift in (9) is \(O_c(\sqrt{\log N})\), which is
absorbed in this bound.

Fix an integer \(m\ge1\), set \(N_j=2^j\) and
\(q_j=\lfloor\log N_j/m\rfloor\).  For large \(j\), (13) and Markov's
inequality give

\[
 \Pr\left(\left(\frac1{N_j}\sum_{n\le N_j}|e(n)|^{q_j}\right)^{1/q_j}
 >2C_c(\sqrt{q_j\log(N_j+2)}+q_j)\right)\le2^{-q_j}.
\]
The right side is summable for fixed \(m\).  Borel--Cantelli, intersected
over the countably many \(m\), therefore gives a **single** set such that
for every \(m\), eventually

\[
 \|e\|_{q_j,[1,N_j]}\le C'_c\log N_j\,(m^{-1/2}+m^{-1}).       \tag{14}
\]
Here norms use the normalized counting measure.  For arbitrary \(N\)
between adjacent powers of two, Hölder changes the bound by at most a
factor 2.  Given any \(p_N=o(\log N)\), for each fixed \(m\), eventually
\(p_N\le q_j\); monotonicity of norms and (14) give a limsup at most
\(O_c(m^{-1/2})\) after division by \(\log N\).  Letting \(m\to\infty\)
proves (3) for every such exponent sequence on the same set.  Since
\(\|\log n\|_{p_N,[1,N]}\sim\log N\) uniformly in \(p_N\ge1\), the
triangle inequality gives (4).

### Exact negative fourth cumulant on infinitely many prefixes

By the moment--cumulant formula and (9), for every fixed integer \(m\ge1\),

\[
 \mathbb E\left[\left(\frac{e(n)}{\sqrt{\log n}}\right)^m\right]
 =\mathbb E\left[D\cos(2\log n)+Z\right]^m+O_{c,m}((\log n)^{-1/2}),
                                                                  \tag{15}
\]
where \(Z\sim N(0,2c)\).  At \(N_j=\lfloor e^{\pi j}\rfloor\), the
expected normalized empirical moments converge to those of
\(D V+Z\), where \(V=\cos(2\log U)\), \(U\) is uniform on \((0,1)\),
and \(U,Z\) are independent.  This follows by the Riemann sum
\(n/N_j\to U\), using \(2\log N_j\to0\pmod{2\pi}\).

The empirical moments themselves have the same limits almost surely.
Here is a concentration proof, avoiding an independence assumption across
**different** target sums.  For fixed \(m\), clip the summand \(e(n)^m\)
to the signed version of \(\min(|e(n)|,K\log(N+2))^m\).  Changing the
single Boolean variable \(1_A(i)\) changes the averaged clipped moment
by at most

\[
 C_{c,m}\frac{(\log N)^{m-1}}N\bigl(1+|A\cap[1,N]|\bigr).
\]
Efron--Stein's inequality, \(\sum_{i\le N}p_i=O_c(\sqrt{N\log N})\),
and \(\mathbb E|A\cap[1,N]|^2=O_c(N\log N)\) yield

\[
 \operatorname{Var}\!\left(\frac1N\sum_{n\le N}
    \operatorname{sgn}(e(n))^m\min(|e(n)|,K\log(N+2))^m\right)
 \ll_{c,m}N^{-1/2}(\log N)^{2m-1/2}.                            \tag{16}
\]
Choose \(K\) large.  Bernstein and a union bound show that the clipping
is eventually inactive almost surely, while its contribution to the
expectation is \(o((\log N)^{m/2})\).  Chebyshev and (16) are summable
along \(N_j\), and give the claimed convergence for \(m=1,2,3,4\).

The moments of \(V\) are exact rational numbers.  Since
\(\mathbb E\cos(2k\log U)=1/(1+4k^2)\),

\[
 \mathbb EV=\tfrac15,\quad \mathbb EV^2=\tfrac9{17},\quad
 \mathbb EV^3=\tfrac{29}{185},\quad \mathbb EV^4=\tfrac{449}{1105}.
\]
Consequently
\[
 \operatorname{Var}(V)=\frac{208}{425},\qquad
 \kappa_4(V)=-\frac{27400704}{86880625}.
\]
A Gaussian has zero fourth cumulant, so the limiting empirical variance
and fourth central moment are respectively
\[
 2c+D^2\operatorname{Var}(V),\qquad
 3\bigl(2c+D^2\operatorname{Var}(V)\bigr)^2+D^4\kappa_4(V).
\]
Substituting \(D=6\sqrt c\) gives (7).  In particular the fourth moment
is positive; its excess over three times the squared variance is negative.

## An exact finite nested-prefix certificate

For an explicit, independently checkable small instance take
\[
 A_0=\{0,1,2,3,4,5,6,7,8,9,17,22,29,40,49,55,
       59,65,68,74,78,84,90,96,102,109\}.
\]
For all \(16\le n\le113\), its ordered counts satisfy
\[
 2\le r_{A_0}(n)\le6,\qquad
 |r_{A_0}(n)-\log n|<\min\{\tfrac12\log n,\sqrt{\log n}\}.
\]
For **every** \(31\le N\le113\), center
\(e(n)=r_{A_0}(n)-\log n\) over the same nested range \(16\le n\le N\).
Its central fourth moment divided by its variance squared is strictly
less than \(247/125=1.976\).  At \(N=113\) the ratio is about 1.75179.
For an example using **only positive integers**, take \(A_1=A_0+1\).
For all \(18\le n\le115\) it satisfies \(2\le r_{A_1}(n)\le6\) and
\(|r_{A_1}(n)-\log n|<\min\{0.51\log n,1.01\sqrt{\log n}\}\).
For every \(33\le N\le115\), its errors centered over \([18,N]\) have
central fourth moment divided by variance squared below \(1999/1000<2\).

`python3 Submission/check_nested_moments.py` verifies all these inequalities
with exact integer arithmetic and rational logarithm enclosures, and also
checks the exact constants in (7).  The finite witness is illustrative and
cannot be extrapolated to an infinite solution; the global construction
above supplies the all-scale counterexample to the indicated moment lemmas.
