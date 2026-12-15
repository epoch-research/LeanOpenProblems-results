# Factorial support: bounded covers, Wilson obstructions, and parameter barriers

## Outcome

No fixed first-order ring formula defining the actual set
\(A_p=\{n!\bmod p:1\le n<p\}\) was found. In particular, **there is no
proof or disproof of Erdős 478 here**. Parameters may vary arbitrarily
with \(p\) in all uniform-definability statements below. The most useful
new results are:

* An actual support obstruction excludes **every quadratic polynomial
  image with arbitrary prime-dependent coefficients**, even after changing
  any fixed number of points. Quantitatively their symmetric difference
  from \(A_p\) is at least \((1/2-o(1))\sqrt p\). A translated nontrivial
  power coset with nonzero translation is actually a linear distance away.
* The same Wilson argument excludes a quadratic **rational** cover with
  arbitrary parameters when its two branch values are not preserved by
  any of the three involutions \(y\mapsto-y,1/y,-1/y\). The exceptional
  branch configurations are real and cannot simply be discarded.
* Every **fixed rational-coefficient quadratic map**, including those
  with simple poles, fails to contain all but a bounded number of actual
  factorial values on a prime set of lower density at least \(1/2\).
  This does not extend to arbitrary prime-dependent coefficients.
* The explicit fixed formula
  \(y\ne0\land\exists z\, (z^2=y^2-sy+1)\), with a single field
  parameter \(s\), gives a genuinely bounded quadratic rational cover. It
  is **not established to define \(A_p\)** and in fact no parameter works
  at \(p=101,1009\). Nevertheless, suitable \(s_p\) make it contain an
  unbounded true factorial prefix and admit synthetic words matching
  Wilson reflection, the true product, quotient coverage, and strong
  multiplicative-character estimates. Thus those invariants, even together,
  cannot rule out all parameterized quadratic covers.
* The specific \(F\) in the two-gcd identity of
  `Submission/OccupancyPolynomial478.md` has **linear degree**:
  \(\deg F\ge(p-1)/20-O(1)\) for all odd \(p\ge5\), and
  \(\deg F=(p-1)/4\) whenever \(p\equiv5\pmod8\). The companion \(G\)
  has linear degree whenever nonzero, in particular for \(p\equiv5\pmod8\).
  This obstructs treating the displayed gcd inputs as bounded-degree
  polynomials, not a different succinct first-order formula.
* No fixed definable family can encode **all running factorial supports**,
  even with an arbitrary bounded tuple of new parameters for each prefix.
  Variable exponentiation with the least-residue exponent would define
  parity and order, and is not uniformly ring-definable. The generating
  polynomial from the p-curvature equation also has no bounded-degree
  rational-function representation, even away from boundedly many points.

These are independent barriers, not a proof of arbitrary support
non-definability. `Submission/Spec.lean` was not modified. The literature
search was limited to the local corpus; external DNS was unavailable, so
no claim of literature-wide novelty is made.

## 1. CDM is conditional on an actual formula

Put \(q=p-1\), \(f_n=n!\bmod p\) for \(0\le n\le q\), and
\(A=A_p=\{f_1,\ldots,f_q\}\). For one fixed ring formula
\(\varphi(y,c_1,\ldots,c_m)\), the Chatzidakis--van den
Dries--Macintyre counting theorem gives a constant \(C\) and a finite set
\(M\subset\mathbb Q_{>0}\) such that, uniformly in \(p\) and the parameter
values, either \(|\varphi(\mathbb F_p,c)|\le C\) or

\[
 \bigl||\varphi(\mathbb F_p,c)|-\mu p\bigr|\le C\sqrt p
 \quad\text{for some }\mu\in M.                              \tag{1}
\]

Thus if such a formula defined the **actual** support on any infinite set
of primes, its normalized size along that set would eventually be separated
from the irrational number \(1-e^{-1}\), proving the negation of the Spec.
The premise is precisely the missing result. A fixed finite-type algebraic
family and projection of its rational points do give such a formula; the
variable-degree polynomials, variable-length products, and orbit
iteration considered below do not automatically give one. See
`Submission/DefinabilityDynamics478.md` and Kowalski,
`/corpus/src/math_0504316/math0504316.tex`, for the uniform counting
statement and its parameter dependence.

## 2. A Wilson obstruction for every translated power coset

Wilson's identity gives, for \(0\le n\le q\),

\[
 f_n f_{q-n}=(-1)^{n+1}.                                   \tag{2}
\]

Since \(f_0=f_1=1\), this yields the support-level condition

\[
 \boxed{a\in A\implies a^{-1}\in A\ \text{or}\ -a^{-1}\in A.} \tag{3}
\]

For any \(T\subset\mathbb F_p^*\), define

\[
 b(T)=\#\{a\in T:a^{-1}\notin T,\ -a^{-1}\notin T\}.
\]

Every bad point lies in a generic four-orbit under sign and inversion;
there are at most two bad points per orbit. Each such orbit must contain a
point of \(A\triangle T\), by (3). Hence

\[
 \boxed{|A\triangle T|\ge b(T)/2.}                           \tag{4}
\]

**Theorem 1.** Let \(H\le\mathbb F_p^*\) have index \(m\ge2\), and let
\(a,v\in\mathbb F_p^*\). With
\(T=(v+aH)\cap\mathbb F_p^*\), uniformly in **all** these parameters,

\[
 b(T)=\frac p m\left(1-\frac1m\right)^2+O(\sqrt p),\qquad
 |A\triangle T|\ge
 \frac{(m-1)^2}{2m^3}p-O(\sqrt p).                          \tag{5}
\]

The implied constant is absolute, even if \(m\) grows. Adding or removing a
bounded number of points changes the conclusion only by \(O(1)\).

*Proof.* Take a multiplicative character \(\chi\) of exact order \(m\),
so \(H=\ker\chi\). For \(x\) away from at most four exceptional points,
put

\[
 h_1=(x-v)/a,\quad h_2=(1-vx)/(ax),\quad h_3=(-1-vx)/(ax).
\]

Then \(x\) is bad exactly when \(\chi(h_1)=1\) and
\(\chi(h_2),\chi(h_3)\ne1\). The three rational functions are independent
modulo \(m\)-th powers over \(\overline{\mathbb F}_p(x)\). Indeed, for a
nonzero exponent vector \((k_1,k_2,k_3)\bmod m\), a nonzero
\(k_2+k_3\) gives nonzero valuation at \(x=0\). If this sum is zero and
\(k_2,k_3\) are nonzero, the distinct zeros \(\pm1/v\) leave an uncancelled
valuation: the single zero \(v\) of \(h_1\) can meet at most one of them.
If \(k_2=k_3=0\), the zero of \(h_1\) suffices. This includes the
special cases \(v^2=\pm1\).

Each resulting nontrivial character sum is \(O(\sqrt p)\) by the Weil
bound, uniformly, because there are at most five zero/pole locations. In
the character expansion, the coefficient \(\ell^1\)-norm is at most 4;
the constant term is \(m^{-1}(1-m^{-1})^2\). This proves (5), and (4)
finishes. □

For \(v=0\), (5) does not apply: an unshifted coset can itself satisfy
(3). For every fixed index \(m\), however, the known uniform estimate
\(\sum_n\chi(n!)\ll p^{7/8}(\log p)^{1/4}\), plus the elementary maximum
factorial-fibre bound \(O(p^{2/3})\), shows that **each** \(H\)-coset
contains \(\gg_m p^{1/3}\) distinct factorial values. Thus an unshifted
proper coset is also an unbounded distance from \(A\). The character
estimate is from Garaev--Luca--Shparlinski,
`/corpus/src/math_0403422/math0403422.tex`; the fibre bound follows by
counting consecutive equal-value gaps \(d\le K\), of which there are at
most \(d\), and taking \(K\asymp p^{1/3}\).

### 2a. Arbitrary quadratic polynomial images

For either quadratic-character sign \(\sigma\), the actual number of
adjacent pairs with both factorials of sign \(\sigma\) is

\[
 \frac p4+O\bigl(p^{7/8}(\log p)^{1/4}\bigr).              \tag{6}
\]

Indeed expand the two sign indicators; the two individual factorial sums
use the above estimate, and the product term is the exact sum
\(\sum_{n=1}^{p-2}(\frac{n+1}{p})=-1\). These ordered pairs are distinct,
since their quotients are the distinct residues \(n+1\ne1\). If
\(b_\sigma\) is the number of distinct factorial values of sign
\(\sigma\), then \(b_\sigma(b_\sigma-1)\) bounds (6), and

\[
 b_\sigma\ge\tfrac12\sqrt p
       -O\bigl(p^{3/8}(\log p)^{1/4}\bigr).                 \tag{7}
\]

Every quadratic polynomial \(P_p(t)=a t^2+b t+c\), with \(a\ne0\), has
image \(v+a\{t^2:t\in\mathbb F_p\}\), where
\(v=c-b^2/(4a)\). For \(v\ne0\), (5) with \(m=2\) gives distance
\(p/16-O(\sqrt p)\). For \(v=0\), (7) supplies an omitted square coset.
Consequently, uniformly over **all** coefficients depending on \(p\),

\[
 \boxed{\min_{\deg P=2}|A_p\triangle P(\mathbb F_p)|
        \ge (\tfrac12-o(1))\sqrt p.}                         \tag{8}
\]

The same holds if the image is intersected with \(\mathbb F_p^*\), or if
any fixed number of points are added or deleted. Thus no such quadratic
polynomial cover defines \(A_p\) on infinitely many unbounded primes.
For any fixed \(d\ge2\), the same arguments exclude an exact image
\(v+a\mathbb F_p^d\), with arbitrary coefficients, for all sufficiently
large primes: when \(\gcd(d,p-1)>1\) use (5) or the coset bound; when it
is 1 the image is the whole field, whereas \(A_p\) is proper. The case of
**bounded exceptions** when the power map is a permutation would require
an all-prime growing deficit, which is not known; the existing
prime-density-one deficit suffices only in prime density.

### 2b. A generic quadratic rational cover

Let \(R_p:\mathbb P^1\to\mathbb P^1\) be any degree-two rational map in
odd characteristic, with prime-dependent coefficients. Let its two
geometric branch values be \(D=\{u,v\}\). If \(D\) is not preserved by
any of \(y\mapsto-y,1/y,-1/y\), then

\[
 \boxed{|A_p\triangle(R_p(\mathbb P^1(\mathbb F_p))\cap\mathbb F_p^*)|
        \ge p/16-O(\sqrt p),}                                \tag{9}
\]

with an absolute implied constant. The branch test is over the algebraic
closure; the two branch points need not be rational.

To prove this, write \(R=P/Q\) with source degree at most two. For finite
\(y\), the image condition is that the discriminant \(\Delta(y)\) of the
homogeneous binary quadratic \(P(t)-yQ(t)\) be a square, including zero.
Its odd-valuation divisor is the two-point set \(D\). The bad-point count
uses the three square classes of \(\Delta(y),\Delta(1/y),\Delta(-1/y)\).
They are independent precisely under the stated branch condition: for
commuting involutions \(T,S\), three distinct two-point sets
\(D,TD,SD\) can have a nontrivial symmetric-difference relation only if
they form a triangle; this is impossible because the corresponding two
transpositions of the triangle would not commute. Equality of two sets is
exactly stability under \(T\), \(S\), or \(TS\). The Weil bound therefore
gives \(b=p/8+O(\sqrt p)\), and (4) proves (9).

For a quadratic polynomial the branch set is \(\{v,\infty\}\), so the
condition holds for every \(v\ne0\). It is important that (9) does **not**
cover a branch set \(\{u,u^{-1}\}\), or the other invariant cases. A
concrete surviving family appears in Section 4.

### 2c. Generic Boolean combinations of translated cosets

Fix \(m\ge2\), an integer \(k\), and a Boolean function
\(B:\{0,1\}^k\to\{0,1\}\). Let \(H\le\mathbb F_p^*\) have index \(m\),
let all \(a_i,v_i\) be nonzero, and suppose the \(3k\) points
\(v_i,v_i^{-1},-v_i^{-1}\) are pairwise distinct. For \(y\in\mathbb F_p^*\),
define \(T\) by applying \(B\) to the \(k\) membership predicates
\(y\in v_i+a_iH\). If
\(\alpha\) is the probability that \(B=1\) for independent Bernoulli
inputs of mean \(1/m\), then uniformly in the parameters,

\[
 b(T)=\alpha(1-\alpha)^2p+O_{k,m}(\sqrt p),\qquad
 |A_p\triangle T|\ge\tfrac12\alpha(1-\alpha)^2p-O_{k,m}(\sqrt p).
                                                                  \tag{9a}
\]

At \(y,1/y,-1/y\), each of the \(3k\) underlying character tests has its
own distinct zero. Hence every nontrivial product has a valuation not
divisible by \(m\), and the Weil bound makes the three \(k\)-tuples
asymptotically independent. Formula (9a) includes generic finite unions
and intersections of shifted power-coset covers. If \(B\) is nonconstant,
\(0<\alpha<1\). The transversality hypothesis matters: coincident branch
orbits can create the correlated, Wilson-compatible cover in Section 4.

## 3. Fixed quadratic rational maps: a Chebotarev exclusion

The preceding generic theorem permits varying parameters but has exceptional
branches. An independent argument handles **all fixed** degree-two rational
maps, even exceptional ones and even with simple poles.

**Theorem 2.** Fix \(R\in\mathbb Q(t)\) of degree 2 and an integer
\(B\ge0\). For good primes let
\(U_p=R(\mathbb P^1(\mathbb F_p))\cap\mathbb F_p\). Then

\[
 \boxed{\underline\delta_{\rm prime}
 \{p:|A_p\setminus U_p|>B\}\ge\tfrac12.}                   \tag{10}
\]

Thus adding \(B\) arbitrary prime-dependent exceptions cannot make this
fixed map define or even contain the support on all large primes. The same
conclusion holds for the fixed cover \(z^2=\Delta(y)\) for **any**
nonsquare \(\Delta\in\mathbb Q[y]\) of degree at most two, whether or not
it arises from a rational map.

*Proof.* The binary-quadratic discriminant is a nonsquare polynomial
\(\Delta(y)=a y^2+b y+c\in\mathbb Q[y]\); it is nonsquare because
\(\mathbb Q(t)/\mathbb Q(R(t))\) has degree 2. We first produce infinitely
many distinct rational numbers \(w_j\), each either \(k!\) or
\(1/k!\) with odd \(k\), such that \(\Delta(w_j)\) is a nonsquare in
\(\mathbb Q\).

* If \(c\ne0\) is not a rational square, take infinitely many primes
  \(\ell\) for which \(c\) is an \(\ell\)-adic unit nonsquare and put
  \(w=\ell!\). Then \(\Delta(w)\equiv c\pmod\ell\).
* If \(c=0\) and \(b\ne0\), take \(w=\ell!\) for large primes
  \(\ell\) avoiding the coefficients. Its discriminant has
  \(\ell\)-adic valuation exactly 1. If \(c=b=0\), nonsquareness of
  \(\Delta\) makes \(a\) nonsquare, and \(w=k!\) works.
* If \(c\) is a nonzero square, take \(w=1/N\) with \(N=k!\) and \(k\)
  odd. After multiplying by a fixed rational square,
  \(N^2\Delta(1/N)\) is an integer polynomial
  \(t^2N^2+b'N+a'\), with \(t\) a positive integer, which is not a square
  polynomial. If it were an integer square for arbitrarily large \(N\),
  the integer \(\sqrt{t^2N^2+b'N+a'}-tN\) would converge to
  \(b'/(2t)\); it would eventually be constant, forcing the polynomial
  to be a square. Contradiction.

All these \(w_j\) reduce to actual factorial values for sufficiently
large \(p\): the reciprocal case uses Wilson and odd \(k\). Their
reductions are distinct outside finitely many primes. For every fixed
\(w_j\), quadratic Chebotarev/Dirichlet gives density \(1/2\) of primes
for which \(\Delta(w_j)\) is a nonsquare modulo \(p\), hence \(w_j\notin
U_p\).

For fixed \(N>B\), let \(M_p\) count the first \(N\) such witnesses
outside \(U_p\). Its prime average tends to \(N/2\), and
\(M_p\le B+(N-B)\mathbf1_{\{|A_p\setminus U_p|>B\}}\). Therefore the
lower density in (10) is at least \((N/2-B)/(N-B)\); send \(N\to\infty\).
No independence between the quadratic fields is assumed. □

This theorem fixes \(R\) before varying \(p\). The next construction
explains why the factorial-witness proof cannot simply be reused for
arbitrary field-dependent parameters.

## 4. A surviving fixed formula with a variable parameter

Consider the actual fixed ring formula

\[
 \Phi(y,s):\quad y\ne0\ \wedge\ \exists z\ (z^2=y^2-sy+1),
 \qquad U_s=\Phi(\mathbb F_p,s).                            \tag{11}
\]

For \(s^2\ne4\), this is also the nonzero image of the degree-two rational
map

\[
 R_s(t)=\frac{2t+s}{1-t^2}.                                  \tag{12}
\]

Indeed put \(z=1+ty\); conversely a nonzero solution has
\(t=(z-1)/y\). Its branch pair is reciprocal, so it is an exceptional
case of Section 2b. Moreover \(U_s=U_s^{-1}\), and

\[
 |U_s|=\frac{p-2+(\frac{s^2-4}{p})}{2}
       \in\{(p-3)/2,(p-1)/2\}.                              \tag{13}
\]

For \(s=\pm2\), \(U_s=\mathbb F_p^*\). The finite checks show that no
choice of \(s\) gives the actual support at \(p=101\) or \(1009\):
\(|A_p|\) is respectively 64 and 615, whereas the nondegenerate sizes
are 49 or 50 and 503 or 504. These finite failures do **not** rule out a
formula for all sufficiently large primes. Nor do they establish that any
choice works eventually.

The family (11) can nevertheless mimic substantial actual structure.
Assume \(s\notin\{0,\pm2\}\), and set \(W_s=U_s\cap(-U_s)\). Uniform
Weil bounds give

\[
 |U_s|=q/2+O(1),\quad |W_s|=q/4+O(\sqrt p),\quad
 \max_{\chi\ne1}\left(\left|\sum_{U_s}\chi\right|
                     +\left|\sum_{W_s}\chi\right|\right)
 \ll\sqrt p.                                                 \tag{14}
\]

Here all characters are multiplicative and the constant is absolute. The
quadratics \(y^2-sy+1\) and \(y^2+sy+1\) are squarefree and coprime;
their simple nonzero roots keep the twisted Kummer sums nontrivial for
every character \(\chi\). Also \(U_s/U_s=\mathbb F_p^*\) for all
sufficiently large \(p\): for \(t\ne1\), the product of
\(\Delta_s(y)\) and \(\Delta_s(ty)\) is not a square, so
\(|U_s\cap t^{-1}U_s|=p/4+O(\sqrt p)\); for \(t=1\) the intersection
is \(U_s\).

Now put \(K(p)=\lfloor\sqrt{\log p}\rfloor\). For every sufficiently
large prime one can choose a parameter \(s_p\notin\{0,\pm2\}\) so that
\(U_{s_p}\) contains every \(\pm n!\) for \(1\le n\le K(p)\), and also
both signs of the true midpoint \(f_m\), where \(m=q/2\). It then contains
their inverses too. To see this, each desired quadratic-residue condition
is a linear character condition in \(s\), with roots
\(\pm(n!+(n!)^{-1})\), plus at most the root 0 for the midpoint. These
roots are distinct for large \(p\): their nonzero integer difference
numerators are \(O((K!)^3)=p^{o(1)}\). For \(r=2K+O(1)\) distinct
conditions, Weil gives

\[
 \#\{s:\text{all specified signs hold}\}
 =p/2^r+O(r\sqrt p),
\]

which is positive and leaves room to exclude \(0,\pm2\). The midpoint
condition uses \(f_m^2=(-1)^{m+1}\): when it is \(-1\), both signs have
the same quadratic-character condition because \(p\equiv1\pmod4\).

**Synthetic-word strengthening.** For these \(s_p\), one can choose a
word \(w_0,\ldots,w_q\) whose support \(\{w_1,\ldots,w_q\}\) is exactly
\(U_{s_p}\), whose first \(K(p)\) values are the true factorials, whose
midpoint is \(f_m\), and which satisfies all of (2) and hence the true
factorial product. It can additionally satisfy

\[
 \max_{\chi\ne1}\left|\sum_{n=1}^q\chi(w_n)\right|
       \ll\sqrt{p\log p}.                                    \tag{15}
\]

For the construction, \(U_s\) is inversion-invariant. In a generic
four-orbit it contains 0, 2, or 4 points. Equation (14) gives
\(q/16+O(\sqrt p)\) full orbits and \(q/8+O(\sqrt p)\) half orbits.
Cover each full orbit using two even-index Wilson pairs and each half
orbit using one odd-index pair. Each parity has about \(q/4\) available
anchor slots, so the prescribed prefix and the finitely many special
orbits fit. Fill the remaining even anchors independently uniformly from
\(W_s\), and odd anchors from \(U_s\); reflect each anchor according to
(2). The deterministic one-copy cover contributes \(O(\sqrt p+K)\) to
each character sum by (14). Every remaining pair has expectation
\(O(p^{-1/2})\), again uniformly by (14), and Hoeffding plus a union bound
over all \(p-2\) nonprincipal characters gives (15) for some choice.
The product is forced by (2) and the actual midpoint:
\(\prod_{n=1}^q w_n=(-1)^{m(m+1)/2}f_m\).

This word is an artificial model: it need not satisfy the actual numerical
recurrence \(w_n=nw_{n-1}\), or have the actual support. Its existence
shows exactly why Wilson, the product, any prescribed growing prefix,
quotient coverage, and known global character-sum strength do not by
themselves exclude the parameterized cover (11).

## 5. The two-gcd inputs really have growing degree

Let \(r(a)=\#\{1\le n\le q:f_n=a\}\) and
\(\iota=\mathbf1_{p\equiv1\pmod4}\). The polynomial \(F\) in
`OccupancyPolynomial478.md` is characterized by

\[
 F(a^2+a^{-2})=\frac{r(a)+r(-a)}2,\qquad \deg F\le\lfloor q/4\rfloor.
                                                                  \tag{16}
\]

Wilson makes the right side constant on each generic four-orbit. Let
\(N=(q-2-2\iota)/4\) be their number, and \(s_U=r(a)+r(-a)\) on a generic
label. Then \(\sum_U s_U\le q/2\). The polynomial \(F\) is nonconstant:
otherwise all sign-pair totals are one common integer, whose average is 2;
but \(r(1)+r(-1)\ge3\) for \(p\ge5\). If \(d=\deg F\), at most \(d\)
labels have \(s_U=j\) for each fixed integer \(j\). Thus

\[
 \sum_U s_U\ge\sum_{j=1}^4(N-jd)=4N-10d,
 \qquad
 \boxed{\deg F\ge q/20-(1+\iota)/5.}                         \tag{17}
\]

More strongly, if \(p\equiv5\pmod8\), then \(\deg F=q/4\). In the
explicit Dickson expansion its leading coefficient is
\(-S_m/2\), where \(S_m=\sum_{n=1}^q(\frac{f_n}{p})\). Reflection,
\(f_m^2=-1\), and \((\frac{f_m}{p})=-1\) give
\(S_m\equiv2\pmod4\); since \(|S_m|<p\), it is nonzero modulo \(p\).

The other compressed polynomial satisfies
\(aG(a^2)=(r(a)-r(-a))/2\). If \(G\ne0\), write \(e=\deg G\); the
nonconstant polynomial \(4XG(X)^2\) has degree \(2e+1\) and assumes
\(|r(a)-r(-a)|^2\) at the \(m\) nonzero squares. Summing the latter
absolute differences gives at most \(q\). The same four-threshold
argument yields

\[
 \boxed{G\ne0\implies\deg G\ge q/20-1/2.}                   \tag{18}
\]

For every \(p\equiv5\pmod8\), \(G\ne0\): otherwise \(r(a)=r(-a)\)
for all \(a\), so the product of factorials would be a square because
\(-1\) is a square. In fact that product is a nonsquare, being
\((-1)^{m(m+1)/2}f_m\) with \(f_m^2=-1\) and \(p\equiv5\pmod8\).

The alternative even/odd trace polynomials \(E,O\) in Section 5 of
`OccupancyPolynomial478.md` also have unbounded degrees. If
\(\beta=\deg E\), \(\gamma=\deg O\), then

\[
 \boxed{16\beta^2\ge q,\qquad 16\gamma^2\ge q-2.}           \tag{19}
\]

Indeed each trace represents at most two even, respectively odd, factorial
values; the even-step quotients \((2j+1)(2j+2)\), and the odd-step
quotients \((2j+2)(2j+3)\), each have at most two preimages in \(j\).
These estimates concern the actual displayed polynomials and do **not**
prove that the support lacks some other bounded-complexity formula.

The finite-group power sums have a related exact obstruction. For
\(S_k=\sum_{n=1}^q f_n^k=\sum_{a\in A}r(a)a^k\), the \(q\)-by-\(q\)
Hankel matrix \([S_{i+j}]\) has rank exactly \(|A|\): it is a full
Vandermonde matrix times \(\operatorname{diag}(r(a))\) times its transpose,
and \(1\le r(a)<p\). The minimal constant-coefficient recurrence of the
infinite periodic sequence \(S_k\) therefore has characteristic polynomial
\(\prod_{a\in A}(T-a)\) and order \(|A|\ge\sqrt q\). This rules out a
bounded-order recurrence valid on all modes; it says nothing about an
unproved recurrence restricted to one finite mode interval or a different
first-order description.

## 6. Logical coding and the generating-function barrier

### 6a. Prefix supports cannot be uniformly encoded

Let \(A_{p,t}=\{n!\bmod p:1\le n\le t\}\), with \(A_{p,0}=\varnothing\).
The quotient identity \(f_n/f_{n-1}=n\), using \(f_0=f_1\), gives
\(A_p/A_p=\mathbb F_p^*\), hence \(|A_p|\ge\sqrt q\). As \(t\) increases,
the prefix cardinality takes every integer from 0 through \(|A_p|\).

Therefore **no** fixed formula \(\Psi(y,c_1,\ldots,c_m)\) can, for
infinitely many unbounded primes, represent every prefix support by an
arbitrary choice of the parameter tuple for each \(t\). Indeed choose a
prefix of size \(\lfloor p^{1/4}\rfloor\); its size is unbounded but
\(o(p)\), contradicting the uniform CDM dichotomy (1). Even approximation
of every prefix up to symmetric-difference error \(o(p^{1/4})\) is
impossible. This is a direct support-level obstruction to coding a
variable-length running product or a transitive-closure certificate in a
fixed field formula. It does **not** imply that the final support alone is
undefinable.

Likewise, a fixed formula for the full variable-exponent graph
\(z=x^{[n]_p}\), with \([n]_p\) the least representative, would define
least-residue parity by setting \(x=-1,z=1\). Parity defines the natural
order because subtracting across the wrap changes parity by the odd number
\(p\); CDM prohibits a definable total order. This is not an objection to
the special operation \(z\mapsto z^{p-1}\), which has the fixed formula
\(0\) at \(z=0\) and \(1\) otherwise, or to the square predicate. The issue
is arbitrary exponentiation/iteration, not every characteristic-dependent
expression.

### 6b. The p-curvature generating polynomial is not a low rational map

The polynomial \(G_p(T)=\sum_{n=0}^{q}n!T^n\) satisfies the first-order
p-curvature equation in `InterpolationMonodromy478.md`. Suppose
\(A(T),B(T)\in\mathbb F_p[T]\), \(B\ne0\), have degrees \(a,b\) and
\(B(t)G_p(t)=A(t)\) for every \(t\in\mathbb F_p\). Then

\[
 \boxed{\max(a,b)+b\ge q.}                                   \tag{20}
\]

To prove it, reduce \(BG_p-A\) modulo \(T^p-T\). For every
\(n>\max(a,b)\) through \(q\), high-degree wrap terms do not affect the
coefficient, so
\(\sum_{i=0}^b B_i(n-i)!=0\) in \(\mathbb F_p\). Divide by \((n-b)!\):
this is a nonzero polynomial of degree at most \(b\), because its terms
have distinct degrees. There are \(q-\max(a,b)\) distinct roots, proving
(20).

If the equality holds except at \(E\) field elements, multiply \(A,B\)
by the polynomial vanishing at the exceptions; (20) becomes
\(\max(a,b)+b+2E\ge q\). Thus bounded-degree rational expressions cannot
represent \(G_p\), even away from a bounded exceptional set. This concerns
the generating-function **values**, not factorial values; and high degree
does not by itself rule out a different algebraic relation or formula.
Likewise the two-gcd Frobenius projectors are exact identities in algebras
whose dimensions grow with \(p\), not bounded tuples of field variables.

## 7. Reproducible checks and references

```
python3 Submission/check_definability_covers_478.py
PATH=/opt/sage/bin:$PATH /opt/sage/bin/python \
  Submission/check_definability_cover_degrees_478_sage.py
```

The first independently checks 73,890 translated-coset cases, 32,664
rational general-position branch cases and the branch-set lemma, sample
Boolean combinations, the Wilson robustness inequality, all quadratic
images through 199, the finite failures of (11), fixed-cover nonsquare
witnesses, four explicit synthetic words including their exact support,
prefix, Wilson product, and quotient coverage, and the coefficient systems
used in (20). At \(p=101,211,1009,2003\) it finds parameters
\(7,19,5,106\) for prefixes of lengths \(3,4,3,4\), respectively. The Sage
check reconstructs \(F,G,E,O\) from actual multiplicities and verifies the
degree bounds for all 60 odd primes from 5 through 293, including the
maximal \(\deg F=q/4\) assertion for \(p\equiv5\pmod8\). These finite
checks are not substitutes for the proofs or for the missing support
formula.

Primary local sources: `Submission/OccupancyPolynomial478.md`,
`Submission/DefinabilityDynamics478.md`,
`Submission/InterpolationMonodromy478.md`,
`Submission/DisproofFamiliesCharacters.md`, Kowalski
`/corpus/src/math_0504316/math0504316.tex`, and Garaev--Luca--Shparlinski
`/corpus/src/math_0403422/math0403422.tex`.
