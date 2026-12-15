# Coupled binary graphs: exact endpoint algebra and cross-length obstructions

## Status

This does **not** resolve Erdős 66.  It gives an explicit nonlinear, coupled
finite-field graph lemma with exact ordinary-sum identities, and proves several
obstructions to turning it or similar graph languages into a solution.  The
unproved steps are stated in Section 7.  In particular, the finite graph
families below are **not** a single all-scale witness, and no uniform
all-integer estimate is asserted.  All representations are ordered.

Put

\[
 r_A(n)=\#\{(a,b)\in A^2:a+b=n\}.
\]
All logarithms are natural.  The calculations in this note are mathematical
arguments, not Lean formalizations.  The exact finite checks in
`check_digital_graph_carry.py` are independent sanity checks, not asymptotic
proofs.

## 1. No fixed finite automaton can solve the problem

If \(r_A(n)\sim c\log n\), then \(c>0\) and

\[
 |A\cap[0,X)|\sim 2\sqrt{c/\pi}\,\sqrt{X\log X}. \tag{1}
\]
For completeness, let \(F(t)=\sum_{a\in A}e^{-ta}\).  Abelian summation
of \(F(t)^2=\sum_n r_A(n)e^{-tn}\) gives
\(F(t)\sim\sqrt c\,t^{-1/2}\sqrt{\log(1/t)}\).  For
\(\mu_X=(X\log X)^{-1/2}\sum_{a\in A}\delta_{a/X}\), its Laplace
transforms converge to \(\sqrt{c/s}\).  Laplace-transform continuity gives
vague convergence to \(\sqrt{c/\pi}\,x^{-1/2}dx\); the boundary points of
\([0,1]\) have zero limiting mass, yielding (1).

Suppose \(1_A\) is \(k\)-automatic for a fixed base \(k\ge2\).  Padding
canonical base-\(k\) expansions by leading zeros with a new initial state,
\(a_m=|A\cap[0,k^m)|\) has the form \(u^tB^mv\), so
\(\sum_{m\ge0}a_mz^m\) is rational.  But (1) says

\[
 a_m\sim C k^{m/2}\sqrt m,\qquad
 C=2\sqrt{c\log k/\pi}>0.
\]
Consequently the rational function
\(H(z)=\sum_m a_m k^{-m/2}z^m\) satisfies
\(H(z)\sim C\Gamma(3/2)(1-z)^{-3/2}\) as \(z\uparrow1\).  A rational
function has an integer pole order, a contradiction.  Thus **no fixed DFA**
works, even with arbitrary non-product coupling or a finite carry automaton.
A digit-language construction must have genuinely growing memory or otherwise
escape automaticity.

## 2. A nonlinear graph with an exact all-ones identity

Let \(K=\mathbb F_{2^d}\), \(q=2^d\), \(M=q^2=4^d\), with a fixed
\(\mathbb F_2\)-basis \(e_0,\ldots,e_{d-1}\) and
\(\kappa=e_0+\cdots+e_{d-1}\ne0\).  If
\(x=\sum x_i e_i\), \(y=\sum y_i e_i\), encode

\[
 I(x,y)=\sum_{i=0}^{d-1}(2x_i+y_i)4^i\in[0,M).
\]
Then \(I(x,y)+I(x',y')=M-1\) in **ordinary integers** if and only if
\(x+x'=\kappa\) and \(y+y'=\kappa\) in \(K\).  This is the special
all-bit no-carry identity; it is not a general identification of XOR with
integer addition.

Define

\[
 L(x)=x^2+\kappa x,\qquad P(x)=L(x)^3. \tag{2}
\]
The characteristic is two.  Thus \(L(\kappa)=0\) and
\(P(x+\kappa)=P(x)\).  Moreover \(P\) is genuinely nonlinear for \(d\ge3\):
its graph has no affine \(\mathbb F_2\)-subspace of dimension at least 3.
Indeed, for directions \(u,v\),

\[
 P(x)+P(x+u)+P(x+v)+P(x+u+v)
 =L(u)^2L(v)+L(u)L(v)^2. \tag{3}
\]
The right side is nonzero when \(L(u),L(v)\) are independent.  Any
3-dimensional direction space has a 2-dimensional image under \(L\), whose
kernel is \(\{0,\kappa\}\).  The same conclusion holds after adding any
linear map \(ax\) and a constant.  This avoids the large-affine-subspace
obstruction in Section 5; it does **not** establish ordinary-sum flatness.

For \(d\) even, let \(w_j=e_j\), \(0\le j<d\).  For \(d\) odd, let
\(w_j=e_0+e_{j+1}\), \(0\le j<d-1\).  Thus all \(w_j\) have Hamming
weight at most 2 and parity opposite to the parity of \(d\).  Put
\(a_j=w_j/\kappa\).  Let \(S_i\) be any finite sets of these slopes, and
let offsets \(\eta_i\) have even Hamming parity.  For arbitrary masks
\(D_{i,a}\subset K^*=K\setminus\{0\}\), define

\[
 B_i=\{I(x,P(x)+ax+\eta_i):a\in S_i,\ x\in D_{i,a}\}.
\tag{4}
\]
Graphs within one \(B_i\) are disjoint: for fixed \(x\ne0\), distinct
slopes give distinct ordinates.  For \(a\ne b\), write

\[
 X_{ij}(a,b)=
 \frac{\kappa+\kappa b+\eta_i+\eta_j}{a+b}. \tag{5}
\]
Since \(\kappa b\) has parity opposite to \(\kappa\), while
\(\eta_i+\eta_j\) has even parity, (5) is neither \(0\) nor \(\kappa\).
For \(a=b\) the complement equation has no solution.  Therefore the
following is an exact identity, even for arbitrary nonuniform masks:

\[
 \begin{aligned}
 L_{ij}(M-1)
 &=\#\{(z,z')\in B_i\times B_j:z+z'=M-1\}\\
 &=\sum_{\substack{a\in S_i,\ b\in S_j\\a\ne b}}
  \mathbf1_{D_{i,a}}(X_{ij}(a,b))
  \mathbf1_{D_{j,b}}(X_{ij}(a,b)+\kappa).
 \end{aligned}\tag{6}
\]
Proof: set \(x'=x+\kappa\) and use \(P(x')=P(x)\).  The ordinate
complement condition is
\((a+b)x=\kappa+\kappa b+\eta_i+\eta_j\); parity excludes both missing
endpoints and the equal-slope case.

In particular, if every \(D_{i,a}=K^*\),

\[
 L_{ij}(M-1)=|S_i||S_j|-|S_i\cap S_j|. \tag{7}
\]
The offsets can vary **arbitrarily** in the even-parity subspace without
changing (7).  For \(A_d=\bigcup_i(iM+B_i)\), no lower-block carry occurs
at \((k+1)M-1\), hence

\[
 r_{A_d}((k+1)M-1)
 =\sum_{i=0}^k\bigl(|S_i||S_{k-i}|-|S_i\cap S_{k-i}|\bigr).\tag{8}
\]

A concrete choice makes the right side asymptotically constant.  Put
\(b_i=\binom{2i}{i}4^{-i}\), \(s_i=\lfloor T b_i\rfloor\), and take
\(S_i=\{a_0,\ldots,a_{s_i-1}\}\), assuming \(\lfloor T\rfloor\le d-1\).
Since

\[
 \sum_{i=0}^k b_i b_{k-i}=1,\quad
 \sum_{i=0}^k b_i=(2k+1)b_k\le2\sqrt{k+1},
\]
(8) implies, uniformly for every \(k\ge0\),

\[
 0\le T^2-r_{A_d}((k+1)M-1)\le6T\sqrt{k+1}.\tag{9}
\]
For the lower bound, rounding removes at most
\(2T\sum_{i\le k}b_i\), and the intersection terms at most another
\(T\sum_{i\le k}b_i\).  With \(T^2=c\log M\) and any fixed
\(0<\delta<2\), (9) gives the **same** coefficient \(c\), uniformly at
all endpoints with \(0\le k\le T^{2-\delta}\).

This is a genuine exact non-product digit identity, but only for endpoint
sums and separately chosen finite fields.  Section 6 proves that the unmasked
model actually fails on nearby ordinary integers.

## 3. What the quadratic graph controls away from the endpoint

For graphs in (4), let \(x'=x+u\) and let \(v\) be the XOR/field sum of
the two ordinates.  Write \(\lambda=L(u)\).  Direct expansion gives

\[
 T_{\lambda,a+b}(x)
 =v+\lambda^3+bu+\eta_i+\eta_j,\qquad
 T_{\lambda,\Delta}(x)=\lambda^2L(x)+\lambda L(x)^2+\Delta x.
 \tag{10}
\]
The left side is an \(\mathbb F_2\)-linearized polynomial.  If
\(u\notin\{0,\kappa\}\), its leading term is \(\lambda x^4\), so each
fixed XOR target has at most four roots, for **every** pair of slopes.  If
\(u\in\{0,\kappa\}\) and \(a\ne b\), there is at most one root.  If
\(u\in\{0,\kappa\}\) and \(a=b\), the XOR equation is either impossible or
has all \(q\) roots before domain exclusions.  For \(a=b\) and nonexceptional
\(u\), its kernel is exactly \(\{0,\kappa,u,u+\kappa\}\).

The two exceptional directions can nevertheless be controlled for **ordinary
sums**, provided the offsets are small-support.  Let every \(\eta_i\) have
support in the first \(L\) field coordinates and even parity.  For a fixed
ordered pair of blocks and a common slope:

* If \(u=0\), the two input \(x\)'s coincide.  A fixed ordinary sum and
  their fixed XOR determine all \(x\)-coordinate bits, so there is at most
  one pair.
* If \(u=\kappa\), the ordinate XOR is
  \(w_a+\eta_i+\eta_j\), with weight at most \(L+2\).  A fixed ordinary
  sum and XOR fix the first graph ordinate outside this support.  There are
  at most \(2^{L+2}\) possible ordinates, and
  \(P(x)+ax+\eta_i\) has degree 6, hence at most six preimages per
  ordinate.  The count is at most \(6\,2^{L+2}\).

This uses the exact integer identity
\(z+z'=(z\mathbin{\mathrm{xor}}z')+2(z\mathbin{\mathrm{and}}z')\).
It remains true under arbitrary masks.  With the nested \(s_i\)'s above,
let \(E_k(t)\) be the number of representations of \(kM+t\),
\(0\le t<M\), having a common slope and \(u\in\{0,\kappa\}\).  Both
block-carry possibilities yield

\[
 E_k(t)\le4(1+24\,2^L)T\sqrt{k+1}. \tag{11}
\]
Indeed, the common-slope counts sum to at most
\(T\sum_{i\le k}b_i\) for each of the two block-index sums.  For
\(k\le T^{2-\delta}\) and \(2^L\le T^{\delta/4}\), (11) is
\(O(T^{2-\delta/4})=o(T^2)\), uniformly in **every** lower digit \(t\).
The nonexceptional contribution is not yet controlled: a bound of four per
XOR target does not bound the number or correlation of the carry paths.

## 4. APN cubic intercepts: another exact XOR identity

For complete graphs \(G_H=\{(x,x^3+\beta):x\in K,\beta\in H\}\),
let \(R_{H,J}(u,v)\) count ordered representations under field/XOR
addition.  If \(u\ne0\), put
\(\widehat H(z)=\sum_{\beta\in H}(-1)^{\operatorname{Tr}(z\beta)}\).
The APN derivative \((x+u)^3+x^3=u^3+u^2x+ux^2\) gives

\[
 R_{H,J}(u,v)=|H||J|
 +(-1)^{\operatorname{Tr}(1+v/u^3)}
   \widehat H(u^{-3})\widehat J(u^{-3}).\tag{12}
\]
This follows because \(z^2+z=t\) has \(1+(-1)^{\operatorname{Tr}t}\)
solutions.  At the all-ones integer \(M-1\), (12) is an exact **ordinary**
sum identity with \(u=v=\kappa\).

One cannot simply demand XOR-flatness of \(O(\sqrt d)\) complete intercept
graphs.  For nonempty \(H,J\) and odd \(d\), if \(|H|+|J|-2<d\), choose nonzero \(z\)
orthogonal under trace to all differences within \(H\) and within \(J\).
Then \(|\widehat H(z)|=|H|\), \(|\widehat J(z)|=|J|\), and the cube map is a
permutation, so \(z=u^{-3}\) for some \(u\ne0\).  As \(v\) varies, (12)
takes both values \(0\) and \(2|H||J|\).  For even \(d\), the same holds
whenever the orthogonal subspace has more than \(1+2\sqrt q\) elements:
the order-three multiplicative-character/Gauss-sum bound ensures that it
contains a nonzero cube.  These XOR holes do **not** by themselves imply
ordinary-sum holes; carries have not been discarded.

### A single explicit infinite set with the right coefficient on a subsequence

This subsection is an all-scale-compatible example, **not** a solution.  Put
\(d_j=2^{2^j}\) and choose a computable field tower
\(K_j=\mathbb F_{2^{d_j}}\subset K_{j+1}\), with compatible bases beginning
with 1.  For example, at each step use the lexicographically first monic
irreducible polynomial of degree \(d_j\) over \(K_j\), and extend the old
basis by its power basis.  Let \(\kappa_j\) be the sum of the basis elements,
\(M_j=4^{d_j}\), and \(s_j=\lfloor\sqrt{d_j}\rfloor\).

Construct nested \(S_j\subset K_j\) with \(|S_j|=s_j\) as follows.  Add
\(s_j-s_{j-1}\) elements of \(K_j\setminus K_{j-1}\), with the ceiling
half of them having sign \(+1\) and the floor half sign \(-1\) for the
character
\(\psi_j(\beta)=(-1)^{\operatorname{Tr}_{K_j/\mathbb F_2}(\beta/\kappa_j^3)}\),
choosing the first available elements in coordinate order.  At \(j=0\), take
\(S_0=\{0\}\).  The character is nontrivial, so each sign class
has \(|K_j|/2\) elements; after excluding the old field there are enough
choices.  Set \(\mathcal T=\bigcup_jS_j\) and define once and for all

\[
 A=\{I(x,x^3+\beta):x\in\bigcup_j K_j,\ \beta\in\mathcal T\}.
 \tag{12a}
\]
Here \(I\) uses the compatible infinite basis.  This set is computable:
for a given integer, decode its two coordinates into a sufficiently large
\(K_j\), recover \(\beta=y+x^3\), and check membership in \(S_j\).
Since new labels lie outside the old fields, \(\mathcal T\cap K_j=S_j\),
and its exact prefix is the union of the \(s_j\) disjoint complete graphs.
The new labels are balanced and the old labels contribute at most
\(s_{j-1}=o(s_j)\) to the character sum.  Therefore (12) gives

\[
 r_A(M_j-1)=s_j^2+o(s_j^2)\sim\frac{\log M_j}{\log4}.\tag{12b}
\]
This is one infinite digit-coupled set and one fixed coefficient, with
exactly compatible prefixes, but only along a sparse subsequence.  It is
provably not an Erdős-66 witness: half of each graph lies in the upper half
of \([0,M_j)\), so the averaging argument of Section 7 gives some
\(n_j\in[M_j/8,M_j)\) with
\(r_A(n_j)\le(6/7)s_j^2\).  Thus its normalized representation function
has limsup at least \(1/\log4\) and liminf at most \(6/(7\log4)\).  In particular,
(12b) cannot be promoted to a uniform statement by merely choosing compatible
full graphs.

## 5. Any large affine binary graph has an ordinary-sum spike

Let \(V\subset\{0,1\}^{2d}\) be any affine \(\mathbb F_2\)-subspace of
dimension \(d\), interpreted as integers in \([0,4^d)\).  Then some
\(n\) satisfies

\[
 2^{d/8-1}\le n<2\cdot4^d,\qquad r_V(n)\ge2^{d/8}. \tag{13}
\]
More generally, if \(B\subset V\) has \(|B|\ge(1/2+\epsilon)2^d\), then
some such \(n\) has \(r_B(n)\ge2\epsilon\,2^{d/8}\).

Proof.  Let \(U\) be the associated linear space, and let \(m\le2d\) be
the number of coordinates that are nonconstant on \(V\).  Choose \(d\)
independent coordinate functionals as pivots and select their values
independently with probability \(3/4\) of being 1.  Every other active
coordinate is a nonzero linear form in the pivots.  If it involves \(r\)
pivots, its probability of being 1 is \([1-(-1/2)^r]/2\ge3/8\).  Hence
there is \(h\in U\) with

\[
 \operatorname{wt}(h)\ge(3d/4)+3(m-d)/8,
 \quad d-m+\operatorname{wt}(h)\ge d/8.\tag{14}
\]
For each \(z\in V\), also \(z\mathbin{\mathrm{xor}}h\in V\), and its
ordinary sum with \(z\) is
\(h+2(z\mathbin{\mathrm{and}}\neg h)\).  Only the
\(m-\operatorname{wt}(h)\) active zero positions of \(h\) can change this
sum, so at most \(2^{m-\operatorname{wt}(h)}\) sums occur among the
\(2^d\) ordered pairs.  Pigeonhole and (14) prove (13).
The nonzero integer \(h\) has weight at least \(d/8\), and the selected
sum is at least \(h\), proving the lower bound on \(n\).  For \(B\),
\(|B\cap(B\mathbin{\mathrm{xor}}h)|\ge2\epsilon 2^d\) by inclusion-exclusion.

Consequently an infinite \(A\) containing, at arbitrarily large \(d\), a
fixed-positive-density subset of such an affine graph in \([0,4^d)\) cannot
have \(r_A(n)=O(\log n)\).  This covers full interleaved binary linear
and Frobenius graphs, including all but \(o(2^d)\) points of one such graph.
It does not cover the nonlinear graphs (2), nor arbitrary sparse masks.

## 6. Cross-length obstruction, even with arbitrary graph masks

Let \(K\subset K'\) be finite binary fields, \(d=\dim_{\mathbb F_2}K\),
and choose an \(\mathbb F_2\)-basis of \(K'\) beginning with a basis of
\(K\), followed by \(\omega\notin K\).  Use the same interleaving \(I\)
and \(M=4^d\).  Fix \(r\ge1\).  Suppose
\(A\cap[0,4M)\) is contained in a union of \(s\) graphs

\[
 \bigl\{I(x,a_hx^{2^r+1}+L_h(x)+\beta_h):x\in D_h\bigr\},\tag{15}
\]
where \(a_h\in K^*\), \(L_h\) is any linearized polynomial with
coefficients in \(K\), \(\beta_h\in K'\), and each domain
\(D_h\subset K'\) is **arbitrary**.  Graphs can overlap.  Then

\[
 \boxed{r_A(4M-1)\le 2^{r+2}s.}\tag{16}
\]
Proof.  In blocks \(B_i=\{z<M:iM+z\in A\}\), \(i=2,3\) means
\(x=x_0+\omega\), \(y=y_0+\epsilon\omega\), for
\(x_0,y_0\in K\) and \(\epsilon\in\{0,1\}\).  Choose a \(K\)-linear
functional \(\phi:K'\to K\) with \(\phi(K)=0\), \(\phi(\omega)=1\).
For one graph, the condition \(\phi(y)=\epsilon\) is a polynomial equation
in \(x_0\), of degree exactly \(2^r\): its leading term is
\(a_h x_0^{2^r}\).  This follows by expanding
\((x_0+\omega)^{2^r+1}\); \(L_h(x_0)\in K\) and contributes only a
constant after \(\phi\).  Thus each of \(B_2,B_3\) contains at most
\(2^r s\) points.  At \(4M-1\) the lower digits sum to \(M-1\), so

\[
 r_A(4M-1)=2L_{03}(M-1)+2L_{12}(M-1)
 \le2(|B_3|+|B_2|)\le2^{r+2}s.
\]
This includes varying curvatures and arbitrary nonuniform domains, as long
as the displayed coefficient restrictions hold.

For example, take any tower \(K_j=\mathbb F_{2^{d_j}}\subset K_{j+1}\)
with \(d_{j+1}=O(d_j)\), and any global set contained in
\(\{I(x,x^3+\beta):x\in\bigcup K_j,\ \beta\in\mathcal T\}\), with
arbitrary masks.  If \(|\mathcal T\cap K_j|=O(\sqrt{d_j})\), then all
points below \(4M_j\) use \(\beta\in K_{j+1}\), and (16) gives
\(r_A(4M_j-1)=O(\sqrt{d_j})=o(\log M_j)\).  Thus the natural compatible
cubic/APN intercept tower with \(\sqrt m\) graph labels fails at **adjacent
bit lengths**, even after arbitrary domain thinning.  Any such tower that
could satisfy the desired law must have at least
\((c\log4/8+o(1))d_j\) intercepts in \(K_{j+1}\).  Growing the number of
labels, changing the coding, or using coefficients coupled to the extension
can evade this particular bound.

There is an analogous obstruction for a common *slope* pencil.  Suppose
\(A\) is contained in the graphs \(y=P(x)+aQ(x)\), \(a\in\mathcal T\),
where \(P,Q\) preserve every \(K_j\), and \(Q\) is a fixed nonconstant
polynomial of degree \(D\).  In block 1, \(x\in K_j\) and
\(y\in\omega+K_j\).  Necessarily \(a\in K_{j+1}\setminus K_j\), and for
one \(a\) the quotient condition \(aQ(x)+K_j=\omega+K_j\) fixes the
value of \(Q(x)\), hence has at most \(D\) solutions.  Thus, with arbitrary
masks,

\[
 r_A(2M_j-1)\le2D\,|\mathcal T\cap K_{j+1}|.\tag{17}
\]
Again \(O(\sqrt{d_j})\) labels on a bounded-ratio tower cannot work.
Neither (16) nor (17) excludes more general, scale-coupled graph families.

## 7. The exact remaining carry and compatibility gap

The unmasked construction of Section 2 cannot satisfy the requested
all-integer estimate even at one scale.  Its first block has
\(|B_0|=s_0(q-1)\), and exactly \(s_0q/2\) of those points lie in the upper
half of \([0,M)\), because the highest encoded bit is a free bit of \(x\).
Pairs from this upper half sum to at least \(M\).  Hence

\[
 \sum_{n<M}r_{A_d}(n)
 \le s_0^2\bigl((q-1)^2-q^2/4\bigr).
\]
Averaging over \(M/8\le n<M\) shows that some such \(n\) has
\(r_{A_d}(n)\le(6/7+o(1))s_0^2\), while
\(r_{A_d}(M-1)=s_0(s_0-1)\).  Since both logarithms are
\(\log M+O(1)\), there is a fixed relative error.  Thus masks are necessary,
not an optional cosmetic modification.  More precisely, a compatible family
would need, for every fixed \(0<\theta\le1\),
\[
 |B_0\cap[0,\theta M)|\sim
 2\sqrt{c/\pi}\,\sqrt{M\log M}\,\sqrt\theta.\tag{18}
\]
Since each graph has at most \(q\) points, (18) at \(\theta=1\) requires
\(|S_0|\ge(2/\sqrt\pi+o(1))T\) when \(T^2=c\log M\).  Merely deleting
points from the \(|S_0|\sim T\) model cannot even reach the necessary mass;
one must also add slopes and control the masked incidence.  Equation (6) is
the exact masked endpoint incidence that must replace (7).  The separate
`GraphMaskedPrefix.md` constructs, for each large dimension, an explicit
masked nonlinear graph union with the correct square-root prefix profile,
the exact endpoint count, and negligible same-slope exceptional directions.
It also proves that the natural bounded-ratio subfield-tower assembly of
these very graphs is impossible, even with arbitrary masks and all
graph perturbations of degree at most four.  The finite masks do not control regular
carry paths.

For ordinary carries at an arbitrary target digit \(t<M\), the following is
an exact path formulation.  Let \(t_j\) be its \(2d\) bits, let \(c_0=0\),
\(c_{2d}=\epsilon\in\{0,1\}\), and set \(h_j=t_j\oplus c_j\).  A carry
path is admissible precisely when \(h_j=1\) implies \(c_{j+1}=c_j\).  If
\(h_j=0\), both input bits are fixed to \(c_{j+1}\); if \(h_j=1\), they
are opposite.  Every representation of \(t+\epsilon M\) occurs for exactly
one such path.  Decode \(h\) into \((u,v)\), solve (10), then retain only
roots satisfying the bit restrictions.  Thus (10) plus this finite automaton
is an exact ordinary-sum formula, not an assertion that XOR addition is
ordinary addition.

A successful extension of the lemma would have to construct **one compatible
sequence of masked graphs**, rather than independently chosen fields and
windows, and prove uniformly for every target and every length that the sum
of these regular-root carry-path contributions has the required single
coefficient.  In addition, masks must have the square-root prefix profile
(1), and must repair the cross-length bottlenecks (16)--(17).  No such
masked incidence, carry aggregation, or compatible extension is proved here;
per-path root bounds and the endpoint estimates alone do not imply it.

## 8. Verification

`python3 Submission/check_digital_graph_carry.py` checks the full and masked
endpoint equations, the linearized quartic and its kernel sizes, all carry
paths for two small graph pairs, the binomial-block identity and mass gap,
random affine-subspace spikes, the APN Walsh formula, compatible \(\mathbb F_4\)/\(\mathbb F_{16}\) prefixes, and masked Gold-graph
cross-length bounds in explicit finite fields.  The separate SymPy script
`Submission/symbolic_digital_graph_carry.py` verifies the characteristic-two
polynomial identities and the cross-length high coefficients for exponents
3 and 5.  These checks do not prove any all-scale asymptotic or fill the
gaps above.
