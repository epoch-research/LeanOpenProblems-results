# A nonlinear graph prefix with the correct mass and an exact endpoint

## The finite theorem and its scope

For each sufficiently large \(d\), let \(q=2^d\), \(M=4^d\).  There is
an explicit set \(B_d\subset[0,M)\), obtained by masking
\(O(\sqrt d\log d)\) nonlinear binary-field graphs, for which
\[
 \boxed{\begin{aligned}
 \sup_{0\le X\le M}\left|
  |B_d\cap[0,X)|-2\sqrt{2d/\pi}\,\sqrt X\right|
      &\ll \frac{\sqrt d\,q}{\log d},\\
 r_{B_d}(M-1)&=2d=\frac{\log M}{\log2},\\
 \sup_n E_d(n)&\ll\sqrt d\log d=o(d).
 \end{aligned}}\tag{1}
\]
Here \(E_d(n)\) counts the ordered pairs from the **same** graph whose
field-abscissa XOR is either \(0\) or the all-ones field element.  The
last bound holds for ordinary integer sums, even after the masks.

Thus the exact endpoint coefficient is \(c=1/\log2\), and, uniformly for
fixed \(0<\theta\le1\),
\[
 |B_d\cap[0,\theta M)|=
 2\sqrt{c/\pi}\,\sqrt{M\log M}\,\sqrt\theta
  +o(\sqrt{M\log M}).\tag{2}
\]
This repairs the zeroth-block **mass** defect of the unmasked graph model
in `DigitalGraphCarry.md`, while preserving its nonlinear graph algebra and
its exact all-ones count.  It does **not** prove \(r_{B_d}(n)\sim c\log n\)
for other \(n\), nor that the \(B_d\)'s are prefixes of a single infinite
set.  In particular the independently constructed all-scale set in
`AllScaleNoCarry.md` is not claimed to have these graph masks.

All logarithms are natural unless a base is indicated; all representation
counts are ordered.  The proof below uses an elementary cubic character-sum
estimate, proved in Section 2, rather than an unproved flatness assumption.

## 1. Graphs and complement edges

Fix a binary field \(K=\mathbb F_{2^d}\) and any \(\mathbb F_2\)-basis
\(e_0,\ldots,e_{d-1}\).  To make the family canonical, enumerate monic
irreducible binary polynomials of degree \(d\), take the lexicographically
first, and use its polynomial basis; irreducibility is decidable.  Put
\(\kappa=\sum_i e_i\ne0\) and use
\[
 I(x,y)=\sum_{i=0}^{d-1}(2x_i+y_i)4^i,\qquad
 L(x)=x^2+\kappa x,\quad P(x)=L(x)^3.
\tag{3}
\]
Here \(x=\sum x_ie_i\), \(y=\sum y_ie_i\).  Then \(P(x+\kappa)=P(x)\),
and the graph of \(P(x)+ax\) has no affine binary subspace of dimension
\(\ge3\); see equation (3) of `DigitalGraphCarry.md`.

Let
\[
 T=\lfloor\sqrt{2d}\rfloor,\quad
 h=\lfloor\log_2 d\rfloor,\quad
 s=\min(d-1,Th).\tag{4}
\]
For even \(d\), take \(w_j=e_j\), and for odd \(d\), take
\(w_j=e_0+e_{j+1}\), in each case for \(0\le j<s\).  Define
\(a_j=w_j/\kappa\) and
\[
 G=\{I(x,P(x)+a_jx):1\le j+1\le s,\ x\in K^*\}.\tag{5}
\]
The graphs in \(G\) are disjoint because \(x\ne0\) and the \(a_j\)'s are
distinct.  Each \(w_j\) has Hamming weight at most 2 and parity opposite
to that of \(\kappa\).

Two encoded points sum to \(M-1\) exactly if both field coordinates XOR
to \(\kappa\).  For an ordered pair of graph labels \((i,j)\), the necessary
abscissas are \(x\) and \(x+\kappa\), and their ordinate equation is
\[
 (a_i+a_j)x=\kappa+w_j.\tag{6}
\]
If \(i=j\), parity makes (6) impossible.  If \(i\ne j\), it has a unique
solution, which is neither \(0\) nor \(\kappa\) by the same parity check.
Consequently the complement involution \(z\mapsto M-1-z\) pairs exactly
\(s(s-1)\) graph points, in
\[
 N_E=\frac{s(s-1)}2\tag{7}
\]
disjoint unordered edges.  Since \(s\sim\sqrt{2d}\log_2d\), eventually
\(N_E\ge d\).

## 2. Elementary uniformity of the full graphs

Let \(\operatorname{Tr}\) be the field trace to \(\mathbb F_2\).  For
\(t\ne0\) and arbitrary \(b\in K\),
\[
 \left|\sum_{z\in K}(-1)^{\operatorname{Tr}(tz^3+bz)}\right|
 \le2\sqrt q.\tag{8}
\]
For completeness, square the absolute value and write the shift as \(u\).
The inner sum over \(z\) is the sum of the linear character
\(\operatorname{Tr}(tu^2z+tu z^2)\).  It vanishes unless
\[
 tu^2+(tu)^{2^{d-1}}=0.
\]
Squaring gives \(tu(tu^3+1)=0\), so at most four \(u\)'s survive.  Each
inner sum has magnitude at most \(q\), proving (8).

The map \(L\) is \(\mathbb F_2\)-linear, with kernel \(\{0,\kappa\}\) and
hyperplane image.  If \(\operatorname{Tr}(b\kappa)=1\), the terms at
\(x,x+\kappa\) cancel.  Otherwise the character \(\operatorname{Tr}(bx)\)
factors through \(L(x)\), say as \(\operatorname{Tr}(\beta L(x))\).
Writing the image-hyperplane indicator as
\((1+(-1)^{\operatorname{Tr}(\tau z)})/2\), for some \(\tau\ne0\), and
using the two-to-one map \(L\) gives two sums of the form (8).  Therefore
\[
 \left|\sum_{x\in K}(-1)^{\operatorname{Tr}(tP(x)+bx)}\right|
 \le4\sqrt q\qquad(t\ne0).\tag{9}
\]
When \(t=0,b\ne0\), the sum is zero.  Adding \(a_jx\) only changes \(b\),
so every nontrivial binary Walsh coefficient of each complete graph in (5)
has magnitude at most \(4\sqrt q\).  Removing \(x=0\) changes a count by
at most 1.

An interval \([0,X)\subset[0,M)\) is a disjoint union of at most \(2d\)
dyadic prefix cylinders.  Expanding each cylinder indicator into its Walsh
characters and using (9), uniformly in the slope and in \(X\),
\[
 \sup_{0\le X\le M}\left|
 |G\cap[0,X)|-\frac{sX}{q}\right|\ll sd\sqrt q.\tag{10}
\]
This estimate does not assert anything about convolution or carries.  It
also gives a stronger graph-count obstruction: if arbitrary masks of
\(s_d\) graphs \(y=P(x)+a_hx+\eta_h\) have the necessary prefix profile
(2) for **every fixed** \(\theta>0\), then necessarily
\[
 s_d/\sqrt d\longrightarrow\infty.\tag{10a}
\]
Otherwise some subsequence has \(s_d\le C\sqrt d\).  The graph bound at a
sufficiently small fixed \(\theta\) is then at most
\((C\theta+o(1))\sqrt d\,q\), while (2) requires
\((2\sqrt{2/\pi}\sqrt\theta+o(1))\sqrt d\,q\), a contradiction.  This
holds even for overlapping graphs and arbitrary masks.  Thus a constant
multiple of \(\sqrt d\) macroscopically equidistributed graph languages
cannot provide the full square-root prefix shape; the slowly diverging
factor in (4) is not an artifact of the proof.

## 3. A computable square-root mask

Put
\[
 \gamma=\frac{\lfloor\sqrt d\rfloor\binom{2d}{d}}{4^d}
   =\frac1{\sqrt\pi}+O(d^{-1/2}),\quad
 A=\frac{\gamma Tq}{s},\quad
 D=M.\tag{11}
\]
For each \(0\le z<M\), define the rational weight
\[
 \rho(z)=\frac1D\min\!\left(D,\left\lfloor
 \frac{D\gamma Tq}{s\,\lfloor\sqrt{z+1}\rfloor}\right\rfloor\right).
\tag{12}
\]
These are decreasing numbers in \([0,1]\), all with denominator \(D\).
List \(G\) in increasing integer order.  Include \(z\in G\) in \(B^0_d\)
exactly when the floor of the cumulative sum of \(\rho\) increases at
\(z\).  Because \(\rho\le1\), the indicator is Boolean, and for every
\(X\),
\[
 \left||B^0_d\cap[0,X)|-
         \sum_{z\in G\cap[0,X)}\rho(z)\right|<1.\tag{13}
\]
This is a finite deterministic rule, using only rational arithmetic and
integer square roots.

By summation by parts, (10) and monotonicity of \(\rho\) imply
\[
 \sum_{z\in G\cap[0,X)}\rho(z)
 =\frac{s}{q}\sum_{0\le z<X}\rho(z)+O(sd\sqrt q).\tag{14}
\]
Uniformly in \(0\le X\le M\),
\[
 \sum_{0\le z<X}\rho(z)
 =2A\sqrt X+O(A^2+A\log(q+1)+1).\tag{15}
\]
To see this, first remove the denominator-\(D\) rounding, whose total
error is at most 1.  Replacing \(\lfloor\sqrt{z+1}\rfloor\) by
\(\sqrt{z+1}\) costs \(O(A\log(q+1))\): group the terms with equal integer
square root.  Finally compare the decreasing sum with the integral of
\(\min(1,A/\sqrt x)\).  The latter differs from \(2A\sqrt X\) by at most
\(A^2\), including the case \(X<A^2\).

Combining (13)--(15),
\[
 \sup_{X\le M}\left||B^0_d\cap[0,X)|-2\gamma T\sqrt X\right|
 \ll \frac{T^2q}{s}+T\log q+sd\sqrt q+1.\tag{16}
\]
All constants here are absolute.  With \(s\sim T\log_2d\), the first
term is \(O(\sqrt d\,q/\log d)\); the other terms are smaller.  Moreover
\(|\gamma T-\sqrt{2d/\pi}|=O(1)\), which costs only \(O(q)\) uniformly
in \(X\).  The factor \(h=\lfloor\log_2d\rfloor\) may be replaced by any
computable integer sequence \(h_d\to\infty\) with \(h_d=o(\sqrt d)\); the
same argument gives prefix error \(O(\sqrt d\,q/h_d)\) and still gives
\(s=o(d)\).  Thus the number of labels can approach the necessary
\(\sqrt d\,\omega(1)\) scale arbitrarily slowly.

## 4. Exact endpoint editing and exceptional directions

Order the \(N_E\) disjoint complement edges lexicographically.  Starting
from \(B^0_d\), force both endpoints of the first \(d\) edges into the set;
for every other edge, delete its smaller endpoint if present.  Let the
result be \(B_d\).  Because the edges are disjoint, this changes at most
\(N_E+d=O(s^2)\) points, keeps \(B_d\subset G\), and leaves **exactly**
\(d\) complement edges.  Thus \(r_{B_d}(M-1)=2d\).  The edit cost
\(O(s^2)\) is negligible relative to the error in (16), proving the first
two lines of (1).

For the last line, consider one fixed graph \(y=P(x)+ax\), with
\(w=\kappa a\) of weight at most 2.  If the abscissa XOR is \(0\), both
points coincide, so any ordinary target receives at most one such ordered
pair from that graph.  If the abscissa XOR is \(\kappa\), the ordinate XOR
is \(w\).  The identity
\[
 z+z'=(z\mathbin{\mathrm{xor}}z')+2(z\mathbin{\mathrm{and}}z')
\]
shows that a fixed ordinary target and fixed XOR determine every ordinate
bit outside the support of \(w\); hence there are at most four possible
first ordinates.  For each ordinate, \(P(x)+ax=y\) is a degree-six equation
and has at most six roots.  Thus at most \(1+24=25\) such pairs per graph
contribute to a fixed target.  Arbitrary masks cannot increase this bound,
so \(E_d(n)\le25s=O(\sqrt d\log d)=o(d)\).

## 5. A genuine cross-length obstruction to these graphs

The obvious subfield-tower version of this graph family is not merely
unproved: it is incompatible with the required prefix mass even with
arbitrary masks.  Let \(K\subset K'\) be binary fields with
\(\dim_{\mathbb F_2}K=d\), and choose a basis of \(K'\) that begins with a
basis of \(K\).  Let \(\kappa'\) be the sum of the whole extended basis, so
\(\kappa'\notin K\), and define \(P_{\kappa'}(x)=(x^2+\kappa'x)^3\).
For arbitrary \(Q_h\in K'[X]\) of degree at most 4 and arbitrary masks
\(D_h\subset K'\), put
\[
 H=\bigcup_{h=1}^s\{I(x,P_{\kappa'}(x)+Q_h(x)):x\in D_h\}.
\]
The encoding uses the extended basis.  Then
\[
 \boxed{|H\cap[0,4^d)|\le5s.}\tag{17}
\]
If each \(Q_h(x)=a_hx\) and the masks omit \(x=0\), the bound improves to
\(4s\).  Indeed, a number below \(4^d\) has both field coordinates in
\(K\).  Choose a \(K\)-linear functional \(\phi:K'\to K\) satisfying
\(\phi(K)=0\) and \(\phi(\kappa')=1\).  For \(x\in K\), the necessary
condition that the ordinate lie in \(K\) is
\[
 0=x^5+\phi(\kappa'^2)x^4+\phi(\kappa'^3)x^3
       +\phi(Q_h(x)).\tag{18}
\]
The right side is a nonzero degree-five polynomial over \(K\), because
\(\phi\) kills the \(x^6\) term and \(Q_h\) has degree at most 4.  It
therefore has at most five roots, with one graph point per root.  In the
homogeneous slope case, \(x=0\) is a root and at most four nonzero roots
remain.  This proves (17).

For example, on a tower with successive dimensions \(d\) and \(2d\), a
larger prefix lying in \(O(\sqrt d\log d)\) such graphs has only
\(O(\sqrt d\log d)\) points in the smaller prefix, contradicting the
required \(\asymp 2^d\sqrt d\) mass.  This applies regardless of how the
masks or degree-at-most-4 perturbations depend on the frozen prefix.  It
does not exclude non-subfield codings, many more graph labels, or a
modified polynomial family.

## 6. Clearly stated missing algebraic extension

The masks above are chosen separately at each dimension; changing \(d\)
also changes \(\kappa\), the slopes, and the endpoint edits.  Section 5
rules out their natural bounded-ratio subfield-tower assembly.  Even at a
single dimension, the endpoint edits do not control other ordinary sums.  For nonexceptional abscissa XOR \(u\), graph-pair matching reduces to
a linearized quartic with at most four roots, but an ordinary target may
admit many XOR/carry paths; their root and mask incidences are correlated.
The exact quartic and carry automaton are given in
`DigitalGraphCarry.md`, equations (10) and the path formulation in Section 7.
No uniform aggregation over those paths is proved here.

A sufficient further result would be a **single compatible** sequence of
masked graph prefixes whose path sums, including old/new cross-length pairs,
are \((1/\log2)\log n+o(\log n)\) uniformly for every \(n\).  Equation
(21) of `AllScaleNoCarry.md` gives the equivalent frozen-prefix Boolean
extension constraint.  The present theorem verifies the required global
mass shape and one exact endpoint for each separate field, and removes the
same-slope exceptional directions as a leading-order issue; it does not
supply this extension or a solution of Erdős 66.

`python3 Submission/check_graph_masked_prefix.py` checks the exact matching,
rounding, endpoint editing, sampled/all Walsh coefficients in several
small fields, exceptional-direction counts, and 300 instances of the
cross-length degree-five identity and bound.  The companion SymPy script
`symbolic_digital_graph_carry.py` checks that identity symbolically in a
quadratic extension.  The asymptotic conclusions are proved above; the
finite checks do not supply the missing compatibility or carry estimate.
