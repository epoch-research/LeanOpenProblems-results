# One explicit all-scale digital set with long calibrated endpoint windows

## Statement and limitation

All representations are ordered and logarithms are natural.  There is an
explicit, computable **single** set \(A\subseteq\mathbb N\) with the following
properties.  Put

\[
 L_m=\max\!\left(1,\left\lfloor\frac{2^{\lfloor(m-1)/2\rfloor}}m\right\rfloor\right)
       =\Theta(2^{m/2}/m).
\]

1. For every sufficiently large \(m\), **every** integer in the consecutive
   window \(2^m-L_m\le n\le2^m-1\) satisfies the exact formula
   \[
     r_A(n)=2\lfloor m/2\rfloor.
   \tag{1}
   \]
   In particular, the coefficient in all these windows is the same:
   \(r_A(n)\sim (\log n)/\log2\), uniformly within each window.
2. For every \(m\ge2\), the immediately preceding target is a hole:
   \[
     r_A(2^m-L_m-1)=0.\tag{2}
   \]
   Thus this \(A\) is **not** a solution of Erdős 66.
3. For all real \(X\ge2\),
   \[
     |A\cap[0,X)|=
       \frac{2}{\sqrt{\pi\log2}}\sqrt{X\log X}+O(\sqrt X).
   \tag{3}
   \]
   For every fixed integer \(q\ge1\) and residue \(r\),
   \[
     |\{a<X:a\in A,\ a\equiv r\pmod q\}|
       =\frac{2}{q\sqrt{\pi\log2}}\sqrt{X\log X}
          +O_q(\sqrt X).\tag{4}
   \]

In (3), the constant is exactly the necessary Tauberian constant for the
coefficient \(c=1/\log2\).  These are compatible windows at **every** sufficiently
large bit length, not independently selected finite examples; the ordinary
cross-length terms are counted exactly.  Nevertheless their union has density
zero, and (2) gives a proven failure at each bit length.  The missing global
extension is stated precisely in the final section.  This is not a claim that
Erdős 66 is solved.

## 1. A finite reflection interpolation lemma

Let \(B\subset[0,M)\), let \(1\le L\le M/2\), and suppose
\(B\cap[M-L,M)=\varnothing\).  Let \(S\subset B\) be a set of anchors such
that each \(b\in S\) has no other \(B\)-point at distance at most \(L\).
Assign to each anchor a target index \(t(b)\in\{0,\ldots,L-1\}\), and put
\[
 P=\{2M-1-t(b)-b:b\in S\},\qquad
 \mathcal S=\{2M-1-t-b:b\in B,\ 0\le t\le L\}\cap[M,2M).
\tag{5}
\]
Assume \(P\subset[M,2M)\), and let \(C\subset[M,2M)\) contain \(P\) but
have \((C\setminus P)\cap\mathcal S=\varnothing\).  Then, exactly,
\[
 r_{B\cup C}(2M-1-t)=
 \begin{cases}
  2\,|\{b\in S:t(b)=t\}|,&0\le t<L,\\
  0,&t=L.
 \end{cases}\tag{6}
\]

Indeed \(B+B\) misses these targets: if \(x+y=2M-1-t\) with
\(x,y<M\), then \(x,y\ge M-t\), impossible for \(t\le L\).  Also
\(C+C\ge2M\).  The shadow excludes every cross-pair except possibly those
using a forced point \(p=2M-1-t(b)-b\).  If \(p+b'=2M-1-t\), then
\(b'-b=t(b)-t\), whose absolute value is at most \(L\).  Isolation gives
\(b'=b\) and then \(t=t(b)\).  The forced points are distinct: equality of
two of them would similarly put two distinct anchors within \(L\) of one
another.  Each cross-pair has two orders.  This proves (6) in ordinary
integer addition, for all low-bit carry patterns, not merely for XOR.

The lemma interpolates any nonnegative target vector whose entries are
bounded by the available isolated anchors.  The construction below obtains
all its anchors from the **actual frozen prefix**, prevents any extraneous
cross-length term, and also retains the required all-scale density.

## 2. Exact rational weights

For \(n\ge2\), let \(\ell=\lfloor\log_2 n\rfloor\) and define
\[
 \gamma_\ell=\frac{\lfloor\sqrt\ell\rfloor\binom{2\ell}{\ell}}{4^\ell},
 \quad
 u_n=\operatorname{isqrt}\!\left(\left\lfloor
          \frac{2^{2\ell}\ell}{n+1}\right\rfloor\right),
 \quad
 p_n=\min\!\left(1,\gamma_\ell\frac{u_n}{2^\ell}\right).
 \tag{7}
\]
Set \(p_0=1,p_1=0\).  Thus \(0\le p_n\le1\), and every weight in the
\(\ell\)-th dyadic block has the common denominator \(D=2^{3\ell}\).
Put \(W_n=Dp_n\in\mathbb Z\).  Stirling's formula and the integer square
root give the uniform estimate
\[
 p_n=\frac1{\sqrt{\pi\log2}}\sqrt{\frac{\log n}{n}}
       +O(n^{-1/2}).\tag{8}
\]
Indeed \(\gamma_\ell=1/\sqrt\pi+O(\ell^{-1/2})\),
\(u_n/2^\ell=\sqrt{\ell/(n+1)}+O(2^{-\ell})\), and the minimum in (7)
is inactive eventually.  Summing (8) and comparing with an integral yields
\[
 \sum_{n<X}p_n=
 \frac{2}{\sqrt{\pi\log2}}\sqrt{X\log X}+O(\sqrt X).\tag{9}
\]

## 3. The explicit digital recursion

Start with \(A\cap[0,2)=\{0\}\).  At stage \(m\ge2\), the prefix
\(B=A\cap[0,M)\) is frozen, where \(M=2^{m-1}\).  Put
\[
 L=L_m,\quad g=g_m=4L_{m+1},\quad k=\lfloor m/2\rfloor.\tag{10}
\]
Choose eligible anchors \(b\in B\) satisfying
\[
 M/2+L+1\le b\le3M/4,\quad
 g\le b\le M-g-L,\quad
 (B\setminus\{b\})\cap[b-L,b+L]=\varnothing.\tag{11}
\]
Scan these anchors in increasing order, retaining an anchor only if it is
more than \(g+L\) from the previous retained anchor, and stop after retaining
\(kL\) anchors if that many exist.  If fewer exist, retain all that pass.
Enumerate the retained anchors as \(b_0,b_1,\ldots\), and assign
\(t(b_i)=\lfloor i/k\rfloor\).  Thus each \(t<L\) receives at most \(k\)
anchors; if the list has length \(kL\), it receives exactly \(k\).
Form \(P\) and \(\mathcal S\) from (5).

All forced points are in \([M+g,2M-g)\), and their mutual distances exceed
\(g\): the bounds on \(b\) give the first statement, and the separation
\(>g+L\) of the anchors gives the second.  Exclude the following positions
from automatic selection in \([M,2M)\):

* the shadow \(\mathcal S\), including \(P\);
* the two guard intervals \([M,M+g)\) and \([2M-g,2M)\), intersected with
  the block;
* all integers within distance \(g\) of a forced point.

Write \(U\) for the remaining allowed positions.  To choose a well-spaced
subset of \(U\) with the prescribed weights, define
\[
 r_m=\max\!\left(1,\left\lfloor\log_2
             \lfloor\log_2(m+2)\rfloor\right\rfloor\right),\quad
 F_m=\max(2,r_m!),\quad
 Q_m=F_m\left\lceil\frac{g+1}{F_m}\right\rceil.\tag{12}
\]
Then \(Q_m>g\), \(Q_m=O(L)\) as \(m\to\infty\), and every fixed modulus
\(q\) divides \(Q_m\) for all sufficiently large \(m\).  For the second
claim, \(F_m=m^{o(1)}\), whereas \(L\asymp2^{m/2}/m\).

For each residue \(a\bmod Q_m\), list the elements of \(U\) in that residue
in increasing order.  Let \(S_n\) be the sum of their numerators \(W_u\)
for \(u<n\).  Give the residue a phase \(\theta_a\in\{0,\ldots,D-1\}\),
where \(D=2^{3(m-1)}\), and mark \(n\) as a candidate if
\[
 \left\lfloor\frac{S_n+W_n+\theta_a}{D}\right\rfloor>
 \left\lfloor\frac{S_n+\theta_a}{D}\right\rfloor.\tag{13}
\]
The floor difference is 0 or 1.  In any initial portion of a residue class,
the number of candidates differs from the sum of its \(p_n\)'s by less than
1.

The phases are chosen by a **finite deterministic search**, not by an
unfixed probabilistic choice.  Consider independent uniform phases only to
compute expectations.  Every allowed \(n\) is then a candidate with
probability exactly \(p_n\).  If two positions are at distance at most \(g\),
they lie in distinct residue classes since \(Q_m>g\), so their indicators
are independent.  Let \(Z\) be the number of unordered candidate pairs at
distance at most \(g\).  Then
\[
 \mathbb EZ=\sum_{\substack{u<v\text{ in }U\\v-u\le g}}p_up_v
     \le gM\max_{M\le n<2M}p_n^2.\tag{14}
\]
Process residues in order.  For each, enumerate its \(D\) possible phases
and choose the smallest phase minimizing the conditional expectation of
\(Z\), with all later phases still independent and uniform.  Exact rational
arithmetic determines the conditional expectation.  The minimum is at most
the average, so after all residues are fixed, the actual \(Z\) is at most
(14).  This defines the phases uniquely and computably.

Finally delete every candidate that has a smaller **candidate** within
\(g\) (the deletion rule refers to the original candidate set), and add the
survivors together with \(P\) to \(A\) in the new block.  The survivors are
mutually at distance \(>g\).  Each deletion is charged to a distinct
conflict pair, so at most \(Z\) points are deleted.  The forced points are
also \(>g\) apart, are separated by \(>g\) from all candidates, and are
outside both guards.  Consequently every new block has mutual separation
\(>g_m\) and is empty in its first and last \(g_m\) positions.  All choices
are finite and deterministic; the resulting union over stages is one
computable set.  Coupling to \(B\) through (11) and \(\mathcal S\) is
essential; this is not an independent product of digit sets.

## 4. Density and equidistribution at every scale

For large \(m\), \(L\asymp\sqrt M/m\), \(g=O(L)\), \(Q_m=O(L)\), and
\[
 \max_{M\le n<2M}p_n=O(\sqrt{m/M}),\qquad kL=O(\sqrt M).\tag{15}
\]
First, for any partial block, the candidate count is at most the sum of its
weights plus \(Q_m\).  Forced points only increase the count, while the
exclusions and deletions only decrease it.  Summing the upper bound through
all earlier blocks gives, independently of whether enough anchors exist,
\[
 |A\cap[0,X)|\le\sum_{n<X}p_n+O(\sqrt X),\qquad
 |B|=O(\sqrt{Mm}).\tag{16}
\]
The sum of \(O(\sqrt{2^{j-1}})\) over stages through the one containing
\(X\) is \(O(\sqrt X)\); finitely many initial stages are harmless.

The total \(p\)-weight of excluded positions in the current block is at
most
\[
 \bigl((L+1)|B|+(2g+1)kL+2g\bigr)\max p_n
 =O(\sqrt M).\tag{17}
\]
Here the three terms count the shadow, the forced neighborhoods and the
boundary guards, respectively; overlaps only improve the bound.  The first
term is \(O(Lm)\), and the second is
\(O(mL^2\sqrt{m/M})\), both \(O(\sqrt M)\).  Equation (14) also gives
\(Z=O(gm)=O(\sqrt M)\).  For every partial block, the discrepancy between
the number added and the sum of all its \(p_n\)'s is therefore at most
\[
 Q_m+kL+Z+\sum_{n\notin U}p_n=O(\sqrt M).\tag{18}
\]
Summing (18) over blocks and using (9) proves (3), with no assumption about
whether any endpoint window is fully populated.

For a fixed \(q\), eventually \(q\mid Q_m\).  Each residue modulo \(q\) is
then a union of entire phase classes, so the same proof gives discrepancy
\(O_q(\sqrt X)\) between its \(A\)-count and its \(p\)-weight sum.  The main
term in (8) is eventually decreasing, and its sums on fixed residue classes
are \(1/q\) of the full sum up to a bounded error; the \(O(n^{-1/2})\)
remainder contributes \(O(\sqrt X)\).  This proves (4).

## 5. Exact counts, including the cross-length terms

At the beginning of stage \(m\), the previous stage's last guard has length
\(g_{m-1}=4L_m\).  Since \(L_m\le M/2\), it follows that
\[
 B\cap[M-L_m,M)=\varnothing.\tag{19}
\]
This is also true initially at \(m=2\).  By the reflection lemma, irrespective
of whether the anchor list is full, the count at the target indexed by
\(0\le t<L\) is twice the number of retained anchors assigned to \(t\),
and the next target indexed by \(t=L\) has count zero.  Any future element
is at least \(2M\), so later stages cannot change any of these counts.
Thus (2) holds for every \(m\ge2\).

It remains to show that all \(kL\) anchors eventually exist.  From (3),
independently already proved,
\[
 |A\cap[M/2,3M/4]|\gg\sqrt{Mm}.\tag{20}
\]
Removing the first \(L+1\) positions leaves the same lower bound.  For
large \(m\), every remaining point automatically meets the two numerical
bounds in (11), and is isolated from all of \(B\) at distance \(L\):
points in the previous dyadic block have mutual distance \(>g_{m-1}=4L\),
while earlier points are below \(M/2\).  The values \(L_{m+1}/L_m\) are
bounded by 3, so \(g+L\le13L\).  Each point selected by the greedy scan
can remove at most seven eligible points, since all such points are
\(>4L\) apart.  Hence the scan finds \(\gg\sqrt{Mm}\) anchors unless it has
already stopped.  Because \(kL=O(\sqrt M)=o(\sqrt{Mm})\), the list has
length exactly \(kL\) for all sufficiently large \(m\).  Formula (6) then
proves (1).  This argument is not circular: (3) was proved even in stages
where the anchor list was incomplete.

## 6. The actual all-integer gap

The construction deliberately forbids one target next to each calibrated
window, so it is an explicit counterexample to the inference
“correct mass profile, residue equidistribution, and infinitely many growing
flat windows imply \(r_A(n)\sim c\log n\).”  It is not an Erdős 66 set.

For a proposed repair, the exact frozen-prefix equation makes the unproved
step concrete.  Write \(B=A\cap[0,M)\) and
\(C=\{a-M:a\in A\cap[M,2M)\}\).  For every \(0\le t<M\),
\[
 r_A(M+t)=r_B(M+t)+
   2\sum_{b=0}^{t}1_B(b)1_C(t-b).\tag{21}
\]
The first term is fixed before \(C\) is chosen; the second is a lower
triangular Boolean Toeplitz system, and the same \(C\) must work for **all**
\(t\).  The endpoint construction succeeds where the old-old term is zero
and isolated anchors decouple the target equations.  To solve the original
problem one would need, at every sufficiently large scale, a compatible
choice of \(C\) making the right side of (21)
\(c\log(M+t)+o(\log M)\) uniformly for all \(0\le t<M\), including the
previously frozen terms, with one fixed \(c>0\).  Neither the reflection
lemma nor the graph/carry identities in `DigitalGraphCarry.md` proves this
Boolean extension lemma.  In particular, pointwise no-carry identities,
per-path root bounds, and (3)--(4) do not control the highly correlated
ordinary-carry terms in the bulk.

## 7. Checks

`python3 Submission/check_all_scale_windows.py` compares the optimized
finite phase search against exhaustive phase enumeration, checks (6) for a
seeded full window and its neighboring hole, checks each stage of the actual
recursion through a finite horizon, and verifies the partial-prefix
rounding bound in every checked block and in small residue classes when
they divide the phase period.  The breakpoint sweep in this script
is an optimization of the finite search in Section 3; the construction above
can simply enumerate all phases.  These computations are checks, not the
proof of eventual anchor abundance or the asymptotics, which are given above.
`check_all_scale_nocarry.py` separately checks an older, shorter endpoint-only
variant.  See `DigitalGraphCarry.md` for the nonlinear polynomial-graph
identities, ordinary-carry path formulation, and graph-specific obstructions.
