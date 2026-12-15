# A varying-curvature block window and its all-scale obstruction

This note supplements `AllScaleObstruction.md`. It gives an actual finite
window with ordinary sums and carries controlled, rather than assuming flat
cross-convolutions. It does **not** construct an Erdős 66 set: its zeroth
block has a provably incompatible prefix profile, and no extension lemma is
proved.

## The finite-window theorem

Fix \(c>0\) and \(0<\kappa<1\). For every sufficiently large odd prime \(p\),
set

\[
 M=p^2,\quad T=\sqrt{(c/\pi)\log M},\quad
 K_0=\lceil T^\kappa\rceil,\quad K_1=\lfloor T^{2-\kappa}\rfloor,\quad
 b=\ell=\lfloor T^{\kappa/64}\rfloor.
\]
There is a finite \(A_p\subset[0,(K_1+1)M)\) such that, with ordered
representation counts,

\[
 \sup_{K_0M\le n<(K_1+1)M}
 |r_{A_p}(n)-c\log n|
 =O_{c,\kappa}((\log p)^{1-\kappa/128}).\tag{W1}
\]
The prime, graph dictionary and all offsets are common across the whole
window. In particular, there are no uncontrolled carries at block
boundaries. The proof uses the classical Weil character-sum bound and the
bounded-differences inequality. Constants are not optimized.

## 1. One dictionary controls every prefix of graph counts

Let \(s_0=\lfloor T\rfloor\). There are signs
\(f_0,\ldots,f_{s_0-1}\in\{-1,1\}\) for which, simultaneously for all
\(1\le a,b\le s_0\),

\[
 \sum_h\left|\sum_{\substack{i+j=h\\0\le i<a,\ 0\le j<b}} f_i f_j\right|
 \le C\sqrt{ab(a+b)\log(T+2)}.\tag{W2}
\]
For proof, take independent fair signs. The expectation of the sum of the
squares of the inner coefficients is at most \(2ab\); Cauchy--Schwarz
bounds the expected left side by \(\sqrt{2ab(a+b)}\). Flipping \(f_r\)
changes the left side by at most
\(2(b\mathbf1_{r<a}+a\mathbf1_{r<b})\); the sum of the squared Lipschitz
constants is \(O(ab(a+b))\). Bounded differences and a union bound over
\(O(T^2)\) choices of \((a,b)\) give (W2).

Since \(s_0=O(\sqrt{\log p})\), a standard Weil expansion of the signs of
\(\alpha+h\) gives an \(\alpha\in\mathbb F_p\) with

\[
 \chi(\alpha+h)=f_h\quad(0\le h<s_0),\qquad
 \alpha+h\ne0,\qquad 2\alpha+h+j\ne0\quad(h,j<s_0).\tag{W3}
\]
Indeed the sign-pattern count is at least
\(p/2^{s_0}-O(s_0\sqrt p+s_0)\), and the last condition discards only
\(O(s_0)\) further values. Define distinct nonzero curvatures
\(a_h=(\alpha+h)^{-1}\), and for \(1\le s\le s_0\)

\[
 D_s=\{(x,a_hx^2):x\in\mathbb F_p^*,\ 0\le h<s\}\subset\mathbb F_p^2.
\]
The graphs making up \(D_s\) are disjoint because \(x=0\) is omitted.
Denote their ordered field-addition cross count by \(R_{a,b}(u,v)\).
The quadratic discriminant identity, with \(C_h(a,b)\) the coefficients in
(W2), gives

\[
 R_{a,b}(u,v)=ab+
 \sum_h C_h(a,b)\chi((2\alpha+h)v-u^2)+O(a+b),\qquad
 (u,v)\ne(0,0),\tag{W4}
\]
Indeed, for one ordered graph pair the discriminant is exactly
\(4a_i a_j((2\alpha+i+j)v-u^2)\), whose character is the summand in
(W4). Also \(R_{a,b}(0,0)=0\). The \(O(a+b)\) term is precisely the removal of
zero-abscissa roots: if \(u\ne0\), each of the two deleted cases fixes at
most one partner curvature; if \(u=0,v\ne0\), no deleted root occurs.
The last condition of (W3) makes every leading quadratic coefficient
nonzero. Thus if \(a,b\ge m\),

\[
 |R_{a,b}(u,v)-ab|\le
 C ab\left(\sqrt{\frac{\log(T+2)}m}+\frac1m\right)
 \quad((u,v)\ne(0,0)).\tag{W5}
\]

## 2. Exact carry kernel

For \(0\le i\le K_1\) set
\(s_i=\lfloor T/\sqrt{i+1}\rfloor\). Pick independent
\(\zeta_z\in\{0,\ldots,\ell-1\}\), uniformly, and hold each offset for
\(b\) consecutive blocks:

\[
 \eta_i=\zeta_{\lfloor i/b\rfloor},\qquad
 B_i=\{x+p\langle a_hx^2+\eta_i\rangle_p:
       1\le x<p,\ 0\le h<s_i\},\quad
 A_p=\bigcup_{i=0}^{K_1}(iM+B_i).
\]
Put \(L_{ij},H_{ij},Q_{ij}\) as in equations (9)--(10) of the companion
note. For \(t=u+pv\), let \(R^0_{a,b}(u,v)\) count the pairs in \(D_a,D_b\)
with their integer low digits adding to \(u\), rather than \(u+p\). Then
for \(a_{ij}=\eta_i+\eta_j\), exactly,

\[
 Q_{ij}(u+pv)=R_{s_i,s_j}(u,v-a_{ij}-1)
 +R^0_{s_i,s_j}(u,v-a_{ij})
 -R^0_{s_i,s_j}(u,v-a_{ij}-1),\tag{W6}
\]
where the second coordinates are taken modulo \(p\). Equation (W6) is an
identity in actual \(\mathbb Z/p^2\mathbb Z\), including both the low-digit
carry and high-digit wrap.

For fixed \(k\), define

\[
 W_k=\sum_{i=0}^{k-1}s_i s_{k-1-i},\quad
 w_{h,j,k}(a)=\#\{i:0\le i<k,\ h<s_i,\ j<s_{k-1-i},\
                          \eta_i+\eta_{k-1-i}=a\}.
\]
Each admissible index set on the right is a single interval, by monotonicity
of the \(s_i\). For an integer-supported kernel put
\(\mathrm{TV}(w)=\sum_a|w(a)-w(a-1)|\). Each no-carry cross count of one
graph pair is at most 2. Summing (W6) by graph pair and shifting the kernel
shows

\[
 \left|\sum_{i=0}^{k-1}Q_{i,k-1-i}(t)-W_k\right|
 \le \varepsilon W_k+\frac52\sum_{h,j}\mathrm{TV}(w_{h,j,k}),\tag{W7}
\]
where \(\varepsilon\) is the uniform relative error in (W5) for the relevant
\(s_i,s_j\). The coefficient 2 is the no-carry bound; the extra \(1/2\)
handles the missing origin in (W4), using \(\max w\le\mathrm{TV}(w)/2\).
Here \(2\ell<p\), so no ambiguity arises in the integer-supported kernels.

## 3. Simultaneous smooth kernels

For one admissible pair \((h,j)\), let \(m_{h,j,k}\) be the length of its
interval and \(P_k\) the number of nonempty such intervals. Then

\[
 \sum_{h,j}m_{h,j,k}=W_k,\qquad
 P_k=O(T^2/\sqrt k),\qquad W_k\asymp T^2
 \quad(K_0\le k\le K_1).\tag{W8}
\]
The second bound holds because in each block pair one block index is at
least \(\lfloor(k-1)/2\rfloor\), so one graph index is at most the
corresponding \(s_i\). Ordered pairs cost at most a factor 2.

The sum of two independent uniform \([0,\ell)\) variables has a triangular
law of total variation \(2/\ell\). The only non-independent cases have the
two indices in the same \(b\)-block; there are \(O(b)\) of them. Changing
one \(\zeta_z\) changes any fixed kernel entry by at most \(2b\), and at
most \(O(m_{h,j,k}/b+1)\) independent \(\zeta_z\)'s affect it. Bounded
differences and a union bound over all \(k,h,j,a\) (only polynomially many
in \(T\)) therefore give one assignment of **all** offsets such that,
simultaneously for all \(K_0\le k\le K_1\),

\[
 \sum_{h,j}\mathrm{TV}(w_{h,j,k})
 \ll \frac{W_k}{\ell}+P_k b+
 \ell\sqrt{\log T}\bigl(\sqrt{bP_kW_k}+P_k b\bigr).\tag{W9}
\]
For example, each kernel entry deviates from its mean by at most
\(O(\sqrt{(bm_{h,j,k}+b^2)\log T})\), and summing its \(O(\ell)\)
entries and using \(\sum\sqrt{m_{h,j,k}}\le\sqrt{P_kW_k}\) gives (W9).
The exponent comparison is explicit: since \(P_k\ll T^{2-\kappa/2}\),
the right side of (W9) is at most a constant times

\[
 T^{2-\kappa/64}+T^{2-31\kappa/64}
 +\sqrt{\log T}\left(T^{2-29\kappa/128}+T^{2-15\kappa/32}\right)
 =O_{\kappa}(T^{2-\kappa/64}).\tag{W9a}
\]

## 4. The paired-carry estimate

The exact ordinary block identity is

\[
 r_{A_p}(kM+t)=L_{0k}(t)+\sum_{i=0}^{k-1}Q_{i,k-1-i}(t)
 +\sum_{i=0}^{k-1}[L_{i+1,k-1-i}(t)-L_{i,k-1-i}(t)].\tag{W10}
\]
Each two-graph cyclic count is at most 4, since there are two possible low
carries and each gives a quadratic with nonzero leading coefficient.
At offsets that do not change, only \(s_i-s_{i+1}\) graphs are removed;
at one of the \(b\)-spaced offset changes, at most \(s_i+s_{i+1}\) graphs
change. Consequently the final two terms in (W10) other than the cyclic
sum have absolute value at most

\[
 O\!\left(T^2/\sqrt k+T\sqrt k+T^2/b\right).\tag{W11}
\]
For the transition term, use that
\([(i+1)(k-i)]^{-1/2}\) has total variation \(O(k^{-1/2})\) and sum
\(\pi+O(k^{-1/2})\); sampling it once every \(b\) indices is
\(O(1/b+1/\sqrt k)\). Rounding the monotone \(s_i\)'s costs
\(O(T\sqrt k)\). Also

\[
 W_k=\pi T^2+O(T^2/\sqrt k+T\sqrt k),\qquad
 \min_{i\le K_1}s_i\gg T^{\kappa/2}.\tag{W12}
\]
In (W5) the resulting relative error is
\(O(T^{-\kappa/4}\sqrt{\log T})\). Combining (W7), (W9), (W11), and (W12)
gives \(r_{A_p}(kM+t)=\pi T^2+O(T^{2-\kappa/64})\), uniformly in the
entire stated range. Since \(\log(kM+t)=\log M+O(\log T)\), this proves
(W1).

## 5. Why this is not an all-scale construction

The zeroth template \(B_0\) is a union of \(s_0\) complete nonzero-domain
quadratic graphs. For every fixed \(0<\theta<1\), interval character sums
show

\[
 |B_0\cap[0,\theta M)|/|B_0|=\theta+o(1).
\]
In particular its lower-half fraction tends to \(1/2\). But every actual
Erdős 66 set must have lower-half fraction \(1/\sqrt2\), by the Tauberian
calculation in `AllScaleObstruction.md`. Even independently of that shape,
the cardinalities here differ by a factor of two:

\[
 |B_0|=(p-1)\lfloor T\rfloor\sim Tp,\qquad
 |A\cap[0,M)|\sim2Tp.
\]
Consequently \(|(A\cap[0,M))\triangle B_0|\ge(1-o(1))|B_0|\). If the
zeroth graph count were doubled to repair the cardinality, the macroscopic
shape obstruction would still require at least \((1/2-o(1))\) of the
resulting template's size in edits, by (24) of the companion note.

Thus these witnesses cannot be made into exact prefixes at infinitely many
scales, nor fixed by a negligible number of prefix edits. Replacing \(B_0\)
with a substantially different old prefix destroys the graph-pair estimates
used in (W10); their cross-correlations are not bounded by (W11).
`PrefixResonance.md` exhibits an old-prefix/new-graph cross-count whose average
is only \(O(T)\), yet whose maximum is \(p-1\), even when the old prefix has
the correct mass profile and \(O(\log M)\) old representation counts. This
is the explicit unresolved interface, not an asserted impossibility of all
other varying-curvature or digit constructions.

The toy check `python Submission/check_all_scale_obstructions.py` verifies
(W6), the kernel regrouping and (W7) exactly for every residue at eight
small block indices. It does not prove the asymptotic theorem; the proof is
the argument above and uses the stated standard bounds.
