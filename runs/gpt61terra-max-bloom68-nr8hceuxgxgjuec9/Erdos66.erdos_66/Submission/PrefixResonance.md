# A frozen-prefix resonance that survives coarse prefix tests

This is an explicit obstruction to a **uniform extension lemma** based only on
prefix mass and bounds for old representations. It does not disprove Erdős
66: the old prefixes constructed below are not shown to satisfy its full
asymptotic law. All representation counts are ordered.

## The reflection identity

For an odd prime \(p\), put \(M=p^2\). Let

\[
 G_h=\{x+p\langle a_hx^2+\eta_h\rangle_p:1\le x<p\},\qquad
 H_h=\{-g\bmod M:g\in G_h\}.
\]
Here \(a_h\in\mathbb F_p^*\), and \(\langle\cdot\rangle_p\) is the
integer representative in \([0,p)\). Since \(-x\bmod p=p-x\) when
\(x\ne0\),

\[
 H_h=\{x+p\langle-a_hx^2-\eta_h-1\rangle_p:1\le x<p\}.\tag{R1}
\]
Let \(G=\bigcup_hG_h\), \(H=\bigcup_hH_h=-G\). If a finite prefix
\(C\subset[0,M)\) contains \(H\), then

\[
 Q_{C,G}(0)=|G|.\tag{R2}
\]
Indeed every \(g\in G\) has the unique cyclic partner \(M-g\in C\).
If a set \(A\) contains \(C\) in its first block and \(G\) in block \(i\),
where \(i\ge1\), then the two orders of each pair
\((M-g,iM+g)\) yield

\[
 r_A((i+1)M)\ge2|G|.\tag{R3}
\]
This is the case \(t=0\) of the general frozen-prefix inequality proved in
`CarryBlocks.lean`; it is not an average or a field-XOR assertion.

## A quantitative example

Fix \(c>0\), \(0<\delta<1\), and let
\(T=\sqrt{(c/\pi)\log M}\). For each sufficiently large \(p\), take any
predetermined family of \(1\le s\le T^{1-\delta}\) **distinct** graphs
as above, subject to \(a_h+a_j\ne0\) for all \(h,j\). Then there exist
\(C_0\subset C\subset[0,M)\) such that

\[
\begin{aligned}
 \sup_{0\le\theta\le1}
 \bigl||C_0\cap[0,\theta M)|-2Tp\sqrt\theta\bigr|
     &\ll_c p+T^2,\\
 |C\setminus C_0|&\le |H|\le sp=o(Tp),\\
 \max_{n<M}r_{C_0}(n)&=O_c(T^2),\\
 \max_{n<M}(r_C(n)-r_{C_0}(n))
     &\ll_{c,\delta}T^2/\log T+s^2=o(T^2),\\
 H&\subset C.
\end{aligned}\tag{R4}
\]
The first two lines give precisely the macroscopic prefix profile forced by
an Erdős 66 solution, up to a relative \(o(1)\). For a family of distinct
graphs, two different graphs intersect in at most two points. Consequently
\(|G|=sp+O(s^2+s)\sim sp\). Combining (R2)--(R4),

\[
 \frac1M\sum_{t<M}Q_{C,G}(t)=\frac{|C||G|}{M}\sim2Ts=o(T^2),
 \quad\text{but}\quad Q_{C,G}(0)=|G|\sim sp\gg T^2.\tag{R5}
\]
Thus very small *average* old/new cross-counts do not imply the
\(o(\log M)\) **uniform** bound needed for carry-pairing. If the new block
is appended, (R3) forces a huge ordinary-sum spike even though adding the
reflected block altered all old counts by only \(o(\log M)\).

This applies to any predetermined bulk block in `VariableCurvatureWindow.md`:
for \(i\ge K_0\), its graph count is at most \(T^{1-\kappa/2}\), and its
curvatures satisfy the non-opposition condition. The new dictionary may of
course be chosen *after* examining a frozen prefix; the example does not
exclude such an adaptive construction.

## Proof of (R4)

Choose independent Bernoulli variables \(Z_x\) for \(0\le x<M\), with
\(\Pr(Z_x=1)=q_x=\min(1,T/\sqrt{x+1})\), and let
\(C_0=\{x:Z_x=1\}\). Uniformly in \(0\le m\le M\),

\[
 \sum_{x<m}q_x=2T\sqrt m+O(T^2+T),\qquad
 \sum_{x<m}q_x\le 2Tp+O(T^2+T).
\]
Bernstein's inequality with deviation \(p\), followed by a union bound
over \(m\le M\), shows that the first line of (R4) holds with probability
tending to one: the failure probability is at most
\(2(M+1)\exp(-\Omega(p/T))\).

For a fixed \(n<M\), the products \(Z_xZ_{n-x}\) with \(x<n/2\) use
disjoint variables and are independent. Their total expectation is
\(O(T^2)\), since

\[
 \sum_{x=0}^n q_xq_{n-x}
 \le T^2\sum_{x=0}^n\frac1{\sqrt{(x+1)(n-x+1)}}\le4T^2.
\]
The diagonal contributes at most one. A Chernoff bound gives
\(\Pr(r_{C_0}(n)>R_cT^2)\le e^{-K_cT^2}\), where \(K_c\) can be made
arbitrarily large by choosing \(R_c\) large. As
\(\log M=(\pi/c)T^2\), a union bound over \(n<M\) proves the third line
of (R4) with probability tending to one.

Each \(H_h\) has at most two points in any fixed high-digit fiber: a
nonconstant quadratic takes a prescribed value at at most two arguments.
Thus an arbitrary integer interval of length \(p\) contains at most
\(4s\) points of \(H\). For fixed \(n\), the sum

\[
 X_n=r_{C_0,H}(n)=\sum_{h\in H,\ h\le n}Z_{n-h}
\]
has independent summands and expectation at most
\(4s+(4sT/\sqrt p)\sum_{j=1}^{p-1}j^{-1/2}=O(s(T+1))\). Since
\(s\le T^{1-\delta}\), Chernoff gives, for a suitable constant
\(R_{c,\delta}\),

\[
 \Pr\!\left(X_n>R_{c,\delta}\frac{T^2}{\log T}\right)
 \le\exp\bigl(-(R_{c,\delta}\delta+o(1))T^2\bigr).
\]
Choosing \(R_{c,\delta}\delta>\pi/c+1\) and union-bounding over \(n<M\)
controls every \(X_n\) simultaneously with probability tending to one.
The condition \(a_h+a_j\ne0\) implies that every cyclic cross-count
\(Q_{H_h,H_j}(t)\le4\): fixing the low-digit carry leaves a nondegenerate
quadratic with at most two roots. Thus \(r_H(n)\le4s^2\). With
\(C=C_0\cup H\),

\[
 0\le r_C(n)-r_{C_0}(n)\le2X_n+r_H(n)
 \le O_{c,\delta}(T^2/\log T)+4s^2
\]
for all \(n<M\). This completes (R4). The probabilistic proof uses only
standard Bernstein/Chernoff bounds; the graph identity and finite injection
are exact.

The numerical checks in `check_all_scale_obstructions.py` verify (R1)--(R3)
for a concrete small instance. They are not used as a proof of (R4).
