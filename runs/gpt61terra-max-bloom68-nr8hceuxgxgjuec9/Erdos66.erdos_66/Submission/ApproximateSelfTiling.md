# One-sided approximate self-tilings and Erdős 66

All representations are **ordered**. Write
\[
 r_A(n)=\sum_{a+b=n}1_A(a)1_A(b),\qquad A(x)=|A\cap[0,x]|.
\]
All logarithms are natural. No solution or disproof of Erdős 66 is claimed below. The genuinely one-sided statements below are proved directly; the corpus citations are listed at the end. In particular, a cyclic convolution is never identified with an ordinary integer convolution.
The familiar exact periodicity theorem concerns a fixed finite tile. In fact an eventually constant positive **self**-convolution cannot occur: \(r_A(2n+1)\) is even, while \(r_A(2n)\equiv1_A(n)\pmod2\); an eventual constant must be even and then forces \(A\) finite. This parity obstruction only forces unit-size changes and does not exclude \(o(k)\) residuals when \(k\to\infty\).


## 1. A finite boundary stability inequality, including unbounded multiplicity

Fix a positive integer \(M\), and define actual consecutive blocks
\[
 B_i=\{u\in\{0,\ldots,M-1\}:iM+u\in A\}.
\]
For all \(j\ge0\), exactly
\[
 r_A((j+1)M-1)=\sum_{i=0}^j |B_i\cap(M-1-B_{j-i})|. \tag{1}
\]
There is no carry at this last residue: the largest possible sum of two block digits is \(2M-2\).

**Theorem 1.** Let \(k,E\ge0\). If
\[
 |r_A(M-1)-k|\le E,\qquad |r_A((j+1)M-1)-k|\le E,
\]
then, for each \(j\ge1\),
\[
 2\sum_{i=1}^j |B_0\setminus B_i|\ge jk-(j+2)E. \tag{2}
\]
In particular
\[
 |B_0\setminus B_1|\ge (k-3E)/2. \tag{3}
\]
Thus two identical adjacent blocks force \(E\ge k/3\); more generally, if \(E=o(k)\), the average deletion from the first block over \(B_1,\ldots,B_j\) is at least \((1/2-o(1))k\), even for \(j\to\infty\). This is an absolute edit bound on the \(k\)-scale, not a relative edit bound on the much larger blocks.

*Proof.* For every \(i,\ell\), deleting points from the first and second copies of \(B_0\) loses at most
\(|B_0\setminus B_i|+|B_0\setminus B_\ell|\) reflected pairs. Hence each term of (1) is at least
\(r_A(M-1)-|B_0\setminus B_i|-|B_0\setminus B_{j-i}|\). Sum over \(i\), use the two displayed bounds, and rearrange. ∎

If \(r_A(n)\sim c\log n\), take \(k=c\log M\). For any \(j=j(M)\ge1\) with \(\log(j+1)=o(\log M)\), both endpoint errors are \(o(k)\); therefore (2) gives the lower bound even for a subpolynomially growing number of blocks. It would be invalid to infer a contradiction from this without an additional theorem giving \(o(k)\) deletions: relative closeness of blocks by itself is far too weak.

The more general carry identity is also exact. For \(0\le t<M\), put
\[
 L_{ij}(t)=\#\{(u,v)\in B_i\times B_j:u+v=t\},\quad
 H_{ij}(t)=\#\{(u,v)\in B_i\times B_j:u+v=M+t\}.
\]
Then
\[
 r_A(jM+t)=\sum_{i=0}^jL_{i,j-i}(t)+\sum_{i=0}^{j-1}H_{i,j-1-i}(t). \tag{4}
\]
A cyclic block count is \(Q_{ij}=L_{ij}+H_{ij}\), but (4) uses its two pieces at **different block indices**. Thus flatness of the \(Q_{ij}\)'s does not in itself control (4).

## 2. Forced boundary profile and obstruction to cyclic prefixes

Suppose for this section that \(r_A(n)\sim c\log n\), with \(c>0\). Abelian summation followed by Karamata's Tauberian theorem gives
\[
 A(x)\sim K\sqrt{x\log x},\qquad K=2\sqrt{c/\pi}. \tag{5}
\]
Indeed \(F(t)=\sum_{a\in A}e^{-ta}\) satisfies \(F(t)^2\sim c t^{-1}\log(1/t)\). Consequently the normalized counting measures
\[
 \mu_M={1\over\sqrt{M\log M}}\sum_{a\in A}\delta_{a/M}
\]
converge vaguely on \([0,\infty)\) to \(\sqrt{c/\pi}\,x^{-1/2}dx\). In particular each fixed block has size
\[
 |B_i|\sim K(\sqrt{i+1}-\sqrt i)\sqrt{M\log M}. \tag{6}
\]
This is a fixed-\(i\) assertion, not an estimate uniform in \(i\to\infty\).

Let \(C_M=A\cap[0,M)\), and let
\[
 Q_M(t)=\#\{(a,b)\in C_M^2:a+b\equiv t\pmod M\}.
\]
Then, for every \(0<\alpha<\beta<1\),
\[
 {1\over M\log M}\sum_{\alpha M\le t<\beta M}Q_M(t)
 \longrightarrow c\int_\alpha^\beta\left(2-{4\over\pi}\arctan\sqrt u\right)du. \tag{7}
\]
To see this, convolve the limiting density restricted to \([0,1]\) and reduce modulo one. For \(0<u<1\) the no-wrap density is
\((c/\pi)\int_0^u[ x(u-x)]^{-1/2}dx=c\); the wrap density is
\((c/\pi)\int_u^1[x(1+u-x)]^{-1/2}dx=c(1-4\arctan\sqrt u/\pi)\). Equation (7) is an **interval average**, not a pointwise limit.

Since the displayed density approaches \(2c\) and \(c\) at the two ends, (7) gives the quantitative obstruction
\[
 \liminf_{M\to\infty}{1\over\log M}
 \inf_{\lambda\in\mathbb R}\max_{0\le t<M}|Q_M(t)-\lambda|\ge {c\over2}. \tag{8}
\]
For comparison, the exact finite identities \(Q_M(M-1)=r_A(M-1)\) and \(M^{-1}\sum_tQ_M(t)=|C_M|^2/M\) give the weaker explicit gap between \(c\log M\) and \((4c/\pi)\log M\).

This obstruction is robust to edits. If \(D_M\subset[0,M)\) has cyclic self-convolution within \(o(\log M)\) of **any** constant, then
\[
 |C_M\triangle D_M|\ge(\sqrt2-1-o(1))|C_M|. \tag{9}
\]
Proof: if (9) failed, the two sizes would be comparable to \(\sqrt{M\log M}\). For each fixed nonzero frequency \(h\), the discrete Fourier identity \(\widehat Q_{D_M}(h)=\widehat{1_{D_M}}(h)^2\) gives \(|\widehat{1_{D_M}}(h)|^2\le M\,o(\log M)\), so \(D_M\), normalized by its size, is equidistributed in \([0,1]\). Its lower-half/upper-half imbalance is therefore \(o(|D_M|)\), while (5) makes the imbalance of \(C_M\) equal to \((\sqrt2-1+o(1))|C_M|\). Each edit changes that imbalance by at most one.

The same bound (9) holds when \(D_M\) is replaced by the restriction of any periodic set whose period is \(o(M)\): periodicity with \(M/\text{period}\to\infty\) forces normalized equidistribution. This does not rule out distinct periods on distinct local blocks.

For contrast, finite cyclic designs really can be uniformly flat at the **same logarithmic scale**: for every \(c>0\) there are cyclic orders \(M_t\to\infty\) and sets \(D_t\) with
\[
 \max_{u\in\mathbb Z/M_t}\left|r^{\rm cyc}_{D_t}(u)-c\log M_t\right|
 =O_c((\log M_t)^{6/7}). \tag{9a}
\]
One proof uses the standard Weil bound for quadratic characters, plus the following explicit parameters. Set \(s=t^2\), \(k=t^3\), \(\ell=t\), and choose an odd prime \(p\) with \(\log p=t^7/(2c)+O(1)\). Random signs give \(f_0,\ldots,f_{s-1}\in\{\pm1\}\) with \(\sum_h|\sum_{i+j=h}f_if_j|=O(s^{3/2})\). Weil's bound produces \(\alpha\in\mathbb F_p\) with \(\chi(\alpha+i)=f_i\), and \(2\alpha+i+j\ne0\) for all \(i,j\). For
\[
 P=\{(x,(\alpha+i)^{-1}x^2):x\in\mathbb F_p^*,\ 0\le i<s\}\subset\mathbb F_p^2,
\]
the quadratic formula and the sign bound give \(r_P(0,0)=0\) and \(r_P(u,v)=s^2+O(s^{3/2})\) at all other points. The prescribed character pattern exists since its Weil-count is \(p/2^s-O(s\sqrt p+s)>0\). To lift to a cyclic group without discarding carries, choose \(\gamma_z\in\{0,\ldots,\ell-1\}\), \(z\in\mathbb Z/k\), so that every \(w_h(a)=\#\{z:\gamma_z+\gamma_{h-z}=a\}\) has maximum and discrete total variation \(O(t^2)\). For independent uniform choices, the mean kernel is triangular up to an \(O(1)\) correction, with maximum and total variation \(O(k/\ell)\); the expected \(\ell^1\)-deviation is \(O(\sqrt{k\ell})\). Changing one \(\gamma_z\) alters that deviation by at most 4, so bounded differences and a union bound over \(h\) give a simultaneous deviation \(O(\sqrt{k\ell}+\sqrt{k\log k})=O(t^2)\). Put
\[
 D_t=\{(x+p[(\alpha+i)^{-1}x^2+\gamma_z]_p,z):x\in\mathbb F_p^*,\ 0\le i<s,\ z\in\mathbb Z/k\}
 \subset\mathbb Z/p^2\times\mathbb Z/k.
\]
This group is cyclic. If \(R_0(u,v)\) counts parent representations with **no** carry in the first digit, the exact cyclic count at \((u+pv,h)\) is
\[
 \sum_a w_h(a)r_P(u,v-a-1)+\sum_a(w_h(a)-w_h(a-1))R_0(u,v-a).
\]
The first sum is \(ks^2+O(ks^{3/2}+s^2\max w_h)\), with the exceptional parent origin handled by \(\max w_h\); the second is \(O(s^2\operatorname{TV}(w_h))\). Thus every count is \(t^7+O(t^6)\), while \(c\log(kp^2)=t^7+O_c(\log t)\), proving (9a). This construction is cyclic only; (8)--(9) prohibit treating it as an actual prefix of an Erdős 66 set.

## 3. A genuine nested counterexample to local-periodicity heuristics

**Theorem 2.** For every \(c>0\) there is a single set \(A\subseteq\mathbb N\) and an increasing sequence \(N_j\to\infty\), with intervals \(I_j\subset[N_j,2N_j]\) of length \((1-o(1))N_j\), such that
\[
 \sup_{n\in I_j}|r_A(n)-c\log n|\le 8+c\log2. \tag{10}
\]
\[
 |A\cap[0,N_j)|\sim 2\sqrt{c/\pi}\sqrt{N_j\log N_j}, \tag{11}
\]
and, for an interval \(J_j\) of length \(N_j\) adjacent to \(N_j\), the restriction \(A\cap J_j\) has \(\Theta_c(\sqrt{N_j\log N_j})\) points and is at relative symmetric-difference distance at least \(1/2-o(1)\) from **every** periodic set with period at most \(N_j/2\). For any period \(h_j=o(N_j)\), the relative distance is in fact at least \(1-o(1)\). Nevertheless
\[
 \limsup_{n\to\infty}{r_A(n)\over\log n}=\infty. \tag{12}
\]
Thus even an almost complete dyadic window, correct \(k\asymp\log N_j\), bounded absolute residual, actual nested prefixes and correct prefix **size at the left endpoint** do not imply local periodicity or the global law. The set deliberately fails at other scales and is not a solution.

*Finite cell lemma.* Let \(k,L\ge1\), \(m=kL\), \(B=[0,m)\), and choose one point of \(C\) in each cell \([qL,(q+1)L)\). Any interval of length \(m\) contains \(k-1,k\), or \(k+1\) points of \(C\): it consists of \(k-1\) complete cells plus two partial cells, or exactly \(k\) complete cells. Hence
\[
 |(1_B*1_C)(t)-k|\le1\quad(t\ge m-1). \tag{13}
\]
Moreover, when \(L\asymp_c\sqrt{N/\log N}\), the points can be chosen so that, simultaneously for all \(1\le h\le N/2\),
\[
 D(h):=|C\cap(C-h)\cap[0,N-h)|=o(N/L). \tag{14}
\]
Choose the point in each of the \(J=\lceil N/L\rceil\) cells independently and uniformly. A distinct pair in one cell cannot both be chosen; for points in distinct cells the joint probability is \(L^{-2}\). Thus \(\mathbb E D(h)\le N/L^2=O_c(\log N)\). Changing one cell changes \(D(h)\) by at most 4. Bounded differences and a union bound over \(h\le N/2\) give choices with
\[
 \max_hD(h)\le N/L^2+\sqrt{24J\log N}=o(J).
\]
Since \(|C\cap[0,N)|=J+O(1)\), the two intervals \([0,N-h)\) and \([h,N)\) cover \([0,N)\), and
\[
 \sum_{i<N-h}|1_C(i)-1_C(i+h)|\ge |C\cap[0,N)|-2D(h).
\]
For any \(h\)-periodic set \(P\), this sum is at most \(2|(C\triangle P)\cap[0,N)|\). This proves the claimed \((1/2-o(1))\)-relative distance, uniformly over all \(h\le N/2\). If \(h=o(N)\), each of the two intervals instead contains all but \(o(N/L)\) points of \(C\), giving the stronger \(1-o(1)\) relative bound.

*Nested construction.* Suppose finitely many previous stages have produced a set \(O_j\subset[0,s_j)\); for \(j>1\) take \(s_j=2N_{j-1}+1\), and take any positive \(s_1\). Choose \(N_j\) so large that
\[
 s_j\le N_j^{1/4}
\]
and all subsequent inequalities hold. Set
\[
 k_j=\left\lfloor{c\log N_j\over2}\right\rfloor,\quad
 L_j=\left\lfloor {4\over\sqrt{\pi c}}\sqrt{N_j/\log N_j}\right\rfloor,\quad
 m_j=k_jL_j.
\]
Thus \(m_j\sim2\sqrt{c/\pi}\sqrt{N_j\log N_j}\), and for large enough \(N_j\) both \(2s_j+2m_j<N_j\) and \(s_j<L_j\). Use the cell lemma to choose \(C_j\cap[0,N_j)\), and add the two disjoint sets
\[
 S_j=s_j+[0,m_j),\qquad H_j=N_j-s_j+(C_j\cap[0,N_j)).
\]
Subsequent stages start after \(2N_j\), so the union \(A\) is one fixed nested set. Put
\[
 I_j=[N_j+m_j-1,\,2(N_j-s_j)-1]\cap\mathbb N,\quad
 J_j=[N_j-s_j,\,2N_j-s_j)\cap\mathbb N.
\]
On \(I_j\), old+old, old+\(S_j\), and \(S_j+S_j\) are below the target; \(H_j+H_j\) and all future pairs are above it. The two orders of \(S_j+H_j\) contribute \(2k_j+O(2)\) by (13). For a fixed target, the possible partner positions in \(C_j\) of all old points lie in an interval of length \(s_j<L_j\), meeting at most two cells; hence old+\(H_j\) contributes at most two unordered or four ordered pairs, regardless of the number of old points. Thus \(|r_A(n)-2k_j|\le6\) on \(I_j\), proving (10). The interval \(J_j\) contains exactly the shifted \(C_j\), giving the claimed nonperiodicity. Before \(N_j\), the only high points lie in a length-\(s_j\) strip and contribute at most \(s_j/L_j+1=o(m_j)\); the old set has at most \(s_j=o(m_j)\) points, proving (11).

Finally, the middle sum of the dense seed satisfies
\(r_A(2s_j+m_j-1)\ge m_j\). Since \(s_j\le N_j^{1/4}\) and \(m_j\asymp\sqrt{N_j\log N_j}\), the ratio of this count to its logarithm tends to infinity, proving (12). ∎

## 4. A Boolean spectral fluctuation floor and a fractional factor

For every \(A\subseteq\mathbb N\) and \(c>0\), put \(L=\log(1/(1-s))\). Then
\[
 (1-s)\sum_{n\ge0}\bigl(r_A(n)-c\log(n+2)\bigr)^2s^n
 \ge cL-O_c(\sqrt L),\qquad s\uparrow1. \tag{15}
\]
Consequently
\[
 \limsup_{n\to\infty}{|r_A(n)-c\log n|\over\sqrt{\log n}}\ge\sqrt c. \tag{16}
\]
This holds without assuming a solution; it is much too small to exclude an \(o(\log n)\) residual.

Proof of (15): let \(F(z)=\sum1_A(n)z^n\),
\(G(z)=\sum H_{n+1}z^n=-\log(1-z)/(z(1-z))\),
\(d_n=r_A(n)-cH_{n+1}\), \(T^2=\sum d_n^2s^n\), and \(a=(1-s)^{-1/2}\). Booleanity and Parseval yield
\[
 F(s)=\int|F(\sqrt s e^{i\theta})|^2{d\theta\over2\pi}
 \le T+c\int|G(\sqrt s e^{i\theta})|{d\theta\over2\pi}
 =T+O_c(L^2).
\]
At \(z=s\), Cauchy--Schwarz gives
\[
 {cL\over s(1-s)}\le F(s)^2+aT.
\]
These imply \(T/a\ge\sqrt{cL/s}-1/2-o(1)\). Since \(H_{n+1}-\log(n+2)=O(1)\), the corresponding weighted norms differ by \(O_c(a)\), proving (15). An Abelian comparison gives (16).

In contrast there is a globally compatible non-Boolean factor with exactly logarithmic convolution. Define
\[
 D(z)=\sum_{j\ge1}{z^j\over j(j+1)},\quad
 B(z)={\sqrt{1-D(z)}\over1-z}=\sum_{n\ge0}b_nz^n.
\]
The coefficients satisfy \(1=b_0\ge b_1\ge\cdots\ge0\) and
\[
 (b*b)(n)=H_{n+1}=\log n+O(1). \tag{17}
\]
Indeed, \(D(1)=1\) and \(1-\sqrt{1-D(z)}\) has nonnegative coefficients summing to one; \(b_n\) is their tail probability. For any \(c>0\), \(a_n=\min(1,\sqrt c\,b_n)\) is nonincreasing in \([0,1]\) and \((a*a)(n)=c\log n+O_c(1)\); clipping affects only finitely many coefficients and the resulting cross-terms tend to zero.


There is also a global **fixed-relative-error** construction. For every \(0<\varepsilon<1\) and every \(c>36/\varepsilon^2\), some single set \(A\) satisfies
\[
 |r_A(n)-c\log n|\le \varepsilon c\log n\quad\text{for all sufficiently large }n. \tag{17a}
\]
To prove this, independently take \(n\in A\) with probability \(a_n\). The indicators \(1_A(i)1_A(n-i)\), for \(i<n-i\), are independent; their sum has mean \(\lambda_n\sim(c/2)\log n\). The diagonal and the difference between \((a*a)(n)\) and \(c\log n\) are \(O_c(1)\). For all large \(n\), a violation of (17a) implies a relative deviation of at least \(\varepsilon/2\) from \(\lambda_n\); Chernoff and \(\lambda_n\ge(c/3)\log n\) bound its probability by \(2n^{-c\varepsilon^2/36}\). Borel--Cantelli applies because the exponent exceeds one. Compare Sándor's probabilistic theorem in the cited corpus. The same \(c\) is **not** shown to work for every \(\varepsilon\downarrow0\); varying \(c\) cannot be diagonalized into an Erdős 66 solution.

A concrete sufficient but unproved rounding statement is to find binary \(x_n\) with bounded prefix discrepancy \(|\sum_{i\le n}(x_i-a_i)|\le1\) and \((g*g)(n)=o(\log n)\), where \(g=x-a\). Such bounded-discrepancy binary sequences always exist by rounding cumulative sums. Summation by parts and monotonicity give \((a*g)(n)=O(1)\), so this additional quadratic estimate would imply \(r_A(n)=c\log n+o(\log n)\). It is not known here, and the bounded-prefix-discrepancy condition is only sufficient, not shown necessary.

## 5. Exact gluing gap

For a frozen binary prefix \(x_0,\ldots,x_{M-1}\) and new block \(y_t=x_{M+t}\), the complete ordinary-sum extension system is
\[
 r_A(M+t)=H_{00}(t)+2\sum_{a=0}^t x_a y_{t-a},\qquad0\le t<M. \tag{18}
\]
In particular \(H_{00}(M-1)=0\). The question is whether a **single nested chain** of binary blocks can keep (18) within a common \(o(\log n)\) envelope for all large targets. Flat cyclic templates do not settle the split \(L/H\), the frozen-prefix cross term, or the chain's compatibility.

Equivalently, for fixed \(c>0\), a solution exists if and only if there are one \(n_0\) and one nonnegative \(E(n)=o(\log n)\) such that, for **every** horizon \(N\), some binary prefix satisfies
\[
 \left|\sum_{a=0}^n x_a x_{n-a}-c\log n\right|\le E(n)
 \quad(n_0\le n\le N). \tag{19}
\]
König's lemma makes the prefixes nestable because they form a finitely branching tree. Allowing \(c\), \(n_0\), or the envelope to change with \(N\), or controlling only a terminal window as in Theorem 2, is insufficient. Equations (2), (8), (15), and (18) are applicable necessary constraints, but they do not decide (19).

## Corpus sources and scope

* Kolountzakis, *Translational tilings of the integers with long periods*, [arXiv:math/0210476](https://arxiv.org/abs/math/0210476), `/corpus/src/math_0210476/period.tex`: exact one-fold tiling by a **fixed finite** tile forces a periodic translation set. A finite-state argument also gives eventual periodicity for a fixed finite tile and exact fixed multiplicity. Neither hypothesis holds for (18) at all scales.
* Sándor, *Additive representation functions and discrete convolutions*, [arXiv:2009.03392](https://arxiv.org/abs/2009.03392), `/corpus/src/2009.03392/2009.03392.tex`: records the Erdős--Sárközy non-\(o(\sqrt F)\) theorem and proves related spectral-factor error-floor results. Applied to \(F(n)=c\log n\), these do not rule out \(o(\log n)\).
* Nathanson, *Generalized additive bases, König's lemma, and the Erdős--Turán conjecture*, [arXiv:math/0302155](https://arxiv.org/abs/math/0302155), `/corpus/src/math_0302155/math0302155.tex`: finite-prefix/König reductions, with unordered-pair conventions in that paper.
* Cilleruelo--Ruzsa--Vinuesa, *Generalized Sidon sets*, [arXiv:0909.5024](https://arxiv.org/abs/0909.5024), `/corpus/src/0909.5024/`: finite cyclic upper-representation designs, not a compatible integer-prefix theorem.

The available corpus ends in 2022; external DNS was unavailable, so the current literature status and priority of the derivations were not checked.
