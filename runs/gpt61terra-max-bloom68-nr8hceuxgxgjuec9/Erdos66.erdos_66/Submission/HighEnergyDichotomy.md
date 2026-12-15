# High-energy patterns: a collective-energy obstruction and nested counterexamples

All sums and energies below are for **ordinary integer addition**, all representations are ordered, and logarithms are natural. Put
\[
 r_A(n)=\sum_{a+b=n}1_A(a)1_A(b),\quad
 D_S(h)=|\{(x,y)\in S^2:x-y=h\}|,\quad
 E(S)=\sum_hD_S(h)^2.
\]
Thus \(E(S)\le |S|^3\), and a length-\(m\) arithmetic progression has \(E=(2m^3+m)/3\). No disproof or construction for Erdős 66 is claimed. The issue left open is the **fixed** \(c>0\), uniform \(o(\log n)\) error. The following exact obstruction and counterexamples distinguish this from several tempting intermediate claims.

## 1. The collective Fejér inequality

For \(N\ge2\), put \(L=\log N\), \(H_m=\sum_{j=1}^m1/j\), and
\[
 T_N^2=\sum_{n\ge0}\bigl(r_A(n)-cH_{n+1}\bigr)^2e^{-n/N}.
\]
Let \(C_1,\ldots,C_k\) be pairwise disjoint subsets of \(A\cap[0,N]\), with arbitrary, possibly different, shapes. Define
\[
 d(h)=\sum_iD_{C_i}(h),\qquad
 Q=\sum_hd(h)^2=\sum_{i,j}\sum_hD_{C_i}(h)D_{C_j}(h),\qquad
 P=\sum_i|C_i|^2.
\]
There is an absolute constant \(C_0\) such that the following finite, deterministic inequality holds for every \(A\), \(N\ge2\), \(c>0\), and every such family:
\[
 \boxed{e^{-1}Q\le T_N\sqrt Q+C_0cP(\log(N+2))^2.}\tag{1}
\]
This retains *cross*-energy, rather than merely summing the individual \(E(C_i)\).

**Proof.** Let \(F(z)=\sum_{a\in A}z^a\), \(\rho=e^{-1/(2N)}\), and
\[
 G(z)=\sum_{n\ge0}H_{n+1}z^n=-\frac{\log(1-z)}{z(1-z)},\qquad
 W(\theta)=\sum_i\left|\sum_{a\in C_i}e^{ia\theta}\right|^2.
\]
The Fourier coefficients of \(W\) are the nonnegative \(d(h)\). Since the \(C_i\) are disjoint and all their points lie in \([0,N]\),
\[
 \int W|F(\rho e^{i\theta})|^2\,\frac{d\theta}{2\pi}
 =\sum_hd(h)\!\sum_{a-b=h}1_A(a)1_A(b)\rho^{a+b}
 \ge e^{-1}\sum_hd(h)^2=e^{-1}Q.
\]
Also \(\|W\|_2=\sqrt Q\), \(\|W\|_\infty\le P\), and Parseval gives \(\|F^2-cG\|_2=T_N\) on the same circle. Finally \(\int|G(\rho e^{i\theta})|d\theta/(2\pi)=O((\log(N+2))^2)\), since \(|1-\rho e^{i\theta}|\asymp N^{-1}+|\theta|\). Using \(|F|^2=|F^2|\le|F^2-cG|+c|G|\) proves (1). ∎

If \(r_A(n)\sim c\log n\), the Abelian bound gives \(T_N=o(\sqrt N\log N)\), while the forced prefix asymptotic gives
\[
 A(N):=|A\cap[0,N]|\sim K\sqrt{N\log N},\qquad K=2\sqrt{c/\pi}.\tag{2}
\]
If all \(|C_i|\le C\log N\), then \(P\le C\log N\,A(N)=o(N)\). Dividing (1) by \(N(\log N)^2\) and solving the quadratic inequality gives the **necessary collective-energy condition**
\[
 \boxed{Q=o\bigl(N(\log N)^2\bigr).}\tag{3}
\]
More quantitatively, under (2) and \(|C_i|\le C\log N\), if \(Q\ge qN(\log N)^2\) on an unbounded sequence, then
\[
 \limsup_{n\to\infty}\frac{|r_A(n)-c\log n|}{\log n}\ge e^{-1}\sqrt q.\tag{4}
\]
Here \(cH_{n+1}-c\log(n+2)=O_c(1)\), and an upper bound \(D\) for the limsup on the left gives \(\limsup T_N/(\sqrt N\log N)\le D\).

For translates of one common \(S_N\), \(\delta\log N\le|S_N|=m\le C\log N\), \(E(S_N)\ge\kappa m^3\), covering \(B=km\ge\eta A(N)\) points, one has
\[
 Q=k^2E(S_N)\ge\kappa\delta\eta^2K^2N(\log N)^2(1+o(1)).
\]
Thus (4) yields the explicit relative-log error floor
\[
 \limsup\frac{|r_A(n)-c\log n|}{\log n}
 \ge \frac{\eta K\sqrt{\kappa\delta}}e.\tag{5}
\]
In particular, the common pattern may vary with \(N\); only the translates at a given \(N\) need share a shape. This recovers the Fejér exclusion.

There is a useful **entropy alternative for heterogeneous shapes**. Suppose (2) and \(r_A\sim c\log n\), the disjoint \(C_i\) have \(\delta\log N\le|C_i|\le C\log N\), and their union covers at least \(\eta A(N)\). Define the probability distribution \(p(h)=d(h)/P\). Then (3) and \(P\ge\delta\log N\,\eta A(N)\) give
\[
 \boxed{\sum_hp(h)^2=o(1/\log N),\qquad
 e^{H_2(p)}:=\frac1{\sum_hp(h)^2}=\omega(\log N).}\tag{6}
\]
Since \(p(0)=\sum_i|C_i|/P\ge1/(C\log N)\), also \(e^{H_2(p)}\le C^2(\log N)^2\). Thus near-flatness forces *diversification* of differences, not their concentration. Equation (6) leaves a full range between \(\omega(\log N)\) and \(O((\log N)^2)\); individual high energy does not by itself contradict it.

## 2. A nested counterexample: maximum diversification despite pervasive APs

**Theorem.** For any \(K,\delta>0\), there is a single deterministic \(B\subset\mathbb N\) with
\[
 |B\cap[0,x]|=K\sqrt{x\log x}+O_{K,\delta}((\log x)^3)\quad(x\to\infty),\tag{7}
\]
and such that at every sufficiently large \(N\), all but \(o(B(N))\) points of \(B\cap[0,N]\) belong to pairwise disjoint arithmetic progressions \(C_i\subset[0,N]\) of sizes \((\delta+o(1))\log N\), with
\[
 E(C_i)=(2/3+o(1))|C_i|^3,\qquad
 Q\sim B(N)^2\sim K^2N\log N,\qquad
 e^{H_2(p)}\sim\delta^2(\log N)^2.\tag{8}
\]
The individual progression differences may all be different. This is an actual nested set with the full prefix profile, **not** a sequence of unrelated finite cyclic designs. It disproves the intermediate lemma that the profile and a positive mass of high-energy clusters force \(Q\gg N(\log N)^2\). It does **not** assert that \(r_B(n)\sim c\log n\), or even \(r_B(n)=O(\log n)\).

**Construction.** Put \(g(x)=K\sqrt{x\log x}\). Work in each disjoint dyadic block \([M,2M)\), \(M=2^j\), for sufficiently large \(j\). Set
\[
 m_j=\lfloor\delta\log M\rfloor,\qquad
 k_j=\left\lfloor\frac{g(2M)-g(M)}{m_j}\right\rfloor.
\]
Assign all clusters in all blocks distinct increasing primes, with the prime in block \(j\) exceeding \(m_j\). The elementary bound on the \(t\)-th prime and the geometric sum of the previous \(k_i\)'s give
\[
 k_j\asymp_{K,\delta}\sqrt{M/\log M},\qquad
 p_{\max,j}=O_{K,\delta}(\sqrt{M\log M}).
\]
Consequently
\[
 w_j=(m_j-1)p_{\max,j}=O(\sqrt M(\log M)^{3/2}),\quad
 b_j=k_jm_j^2=O(\sqrt M(\log M)^{3/2}),\quad
 D_j=w_j+b_j+2=o(M).
\]
Choose \(k_j\) starting locations \(v_i\in[M,2M-D_j]\), rounded to integers, at equally spaced *\(g\)-quantiles*:
\[
 g(v_i)=g(M)+\frac{i}{k_j}\bigl(g(2M-D_j)-g(M)\bigr)+O(g'(M)),\quad1\le i\le k_j.
\]
For each assigned prime \(p_i\), choose an integer \(t_i\in[v_i,v_i+b_j]\) so that \(t_i+p_i\{0,\ldots,m_j-1\}\) avoids all earlier clusters in this block. Such a shift exists: each earlier cluster forbids at most \(m_j^2\) shifts, while \([v_i,v_i+b_j]\) has \(k_jm_j^2+1\) shifts. The progression fits in the block because \(D_j\ge w_j+b_j+2\). Different blocks are automatically disjoint.

Since \(\sup_{[M,2M]}g'=O_K(\sqrt{\log M/M})\), the shift/width error and the discarded right margin have \(g\)-mass \(O_{K,\delta}((\log M)^2)\). The rounded quantiles and \(k_jm_j=g(2M)-g(M)+O(m_j)\) therefore give, **uniformly for every** \(M\le x\le2M\),
\[
 |B\cap[M,x]|=g(x)-g(M)+O_{K,\delta}((\log M)^2).
\]
Summing the errors over all dyadic blocks proves (7).

For \(2^J\le N<2^{J+1}\), retain the **complete** clusters in blocks \(J-\lfloor\sqrt J\rfloor\le j\le J\). The omitted earlier prefix is \(o(B(N))\). In the current block, a cluster crossing \(N\) has its quantile in \([N-D_J,N]\); the quantile spacing and the bound on \(g'D_J\) show that all such clusters contain only \(O((\log N)^2)=o(B(N))\) points. Thus the retained clusters cover \((1-o(1))B(N)\), and their sizes are \((\delta+o(1))\log N\). Their nonzero difference supports are pairwise disjoint: if \(p_i<p_j\) are their primes, equality \(a p_i=b p_j\) with \(1\le a<m_i\), \(1\le b<m_j\) would force \(p_j\mid a\), but \(p_j>m_i\). Hence, writing \(b=\sum_i|C_i|\),
\[
 Q=b^2+\sum_i(E(C_i)-|C_i|^2)
   =b^2+O((\log N)^2b)\sim b^2.
\]
Also \(P\sim\delta\log N\,b\), which proves (8). ∎

The familiar \(\Omega(\log^2N)\) small-difference condition does not repair this lemma: it follows already from (7). In fact, for every fixed \(0<\beta<1\),
\[
 \max_{1\le h\le N^\beta}D_{B\cap[0,N]}(h)\gg_{K,\beta}(\log N)^2.\tag{9}
\]
To see this, choose \(\beta<r<s<\min(2\beta,1)\) and use the \(\Theta(\log N)\) disjoint bands \([X,2X)\) between \(N^r\) and \(N^s\). Each contains \(\asymp\sqrt{X\log N}\) points. Partition it into intervals of length \(H=\lfloor N^\beta\rfloor\); Cauchy gives \(\gg H\log N\) within-bin pairs after subtracting diagonals, since \(X\ll H^2\). Summing the bands and pigeonholing over \(h<H\) proves (9). Those pairs can be *cross*-pairs of different clusters, so they do not give large \(Q\).

## 3. A global random counterexample to fixed-tolerance clustering

For \(g(n)=c\log n\), or \(g(n)=\log n\log\log n\), let the variables \(X_n\) be independent with
\[
 \Pr(X_n=1)=\min\!\left(1,\sqrt{\frac{g(n+3)}{\pi(n+3)}}\right),\qquad X=\{n:X_n=1\}.
\]
In either model the following statements hold **simultaneously almost surely**, hence for a deterministic single set:

* \(X(x)\sim(2/\sqrt\pi)\sqrt{xg(x)}\).
* For every fixed \(h\ge1\), the number of pairs at difference \(h\) is asymptotic to
  \[
  \frac1\pi\sum_{3\le n\le N}\frac{g(n)}n
  \sim\begin{cases}\dfrac{c}{2\pi}(\log N)^2,&g=c\log n,\\[3pt]
  \dfrac1{2\pi}(\log N)^2\log\log N,&g=\log n\log\log n.
  \end{cases}\tag{10}
  \]
  Moreover, for every fixed \(H\), the graph on \(X\) with edges at distances \(1,\ldots,H\) is eventually a matching: it has only finitely many components containing three or more vertices.
* For any fixed \(\beta,\delta,C,\kappa>0\), \(\beta<1\), eventually there is no \(S\subset X\cap[N^\beta,N]\) with \(\delta\log N\le |S|\le C\log N\log\log N\) and \(E(S)\ge\kappa|S|^3\). In particular, the union of **any** disjoint high-energy patterns in that size range—not just translates of one shape—contains \(o(X(N))\) points.

In the fixed-\(c\) model, for every fixed \(0<\varepsilon<1\) such that
\[
 \frac c2\min\{\varepsilon+(1-\varepsilon)\log(1-\varepsilon),
                    (1+\varepsilon)\log(1+\varepsilon)-\varepsilon\}>1,\tag{11}
\]
the *same global set* also satisfies
\[
 (1-\varepsilon)c\log n\le r_X(n)\le(1+\varepsilon)c\log n
 \quad\text{for all sufficiently large }n.\tag{12}
\]
For example, \(c=100,\varepsilon=1/4\) satisfies (11), with exponent \(1.44647\ldots\). In this example every sufficiently large \(a\in X\) is the center of at least \((3c/8+o(1))\log a\) nontrivial 3-term progressions in \(X\), but there is no positive-mass packing of logarithmic high-energy patterns. Thus any clustering or outlier lemma valid at an arbitrarily small **fixed** relative tolerance must depend essentially on \(c\); (12) is not the desired vanishing-relative-error law.

In the drifting model one gets the genuinely uniform relative asymptotic
\[
 \boxed{r_X(n)\sim\log n\log\log n,\qquad
 X(x)\sim\frac2{\sqrt\pi}\sqrt{x\log x\log\log x},}\tag{13}
\]
with the same strong absence of high-energy patterns, even at the critical size \(\asymp\log N\log\log N\). There are no fixed-proportion lower or upper outliers in (13). This is a counterexample to any intermediate lemma which drops the fixed finite coefficient; it is **not** an Erdős-66 set.

**Proof of the probabilistic statements.** The arcsine integral gives \(\mathbb E r_X(n)\sim g(n)\). Indeed, in the central range \(t n\le k\le(1-t)n\), the summand is \((1+o(1))g(n)/(\pi\sqrt{k(n-k)})\); the tails contribute \(O(g(n)\sqrt t)\). For a fixed output \(n\), the products \(X_kX_{n-k}\), \(k<n/2\), are independent, and the diagonal is at most one. The corresponding Bernoulli sum has mean \(g(n)/2+o(g(n))\). Chernoff therefore gives for each fixed \(0<\varepsilon<1\)
\[
 \Pr(|r_X(n)-g(n)|>\varepsilon g(n))
 \le2\exp\!\left(-\bigl(\tfrac12h(\varepsilon)+o(1)\bigr)g(n)\right),\tag{14}
\]
where \(h(\varepsilon)\) is the minimum in (11). Borel--Cantelli proves (12), and proves (13) for every fixed \(\varepsilon\), then for \(\varepsilon\downarrow0\) through a countable sequence. The prefix mass follows from \(\sum_{n\le x}\Pr(X_n=1)\sim(2/\sqrt\pi)\sqrt{xg(x)}\) and a Chernoff bound.

For (10), the edge indicators \(X_nX_{n+h}\) split into two independent families, according to the parity of \(\lfloor n/h\rfloor\). Chernoff bounds for the two families have failure probability \(\exp[-\Omega((\log N)^2)]\), summable in \(N\). The expected number of triples of points of diameter at most any fixed \(2H\) is finite, because \(\sum_{n\ge3}(g(n)/n)^{3/2}<\infty\). Every component with at least three vertices contains such a triple. This proves the matching assertion.

For the special case of arithmetic progressions, bulk avoidance is elementary: there are at most \(N^2\) choices of start and step, and the probability that any particular progression of length at least \(\delta\log N\) is contained in \(X\cap[N^\beta,N]\) is \(\exp[-\Omega((\log N)^2)]\). A union bound and Borel--Cantelli suffice.

For the general high-energy assertion we use the standard **Balog--Szemerédi--Gowers theorem**: if \(E(S)\ge\kappa|S|^3\), some \(B\subset S\) has \(|B|\ge a_\kappa|S|\) and \(|B+B|\le K_\kappa|B|\). A short counting argument suffices; no enumeration of progressions is assumed. Let \(|B|=k\), \(|B+B|\le Kk\), and let \(D\subset B\) be maximal dissociated. Plünnecke gives \(|jB|\le K^jk\), while dissociation gives \(\binom{|D|}{j}\le|jB|\). Taking \(j=\lfloor|D|/(2K)\rfloor\) yields \(|D|=O_K(\log k)\). Maximality makes every element of \(B\) a \(\{-1,0,1\}\)-sum of \(D\). Therefore the number of possible \(k\)-sets in \([0,N]\) with doubling at most \(K\) is at most
\[
 \exp\!\bigl(O_K((\log k)(\log N+k))\bigr).\tag{15}
\]
For \(B\subset[N^\beta,N]\), the independent inclusion probability is at most
\[
 \left(C\sqrt{\frac{\log N\log\log N}{N^\beta}}\right)^k.
\]
For \(a_\kappa\delta\log N\le k\le C\log N\log\log N\), the union bound from (15) is \(\exp[-\Omega((\log N)^2)]\), summable over \(N\). Borel--Cantelli, followed by a countable intersection of rational parameters, excludes every high-energy \(S\) in the bulk.

To pass from bulk avoidance to arbitrary disjoint patterns, take \(0<\kappa\le1\) (the case \(\kappa>1\) is void) and remove the \(s\) points of \(S\) below \(N^\beta\). This destroys at most \(4s|S|^2\) additive quadruples. If \(s<\kappa|S|/8\), the remaining bulk set still has energy at least \((\kappa/2)|S'|^3\) and lies in the stated size range with adjusted constants, contradicting bulk avoidance. Hence each pattern spends at least \(\kappa|S|/8\) distinct low-prefix points. A disjoint family covers at most \(8X(N^\beta)/\kappa=o(X(N))\) points. ∎

## 4. Rare two-sided spikes with no high-energy cluster

There is also a single deterministic \(A\), for \(c=100\), which has all-prefix mass (2), the fixed-\(h\) asymptotics and matching property (10), and the high-energy avoidance of Section 3, but nevertheless has **both** kinds of rare fixed-relative outlier. In fact,
\[
 \frac c5\log n\le r_A(n)\le6c\log n\quad\text{eventually},\tag{16}
\]
for every fixed \(\varepsilon>0\) the number of \(n\le N\) with \(|r_A(n)-c\log n|>\varepsilon c\log n\) is \(O_\varepsilon(N^{1-\eta_\varepsilon})\) for some \(\eta_\varepsilon>0\). In fact, simultaneously for every exponent sequence \(p_N\ge1\) with \(p_N=o(\log N)\),
\[
 \left(\frac1N\sum_{n=2}^N|r_A(n)-c\log n|^{p_N}\right)^{1/p_N}=o(\log N).\tag{16a}
\]
Nevertheless, along separate sequences of odd targets
\[
 \frac{r_A(n_j^-)}{c\log n_j^-}\to\frac12,\qquad
 \frac{r_A(n_j^+)}{c\log n_j^+}\to3.\tag{17}
\]
The planted points causing an upper spike form a set \(Y_j\) of size \(2k_j\asymp\log n_j^+\), with
\[
 r_{Y_j}(n_j^+)=2k_j,\qquad E(Y_j)=12k_j^2-6k_j=o(|Y_j|^3).\tag{18}
\]
Thus an order-\(\log n\) spike can be a reflection matching rather than a high-energy cluster.

**Construction and verification.** Take the \(c=100\) set \(X\) from Section 3, with (12) at \(\varepsilon=1/4\). Fix odd integers \(T_j\) with \(\log T_j\sim2^{2^j}\), so consecutive logarithms have ratio tending to infinity and \(T_{j+1}/4>T_j\). By (14) and Borel--Cantelli, \(r_X(T_j)\sim c\log T_j\).

At even stages \(T=T_j\), set \(k=\lceil c\log T\rceil\), take a prime \(q\in[k,2k]\), and let
\[
 U=\{\lceil T/4\rceil+2qi+(i^2\bmod q):0\le i<k\},\qquad
 Y_j=U\cup(T-U).
\]
For large \(T\), \(U\subset[T/4,T/3]\). It is Sidon: equality of two integer sums forces equality of the two index sums and of the two square sums modulo odd \(q\), hence equality of the unordered index pairs. Thus \(E(U)=2k^2-k\). The three sum ranges \(U+U\), \(U+(T-U)\), and \((T-U)+(T-U)\) are disjoint; their energy is \(E(U),4E(U),E(U)\), proving (18). Within each half of \(Y_j\) consecutive points are at least \(q+1\) apart. Let \(Y=\bigcup_{j\,\mathrm{even}}Y_j\). Superexponential separation gives \(|Y\cap[0,N]|=O(\log N)\), and by the \(L^4\) triangle inequality,
\[
 E(Y\cap[0,N])^{1/4}\le\sum_{T_j\le4N+4}E(Y_j)^{1/4}
 =O(\sqrt{\log N}),\quad E(Y\cap[0,N])=O((\log N)^2).\tag{19}
\]
The sum includes even stages only. A union bound and Borel--Cantelli also show that, for each fixed \(H\), all but finitely many \(Y_j\) are at distance greater than \(H\) from \(X\). Thus adding \(Y\) preserves the eventual matching property.

At each odd stage \(T_j\), remove the larger endpoint of all but \(\lfloor c\log T_j/4\rfloor\) of the then-existing unordered representations of \(T_j\) in \(X\cup Y\). Earlier edits have cardinal \(O(\log T_{j-1})=o(\log T_j)\) and change a fixed representation count by at most twice their cardinality; later edits occur above \(T_j\). Hence the number removed is \((c/4+o(1))\log T_j\), and the lower limit in (17) holds. Every deleted point is in \([T_j/2,T_j]\); all \(Y\)-points lie outside this band, so upper spikes survive. Eventually \(X\cap Y_j=\varnothing\), and at the even target the cross-convolution of \(X\) and \(Y_j\) vanishes because reflection about \(T_j\) preserves \(Y_j\). The earlier edits cost \(o(\log T_j)\), so (18) adds \(2c\log T_j\) to the baseline \(c\log T_j\), proving the upper limit in (17).

Write \(D\) for all deleted points. Superexponential scales imply \(|D\cap[0,N]|\le(c/4+o(1))\log N\) and \(|Y\cap[0,N]|\le(2c+o(1))\log N\). Changing one point changes any one ordered count by at most 2. Using the baseline \([3c/4,5c/4]\log n\) proves (16), and all-prefix mass and (10) change by at most \(O(\log N)\).

For high-energy avoidance, if \(S\subset A\cap[N^\beta,N]\), split it as \(S_X\cup S_Y\), where \(S_X\subset X\), \(S_Y\subset Y\). By the \(L^4\) triangle inequality and (19),
\[
 E(S)^{1/4}\le E(S_X)^{1/4}+O((\log N)^{1/2}).
\]
If \(\delta\log N\le|S|\le C\log N\log\log N\) and \(E(S)\ge\kappa|S|^3\), this forces \(E(S_X)\ge(\kappa/16)|S|^3\) for large \(N\), and hence \(|S_X|\gg_\kappa|S|\). That contradicts bulk avoidance for \(X\). The low-prefix charging argument from Section 3 gives the disjoint-packing claim for \(A\).

For each fixed \(\varepsilon\), (14), Markov and Borel--Cantelli at dyadic horizons show that the baseline \(X\) has at most \(O(N^{1-\eta})\) exceptional targets. The edit set up to \(N\) has size \(O(\log N)\), so it changes at most \(O(\log N\sqrt{N\log N})\) distinct targets \(n\le N\). This proves the rare-exception claim.

For (16a), the baseline mean satisfies \(\mathbb E r_X(n)=c\log n+O_c(1)\). To see the bounded error in the arcsine sum, write \(T=n+6\), \(L=\log T\), \(t=(k+3)/T\), and use
\[
 0\le L-\sqrt{(L+\log t)(L+\log(1-t))}\le-\log t-\log(1-t).
\]
The right side is integrable against \(dt/\sqrt{t(1-t)}\), while the basic arcsine Riemann sum has error \(O(n^{-1/2})\). Clipping and the diagonal contribute \(O_c(1)\). Bernstein's inequality for the independent unordered-pair summands then yields, uniformly in \(n\le N\) and real \(p\ge1\),
\[
 \bigl(\mathbb E|r_X(n)-c\log n|^p\bigr)^{1/p}
 \le C_c\bigl(\sqrt{p\log(N+2)}+p\bigr).
\]
For each positive integer \(m\), take \(N_j=2^j\) and \(q_j=\lfloor\log N_j/m\rfloor\). Markov and Borel--Cantelli, intersected over all \(m\), give \(\|r_X-c\log\|_{q_j,[2,N_j]}\le C_c\log N_j(m^{-1/2}+m^{-1})\) eventually, with norms normalized by \(1/N_j\). Monotonicity of \(L^p\) norms and comparison with the next dyadic horizon prove the same \(o(\log N)\) assertion for *all* \(p_N=o(\log N)\) on one sample.

The edits change at most \(O(\sqrt N(\log N)^{3/2})\) targets and change each count by \(O(\log N)\). Their normalized \(L^{p_N}\) effect is therefore at most
\[
 O(\log N)\left(O\!\left(N^{-1/2}(\log N)^{3/2}\right)\right)^{1/p_N}
 =o(\log N),
\]
which proves (16a) for the planted set.

## 5. Scope

The proven deterministic route is (1)--(6): near-flatness rules out *coherent collective* high energy and forces a high collision entropy for differences if heterogeneous clusters carry mass. Section 2 demonstrates, with all compatible prefixes, that high individual energy plus the correct density and the small-difference lower bound do not force such coherence. Sections 3--4 show that fixed-tolerance flatness can coexist with no high-energy packing, and that isolated short pairs and low-energy reflection matchings can realize rare outliers. The drifting model even has a uniform relative limit, but its coefficient is unbounded. None proves that a set with a **fixed** positive \(c\) and uniform \(o(\log n)\) error exists or does not exist; a new ingredient exploiting that exact critical regime is still required.

## 6. Finite checks and cited input

`python3 Submission/check_high_energy_dichotomy.py` verifies 255 exact weighted collective identities, 195 Sidon/reflection-energy instances, 48 diversified-prime progression families, 8,700 exact odd-target deletions, and a finite quantile/greedy block with \(m=4\), \(k=409\). The latter's maximal prefix discrepancy is 55.214, or 0.3547 times \((\log M)^2\). Four compatible quantile blocks contain 12,361 points and have 9,807 distinct positive within-AP differences; the maximum sampled prefix discrepancy divided by \((\log M)^3\) is 0.03876, and the largest sampled bound for points in clusters crossing a prefix boundary is 195. These computations check finite formulas only; they do not establish Borel--Cantelli statements or limiting estimates.

The non-elementary inputs used in Section 3 are the standard Balog--Szemerédi--Gowers theorem and Plünnecke's inequality, in the explicitly stated forms. A statement of the former is in the corpus at `/corpus/src/math_0301343/math0301343.tex`; the small-doubling iterated-sumset form of the latter is discussed at `/corpus/src/2006.08394/daj-Final.tex`. Standard Chernoff bounds, the prime number bound \(p_t=O(t\log t)\), and the Laplace Tauberian theorem for (2) are also used.

