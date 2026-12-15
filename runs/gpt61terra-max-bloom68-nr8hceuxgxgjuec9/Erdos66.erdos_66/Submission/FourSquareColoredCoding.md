# Four-square logarithmic smoothing and a colored Boolean finite-field code

All representation functions below count ordered pairs.  This note does **not** construct a set of ordinary nonnegative integers with \(r_A(n)\sim c\log n\).  It gives (i) an all-interval four-square smoothing theorem, (ii) a genuinely Boolean finite-field code whose self-convolution is uniformly logarithmic at *every* group element, and (iii) an ordinary-integer obstruction to using its linearly encoded masks as complete prefixes.  The finite-field theorem is not a statement about ordinary or cyclic integer addition.

## 1. Four-square singular series disappears in every logarithmic interval

Write \(\sigma(m)=\sum_{d\mid m}d\), \(f(m)=\sigma(m)/m\), and let \(r_4(m)\) count ordered signed integer quadruples of square sum \(m\).  For every fixed \(\eta>0\), uniformly for integers \(X\to\infty\) and \(H\ge\eta\log(X+H)\),
\[
 \frac1H\sum_{m=X}^{X+H-1} f(m)
 =\zeta(2)+O_\eta\!\left(\frac1{\log H}\right). \tag{1}
\]
In particular, for any fixed \(a>0\), \(H=\lfloor a\log X\rfloor\),
\[
 \boxed{\frac1H\sum_{h=0}^{H-1}\frac{r_4(X+h)}{X+h}
       =\pi^2+O_a\!\left(\frac1{\log\log X}\right).} \tag{2}
\]
Consequently \(\sum_{h<H}r_4(X+h)=\pi^2 XH(1+O_a(1/\log\log X))\).  These estimates hold at every starting integer, not just on average over starts.

For (1), let \(L=\log H\), \(Y=e^{\sqrt L}\), and \(D=H^{1/2}\).  Factor \(f=f_{\le Y}f_{(Y,H]}f_{>H}\) into Euler factors.  The first part is
\[
 f_{\le Y}(m)=\sum_{\substack{d\mid m\\P^+(d)\le Y}}\frac1d.
\]
With \(\alpha=1/(2\log Y)\), Rankin's trick and the classical Mertens bound give the *pointwise* truncation error
\[
 \sum_{\substack{d>D\\P^+(d)\le Y}}\frac1d
 \le D^{-\alpha}\prod_{p\le Y}(1-p^{-1+\alpha})^{-1}
 \ll L^{3/2}e^{-\sqrt L/4}. \tag{3}
\]
Averaging the truncated divisor sum and using \(H^{-1}\#\{m\in[X,X+H):d\mid m\}=1/d+O(1/H)\) yields
\[
 \frac1H\sum f_{\le Y}(m)
 =\prod_{p\le Y}(1-p^{-2})^{-1}
  +O\!\left(D^{-1}+\frac{\log H}{H}+L^{3/2}e^{-\sqrt L/4}\right)
 =\zeta(2)+O\!\left(Y^{-1}+L^{3/2}e^{-\sqrt L/4}+\frac{\log H}{H}\right). \tag{4}
\]
Put \(T(m)=\sum_{Y<p\le H,\ p\mid m}1/p\).  Since \(f_{\le Y}f_{(Y,H]}\le\prod_{p\le H}(1-1/p)^{-1}\ll\log H\) and \(\log f_{(Y,H]}\le2T\),
\[
 0\le f_{\le Y}(m)(f_{(Y,H]}(m)-1)\ll(\log H)T(m).
\]
The average of \(T\) is \(O(Y^{-1}+\log H/H)\), uniformly in \(X\).  Thus this entire intermediate factor changes the average in (4) by \(O(\log H/Y+(\log H)^2/H)=o(1/\log H)\).

For the large factors,
\[
 \log f_{>H}(m)\le2\!\sum_{p>H,\ p\mid m}\frac1p
 \le\frac{2\log(X+H)}{H\log H}
 \le\frac2{\eta\log H}.
\]
They therefore multiply the bounded average of the remaining factors by \(1+O_\eta(1/\log H)\).  This proves (1).

Jacobi's identity says
\[
 r_4(m)=8\bigl(\sigma(m)-4{\bf1}_{4\mid m}\sigma(m/4)\bigr),
 \qquad \frac{r_4(m)}m=8\bigl(f(m)-{\bf1}_{4\mid m}f(m/4)\bigr). \tag{5}
\]
Apply (1) to the original interval and to its \(\sim H/4\) multiples-of-four quotients.  The mean is \(8(1-1/4)\zeta(2)=\pi^2\), proving (2).  Unsmoothing does *not* work: at odd primes, \(r_4(p)/p\to8\), whereas for the odd primorial \(P_y\), \(r_4(P_y)/(8P_y)=\prod_{3\le p\le y}(1+1/p)\to\infty\).

## 2. A global shifted-square obstruction

For \(\alpha>0\), define the Boolean set
\[
 S_\alpha=\bigcup_{k\ge1}\{k^2+j:0\le j\le\lfloor\alpha\sqrt{\log(k+1)}\rfloor\}.
\]
Its intervals are eventually disjoint and
\[
 |S_\alpha\cap[1,x]|\sim\frac\alpha{\sqrt2}\sqrt{x\log x}. \tag{6}
\]
Nevertheless, at \(n=65^j=5^j13^j\), the two-square identity gives \(r_2(n)=4(j+1)^2\).  Removing the at most four solutions with a zero coordinate and dividing by the four sign choices shows
\[
 r_{S_\alpha}(65^j)\ge(j+1)^2-1,\qquad
 \frac{r_{S_\alpha}(65^j)}{\log(65^j)}\longrightarrow\infty. \tag{7}
\]
The same obstruction applies to any set containing every sufficiently large \(ak^2+b\), with fixed integers \(a>0,b\ge0\): take target \(a65^j+2b\).  Thus retaining an entire fixed shifted-square slice is incompatible with a logarithmic pointwise upper bound even if the global counting density is correct.

A stronger version eliminates **every fixed positive quadratic slice**, not just \(ak^2+b\).  Let \(P(x)=ax^2+bx+c\) with \(a>0\) and \(a,b,c\in\mathbb Z\).  If \(A\) contains \(P(x)\) for every sufficiently large \(x\), then for every fixed \(D>0\), \(\limsup_n r_A(n)/(\log n)^D=\infty\).  Here is an explicit subsequence and proof.

Choose any integer \(J>D\), distinct primes \(p_1,\ldots,p_J\equiv1\pmod4\) coprime to \(2a\), and Gaussian primes \(\pi_i\) of norms \(p_i\).  Let \(T\) be a common exponent making each \(\pi_i^T\) and \(\bar\pi_i^T\) congruent to 1 modulo \(2a\) in \(\mathbb Z[i]\).  Choose \(B>0\) with \(B\equiv b\pmod{2a}\), and for \(0\le j_1,\ldots,j_J\le k\) put
\[
 z_{\mathbf j}=B(1+i)\prod_{\nu=1}^J\pi_\nu^{Tj_\nu}
                              \bar\pi_\nu^{T(k-j_\nu)}=X+iY.
\]
All these numbers are distinct, congruent to \(b(1+i)\pmod{2a}\), and have norm \(2B^2(\prod p_\nu)^{Tk}\).  Consequently
\[
 n_k=\frac{2B^2(\prod p_\nu)^{Tk}-2b^2+8ac}{4a}\in\mathbb Z,\quad
 P((X-b)/(2a))+P((Y-b)/(2a))=n_k. \tag{7a}
\]
The angle step \(2T\arg\pi_1\) is irrational modulo \(2\pi\): otherwise a positive power of \(\pi_1/\bar\pi_1\) would be 1, contradicting Gaussian unique factorization.  Equidistribution of the \(j_1\)-progression, uniformly in the shift depending on \(j_2,\ldots,j_J\), puts \((1/4+o(1))(k+1)^J\) of the \(z_{\mathbf j}\) in the first quadrant.  Choose a threshold beyond which both membership and strict monotonicity of \(P\) hold.  Only \(O(1)\) of those points have a coordinate below the corresponding threshold, and the remaining points give distinct ordered representation pairs.  Hence
\[
 r_A(n_k)\ge(1/4+o(1))k^J,\qquad
 \log n_k=Tk\log(\prod p_\nu)+O(1). \tag{7b}
\]
The same conclusion holds for integer-valued rational quadratic polynomials after clearing a common denominator: the constructed targets are divisible by that denominator because they have representations.  As a simple exact example, for \(P(x)=x^2+x\) and \(n=(65^j-1)/2\), \(4n+2=2\cdot65^j\), all two-square coordinates are nonzero and odd, and \(r_{P(\mathbb N_0)}(n)=(j+1)^2\).  For triangular numbers the corresponding target is \((65^j-1)/4\).

## 3. An explicit all-target Boolean logarithmic code on finite groups

For \(k\ge1\) set
\[
 d=7^{3k},\quad q=7^d,\quad K=\mathbb F_q,\quad s=7^{2k},\quad m=7^k,
 \quad G=K^2\oplus\mathbb F_7^k,\quad N=|G|=q^2m. \tag{8}
\]
The field degree is odd, so \(-1\) is a nonsquare in \(K\).  Let
\[
 g=(1,-1,-1,1,-1,1,1),\qquad
 g*g=(-5,-1,-1,3,-1,3,3)\quad\text{on }\mathbb F_7. \tag{9}
\]
Thus \(g(0)=1\) and \(\|g*g\|_\infty=5\).

There are deterministically findable \(\mathbb F_7\)-independent \(\beta_1,\ldots,\beta_{2k}\in K\), independent also from \(1\), such that for all coefficients \(a_i\in\mathbb F_7\), with \(\chi\) the quadratic character of \(K\),
\[
 \chi\!\left(1+\sum_{i=1}^{2k}a_i\beta_i\right)
   =\prod_{i=1}^k g(a_i). \tag{10}
\]
For a fully specified finite search, represent \(K\) using the lexicographically first irreducible monic polynomial of degree \(d\) over \(\mathbb F_7\), and choose each \(\beta_i\) lexicographically first among candidates passing the conditions below.

To prove (10), induct on \(i\).  Let \(E_{i-1}\) be the old span and \(f_{i-1}(t)\) the already specified character on \(1+t\).  Require a new candidate \(z\) to satisfy
\[
 \chi(1+t+rz)=f_{i-1}(t)g_i(r)
 \quad(t\in E_{i-1},\ r\in\mathbb F_7^*), \tag{11}
\]
where \(g_i=g\) for \(i\le k\) and \(g_i\equiv1\) later.  The \(R=6\,7^{i-1}\) affine linear polynomials in (11) have distinct roots because \(1\notin E_{i-1}\).  Expanding the character indicators and applying Weil's bound to every squarefree product shows that the number of valid candidates outside \(\mathbb F_7+E_{i-1}\) is at least
\[
 q/2^R-R\sqrt q-R-7^i>0. \tag{12}
\]
Here \(R\le6\,7^{2k-1}\), whereas \(\log q=7^{3k}\log7\).  This proves the search succeeds, and the exclusion guarantees independence from \(1\).

Let \(E=\operatorname{span}(\beta_1,\ldots,\beta_{2k})\), define the linear color map \(c:E\to\mathbb F_7^k\) by \(c(\sum a_i\beta_i)=(a_1,\ldots,a_k)\), and write \(f(t)=\chi(1+t)\).  Define the *set*, not multiset,
\[
 B_k=\{(x,\,-t+x^2/(1+t),\,c(t)):x\in K,\ t\in E\}\subset G. \tag{13}
\]
The graph labels really are injective.  If labels \(t\ne t'\) have the same color, then \(f(t)=f(t')\), and a collision would force
\[
 x^2=-(1+t)(1+t'),
\]
whose right side is a nonsquare.  Different colors cannot collide.  Hence
\[
 |B_k|=sq,\qquad |B_k|^2/|G|=s^2/m=7^{3k}=d. \tag{14}
\]
For a target \((u,v,r)\in G\), put
\[
 C(h)=\sum_{t+t'=h}f(t)f(t').
\]
Completing the square in \(x^2/(1+t)+(u-x)^2/(1+t')=v+h\), and using \(2+h\ne0\) because \(E\cap\mathbb F_7=\{0\}\), gives the *exact* count
\[
 r_{B_k}(u,v,r)=d+
 \sum_{\substack{h\in E\\c(h)=r}}
 C(h)\,\chi((2+h)(v+h)-u^2). \tag{15}
\]
If \(r=(r_1,\ldots,r_k)\), (10) factorizes the coefficient:
\[
 C(h)=7^k\prod_{i=1}^k(g*g)(r_i),\qquad
 \sum_{c(h)=r}|C(h)|\le5^k7^{2k}. \tag{16}
\]
Therefore, *uniformly at every element* of \(G\),
\[
 \boxed{|r_{B_k}(z)-d|\le d(5/7)^k,
 \qquad r_{B_k}(z)\sim \frac{\log|G|}{2\log7}.} \tag{17}
\]
The graphs and colors eliminate the finite-group multiplicity problem without flattening by a false averaging argument.  The error is \(O(d^{1-\delta})\), \(\delta=\log(7/5)/(3\log7)>0\).  The construction uses exhaustive finite searches for \(\beta_i\), with a proved terminating criterion, and is therefore explicit/computable.

## 4. Why this does not yield a global ordinary-integer set

Pick **any** \(\mathbb F_7\)-basis of \(G\), encode its coordinates as base-seven digits in \([0,N)\), and let \(D_k\) be the encoded set \(B_k\).  Every nontrivial additive character of \(G\) has \(B_k\)-Fourier magnitude at most \(s\sqrt q\): if its coefficient on the second \(K\)-coordinate is nonzero, this is a quadratic Gauss-sum bound; if that coefficient is zero, the \(x\)-sum or the surjective color sum vanishes.  A base-seven initial interval is a union of at most \(6(2d+k)\) affine digit cylinders.  Thus, uniformly for \(0\le X\le N\),
\[
 \left||D_k\cap[0,X)|-\frac{sq}{N}X\right|
 \le6(2d+k)s\sqrt q=o(sq). \tag{18}
\]
In particular \(|D_k\cap[0,\theta N)|=(\theta+o(1))sq\) for every fixed \(0<\theta<1\).

Suppose a single ordinary-integer set \(A\) obeyed
\[
 |(A\cap[0,N_k))\setminus D_k|=o(s_kq_k) \tag{19}
\]
along this sequence, with arbitrary deletions and bases allowed.  All pairs contributing to \(n<\theta N_k\) use elements below \(\theta N_k\), so
\[
 \sum_{\theta N_k/2\le n<\theta N_k}r_A(n)
 \le(\theta+o(1))^2(s_kq_k)^2.
\]
Hence some integer in this interval has
\[
 r_A(n)\le(2\theta+o(1))d_k,
 \qquad \frac{r_A(n)}{\log n}\le\frac{\theta}{\log7}+o(1). \tag{20}
\]
Choosing fixed arbitrarily small \(\theta\) contradicts \(r_A(n)\sim c\log n\) for any \(c>0\).  Thus no linearly encoded mask of these finite gadgets, even with \(o(sq)\) additional points, can be the complete prefixes of a solution.  This does not rule out nonlinear encodings, macroscopic additions, other arithmetic constructions, or any global solution.  Field-group addition also does not control ordinary digit carries.

## 5. Sanity check

`Submission/check_four_square_colored.py` uses \(K=\mathbb F_{7^3}\) and one color digit (a small instance of the same graph formula).  It explicitly enumerates all 2,401 set points and their 5,764,801 ordered pairs in the 823,543-element group, finds mean 7, minimum 2, maximum 12, and checks the exact discriminant formula at **every** target.  `Submission/check_colored_tail.py` separately checks all 177,147 targets of a small characteristic-three instance with a nontrivial tail coordinate, including the color-fiber multiplicity factor.  These finite checks are not proofs of the asymptotic theorem above.

## 6. A different one-graph code fails at every fixed logarithmic coefficient

This optional comparison explains why the extra graph colors in Section 3 are not cosmetic.  Let \(q\) be odd, \(d\) odd, \(K=\mathbb F_{q^d}\), \(Q=q^d\), and \(\pi:K\to K/\mathbb F_q\).  Set
\[
 \Gamma=\{(x,\pi(x^2)):x\in K\}\subset K\oplus K/\mathbb F_q,
 \qquad |G|=q^{2d-1},\quad |\Gamma|^2/|G|=q.
\]
Completing the square gives, for each target \((u,v)\),
\[
 r_\Gamma(u,v)=q+S(\alpha),\quad
 S(\alpha)=\sum_{t\in\mathbb F_q}\chi_K(\alpha+t),\quad
 \pi(\alpha)=v/2-\pi(u^2)/4. \tag{21}
\]
Weil applied to the norm polynomial gives \(|S(\alpha)|\le(d-1)\sqrt q\), uniformly.  Thus this graph is uniformly flat when \(d=o(\sqrt q)\); choosing odd \(d\sim\sqrt q/\log q\) gives an explicit finite-group family with mean \(q\sim(\log|G|)^2/4\).

At the desired logarithmic scale, the estimate does not merely fail: the graph itself has fixed relative oscillations.  Suppose \(q\to\infty\) and \(q\le C\log|G|\) for a fixed \(C\).  Then \(\log Q=d\log q\ge\kappa q\) with \(\kappa=1/(2C)\).  Choose \(0<\rho\le1/4\) so that \(\rho\log(4e/\rho)<\kappa/4\), and let \(k=\lfloor\rho q\rfloor\).  Expanding the even moment over \(\alpha\in K\), the tuples in which \(k\) distinct shifts appear twice contribute
\[
 D=\binom qk\frac{(2k)!}{2^k}\ge\left(\frac{qk}{2e}\right)^k.
\]
All other tuples in which every shift occurs an even number of times contribute nonnegatively.  For the remaining tuples, the product has a nonsquare squarefree part, and Weil bounds its character sum over \(K\) by \(2k\sqrt Q\).  Therefore
\[
 Q^{-1}\sum_{\alpha\in K}S(\alpha)^{2k}
 \ge D(1-k/Q)-2kq^{2k}/\sqrt Q\ge D/2 \tag{22}
\]
for all sufficiently large \(q\): the last error divided by \(D\) is at most
\(2k\exp(\rho q\log(4e/\rho)-\kappa q/2)=o(1)\).
It follows that \(\max_\alpha|S(\alpha)|\ge\delta q\), where
\(\delta=\sqrt{\rho/(8e)}>0\).  For a nonsquare \(a\in\mathbb F_q\), oddness of \(d\) implies \(S(a\alpha)=-S(\alpha)\).  Consequently some group targets have \(r_\Gamma\ge(1+\delta)q\), and others have \(r_\Gamma\le(1-\delta)q\).  This rules out uniform logarithmic flatness for this particular one-graph quotient model for every fixed coefficient; it does not rule out the colored construction or arbitrary sets.

