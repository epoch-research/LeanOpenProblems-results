# Global sparse determinantal and microcanonical models: a Poisson obstruction

## Scope and conventions

All representations are ordered:
\[
 r_A(n)=\sum_{i=0}^n X_iX_{n-i},\qquad X_i=1_{\{i\in A\}}.
\]
The results here are obstructions to specified global random models, not a
proof or disproof of Erdős 66.  In particular, they do **not** cover arbitrary
strongly Rayleigh measures, arbitrary dependent rounding, or sparse processes
with highly spiky one-point marginals.  The exact-mean hypothesis in the
question is included in the weaker condition
\(\mathbb E r_A(n)=(c+o(1))\log n\), with \(c>0\).

The main point is stronger than a variance calculation: for broad classes the
probability of a fixed *small relative* deviation is itself a negative power
of \(n\), with exponent smaller than 1.  Hence those probabilities are not
summable.  There is no assumption that representation counts at distinct
integers are independent.

## 0. An exact-mean global law, and why it fails completely

For any \(0<c\le1/\log2\), put \(q_1=c\log2\), and recursively for \(j\ge2\)
\[
 q_j=\frac12\left(q_{\lceil j/2\rceil}
                   +c\log\frac{j+1}{j}\right).\tag{0a}
\]
These are the survival probabilities of a finite random integer \(T\): set
\(\Pr(T=0)=1-q_1\) and \(\Pr(T=j)=q_j-q_{j+1}\) for \(j\ge1\).
Indeed \(q_1\ge q_2>0\), and induction using (0a) gives
\(q_{2m}\ge q_{2m+1}\) from \(q_m\ge q_{m+1}\), while
\(q_{2m+1}\ge q_{2m+2}\) because those two terms have the same ancestor
\(q_{m+1}\).  Their nonnegative limit is zero by (0a).

Take the **single globally defined** random set \(A=\{1,\ldots,T\}\).
Let \(\mu_n=\mathbb E r_A(n)\).  Exactly,
\[
 \mu_2=q_1=c\log2,\qquad
 \mu_{n+1}-\mu_n=2q_n-q_{\lceil n/2\rceil}
                 =c\log\frac{n+1}{n}\quad(n\ge2),
\]
so \(\mu_n=c\log n\) for **every** \(n\ge1\).  This law is genuinely
correlated and all its prefixes are automatically compatible.  But every
sample is finite.  More quantitatively, the recursion at dyadic indices
and monotonicity give \(q_j=O_c((\log j)/j)\), while
\[
 \Pr\{r_A(n)>0\}=q_{\lceil n/2\rceil}\qquad(n\ge2).
\]
Thus for every \(0<\varepsilon<c\),
\(\Pr\{|r_A(n)-c\log n|\ge\varepsilon\log n\}\to1\).  The exact mean
comes from rare, very large intervals.  This exhibits both the feasibility
of the exact mean condition and the essential failure of uniform control;
it is not an Erdős-66 model.

## 1. Two global classes

Write \(p_i=\Pr(i\in A)\).  Consider either of these laws on a single
\(A\subseteq\mathbb N\):

* **(D)** A discrete determinantal point process with an arbitrary Hermitian
  kernel \(K\) satisfying \(0\le K\le I\) on \(\ell^2(\mathbb N)\).
  It may be a projection, may be long-range and nonstationary, and need not
  have a spectral gap.  Then \(p_i=K_{ii}\).
* **(H)** Partition \(\mathbb N\) into arbitrary finite cells \(C\), not
  necessarily intervals.  Independently in each cell, choose exactly \(m_C\)
  of its \(N_C=|C|\) positions uniformly.  Then \(p_i=m_C/N_C\) for
  \(i\in C\).  This is a genuinely microcanonical strongly Rayleigh law;
  it is not generally determinantal.

Assume initially the natural pointwise sparse envelope
\[
 p_i\le C\sqrt{\frac{\log(i+2)}{i+1}}\quad(i\ge0).\tag{1}
\]

### Theorem 1: Poisson law and nonsummable tails

For either class (D) or (H), if
\(\mathbb E r_A(n)=(c+o(1))\log n\), define
\[
 h_-(u)=u+(1-u)\log(1-u),\quad
 I_c(\varepsilon)=\frac c2h_-(\varepsilon/c).
\]
For every \(0<\varepsilon<c\) with \(I_c(\varepsilon)<1/2\),
\[
 \boxed{\Pr\{r_A(n)\le(c-\varepsilon)\log n\}
          =n^{-I_c(\varepsilon)+o(1)}.}\tag{2}
\]
Such \(\varepsilon\) always exist, because
\(I_c(\varepsilon)=\varepsilon^2/(4c)+O(\varepsilon^3/c^2)\) as
\(\varepsilon\downarrow0\).  In particular, the probabilities in (2) are
not summable.  They also exclude an \(\exp(-\omega(\log n))\) bound.
The same conclusion applies when deviation is measured from the actual
mean, rather than from \(c\log n\).  An analogous assertion holds for the
upper tail, with
\(h_+(u)=(1+u)\log(1+u)-u\), whenever its exponent is below \(1/2\).

More precisely, let
\[
 S_n=\sum_{0\le i<n-i}X_iX_{n-i},\quad
 \lambda_n=\mathbb E S_n,\quad
 T_n=\sum_{i=0}^n p_i p_{n-i}^2.
\]
For every \(n\), the finite matching argument below proves
\[
 d_{\rm TV}(S_n,\operatorname{Poisson}(\lambda_n))
 \le 5\min(1,\lambda_n^{-1})T_n,\tag{3}
\]
where the right side is understood as 0 if \(\lambda_n=0\) and the
Poisson law is then degenerate.  Also
\[
 r_A(n)=2S_n+1_{2\mid n}X_{n/2}.\tag{4}
\]
Under (1), \(T_n=O_C(n^{-1/2}(\log n)^{5/2})\).  Since
\(\lambda_n\sim(c/2)\log n\), (3)--(4) give
\[
 d_{\rm TV}(r_A(n),2\operatorname{Poisson}(\lambda_n))
 =O_{C,c}\bigl(n^{-1/2}(\log n)^{3/2}\bigr).\tag{5}
\]
The power saving in (5), rather than convergence in distribution alone, is
what lets us compare probabilities as small as \(n^{-I_c(\varepsilon)}\).

### Theorem 2: global latent mixing does not fix these sparse models

The calibration of each conditional mean is unnecessary.  Let \(\Theta\) be
an arbitrary global latent variable, and conditional on \(\Theta=\theta\)
let the law be of class (D) or class (H), with parameters, kernels and
partitions allowed to depend on \(\theta\).  Suppose that for some finite
constant \(C\), uniformly for \(\theta\) in an event of positive probability,
\[
 p_i(\theta)\le C(i+1)^{-11/24}\quad\text{for all }i.\tag{6}
\]
Then for every \(c>0\) there is a fixed \(\varepsilon>0\) and a fixed
\(a>0\) such that
\[
 \Pr\{|r_A(n)-c\log n|\ge\varepsilon\log n\}
 \ge a n^{-1/5}\quad\text{for all sufficiently large }n.\tag{7}
\]
Thus *no such mixture* meets the requested summability, even if its
unconditional mean is exactly \(c\log n\).  The event in (6) may have any
positive probability; no restriction is placed on components outside it.
The exponent \(11/24<1/2\) is deliberately weaker than (1), so (7) includes
considerable polynomially larger marginals.  In particular, it applies if
conditional marginals are \(i^{-1/2+o(1)}\) almost surely: take a positive
probability set on which the constant in (6) is uniformly bounded.

The same direct proof works with any power
\(p_i\le C(i+1)^{-\alpha}\) for a fixed \(1/3<\alpha<1/2\), adjusting the
constants and \(\varepsilon\).  A separate all-scale argument below removes
this exponent restriction for the qualitative no-go statement.

### Theorem 3: every successful component must be highly spiky

Suppose a law of class (D) or (H), with **no pointwise envelope assumed**,
satisfies \(\mathbb E r_A(n)=(c+o(1))\log n\) and has summable deviations
at every fixed relative scale.  Necessarily
\[
 \sum_{i\le N}p_i\sim2\sqrt{c/\pi}\sqrt{N\log N},\qquad
 \boxed{\sum_{i\le N}p_i^2=N^{1/2+o(1)}.}\tag{7a}
\]
In particular, for every fixed \(\delta>0\), there are at least
\(N^{1/2-o(1)}\) indices \(i\le N\) with \(p_i\ge N^{-\delta}\).  No law
of these classes with \(p_i\le C(i+1)^{-\alpha}\) for **any** \(\alpha>0\)
can have the requested summability.  In fact, under just this polynomial
envelope and the calibrated mean, if
\(I_c(\varepsilon)<\tfrac14\min(\alpha,1)\), then
\[
 \sum_{N/2\le n\le N}\Pr\{r_A(n)\le(c-\varepsilon)\log n\}
 \ge N^{1-I_c(\varepsilon)-o(1)}.\tag{7b}
\]
This is a necessary anchor/spikiness condition, not a general impossibility
result.

It also survives arbitrary global mixing: if a mixture of (D) and (H) laws
has the requested summable deviations around \(c\log n\), then (7a) holds
for almost every conditional component, using its own one-point marginals.
Thus even a positive mixture mass of components with polynomially decaying
marginals rules out the desired model, without any assumption that their
conditional means were calibrated in advance.  The stronger numerical
\(n^{-1/5}\) lower bound in Theorem 2 still requires its stated uniform
\(11/24\) envelope.

## 2. Proof of the finite matching estimate

Fix a finite set of disjoint two-point edges \(e=\{i,\bar i\}\), and write
\(Y_e=X_iX_{\bar i}\), \(q_e=\mathbb E Y_e\),
\(S=\sum_eY_e\), \(\lambda=\sum_eq_e\).  A conditioned-inclusion, or
Palm, coupling in each class shows that, conditional on \(Y_e=1\), the
entire vector \((Y_f)_{f\ne e}\) can be coupled coordinatewise below its
unconditional version.

For (D), conditioning on inclusion of the endpoints \(e\) changes the
remaining kernel to the Schur complement
\[
 K^{e}=K_{e^c,e^c}-K_{e^c,e}K_e^{-1}K_{e,e^c}\le K_{e^c,e^c}
\]
when \(q_e=\det K_e>0\).  The standard determinantal stochastic-domination
theorem for ordered Hermitian contraction kernels gives the coupling.
For (H), in a cell with \(k\) forced endpoints, the original outside-cell
sample has size \(m-H\ge m-k\), where \(H\) of the forced endpoints were
already selected.  Choose a uniform \((m-k)\)-subset of that outside sample;
this is exactly the outside part of the conditional law.  Do this independently
across cells.

The Poisson Stein equation and this coupling give the **negative-relation
bound**
\[
 d_{\rm TV}(S,\operatorname{Poisson}(\lambda))
 \le \min(1,\lambda^{-1})\bigl(\lambda-\operatorname{Var}S\bigr).
 \tag{8}
\]
For completeness: if \(S^{(e)}\) has the law of \(S\) conditional on
\(Y_e=1\), the coupling has \(S^{(e)}\le S+1\).  For the usual Poisson
Stein solution with \(\|\Delta f\|_\infty\le\min(1,1/\lambda)\),
\[
 \sum_e q_e\,\mathbb E(S+1-S^{(e)})
 =\lambda(\lambda+1)-\mathbb ES^2=\lambda-\operatorname{Var}S.
\]

We next bound the variance deficit.  In either class there is a symmetric
nonnegative matrix \(\gamma\) with
\[
 \sum_v\gamma_{uv}\le p_u,\tag{9}
\]
and for two distinct edges \(e,f\),
\[
 0\le q_eq_f-\mathbb E(Y_eY_f)
 \le4\sum_{u\in e,\,v\in f}
       p_{\bar u}p_{\bar v}\gamma_{uv}.\tag{10}
\]
Also \(q_e\le p_up_{\bar u}\).  Consequently, using
\(2ab\le a^2+b^2\),
\[
 \begin{aligned}
 \lambda-\operatorname{Var}S
 &=\sum_e q_e^2+\sum_{e\ne f}\bigl(q_eq_f-\mathbb E Y_eY_f\bigr)\\
 &\le \sum_e p_u^2p_{\bar u}^2
       +4\sum_{u,v}p_{\bar u}p_{\bar v}\gamma_{uv}\\
 &\le5\sum_u p_up_{\bar u}^2.
 \end{aligned}\tag{11}
\]
Here \(u\) runs over all edge endpoints in the last line; the term
\(\sum_e\) uses either endpoint.  Combining (8) and (11) gives (3).

### Verification of (9)--(10) for (D)

Take \(\gamma_{uv}=|K_{uv}|^2\).  Since \(K^2\le K\), its row sums are at
most \(p_u\).  Put \(A=K_e\), \(B=K_f\), \(C=K_{e,f}\).  The positive
semidefinite block matrix and the Schur complement imply, with a limiting
argument if \(A\) or \(B\) is singular,
\[
 \det A\det B-\det K_{e\cup f}
 \le\operatorname{tr}(\operatorname{adj}A\,C\,
                       \operatorname{adj}B\,C^*).\tag{12}
\]
Indeed, for positive definite \(A,B\), the squared singular values of
\(A^{-1/2}CB^{-1/2}\) lie in \([0,1]\), and
\(1-\det(I-H)\le\operatorname{tr}H\) for \(0\le H\le I\).
For \(e=\{u,\bar u\}\), positivity gives
\(\operatorname{adj}A\le2\operatorname{diag}(p_{\bar u},p_u)\), and
likewise for \(B\).  This proves (10).  The formula
\(q_e=p_up_{\bar u}-|K_{u\bar u}|^2\) gives the other claim.

### Verification of (9)--(10) for (H)

If distinct \(u,v\) are in the same cell \(C\), put
\[
 \gamma_{uv}=\frac{p_C(1-p_C)}{N_C-1};
\]
otherwise put \(\gamma_{uv}=0\), including \(u=v\).  A singleton cell has
no off-diagonal entries.  The full row sum is \(p_C(1-p_C)\le p_C\).

For a cell of size \(N\) and sample size \(m\), write
\(a(k)=(m)_{\underline k}/(N)_{\underline k}\), with value 0 for \(k>m\),
\(p=m/N\), and \(\gamma=p(1-p)/(N-1)\).  For \(u,v\in\{1,2\}\) and
\(u+v\le N\),
\[
 0\le a(u)a(v)-a(u+v)\le4uv\,\gamma\,p^{u+v-2}.\tag{13}
\]
To prove it, the cases \(m=0,N\) or \(m<\max(u,v)\) are immediate.
Otherwise compare the \(v\) factors
\((m-j)/(N-j)\) with \((m-u-j)_+/(N-u-j)\).  Their difference is at most
\(u(N-m)/((N-j)(N-u-j))\), which is at most
\(4u(1-p)/(N-1)\) because \(u,v\le2\) and \(N\ge u+v\).
A product telescoping bound and \(a(u)\le p^u\) yield (13).

For edges \(e,f\), let \(u_C,v_C\) be their numbers of endpoints in cell
\(C\).  Then
\[
 q_eq_f=\prod_C a_C(u_C)a_C(v_C),\qquad
 \mathbb E(Y_eY_f)=\prod_C a_C(u_C+v_C).
\]
Each factor in the second product is no larger than the corresponding
factor in the first.  Telescoping the product, using (13), and bounding
all other factors by their marginal products gives (10).  This argument
also covers \(m_C=0,N_C\).  Finally \(q_e\le p_up_{\bar u}\).

## 3. From Poisson approximation to the tail theorems

For (1), split \(T_n\) into \(i\le n/2\) and \(i>n/2\).  The first part
is bounded by \(O((\log n)/n)\sum_{i\le n}p_i\); the second by
\(O(\sqrt{(\log n)/n})\sum_{i\le n}p_i^2\).  The two sums are respectively
\(O(\sqrt{n\log n})\) and \(O((\log n)^2)\), so
\(T_n=O(n^{-1/2}(\log n)^{5/2})\).

The same Palm domination also gives, for every real \(t\),
\[
 \mathbb E e^{tS_n}\le\prod_e(1+q_e(e^t-1))
                       \le\exp(\lambda_n(e^t-1)).\tag{14}
\]
For \(t<0\), the conditional expectation of the decreasing function
\(e^{t\sum_{f\ne e}Y_f}\) is **larger**, while \(e^t-1<0\); induction
therefore gives the same inequality as for \(t>0\).  Chernoff gives the
upper bound in (2).  For the lower bound, choose the Poisson mass at
\(k_n=\lfloor((c-\varepsilon)\log n-1)/2\rfloor\).  If \(S_n\le k_n\),
then (4) gives the desired lower-tail event.  Stirling's formula yields
\[
 \Pr\{\operatorname{Poisson}(\lambda_n)=k_n\}
 =n^{-I_c(\varepsilon)+o(1)}.
\]
For \(I_c(\varepsilon)<1/2\), the error in (5) is smaller, proving (2).
The upper-tail calculation is identical with the opposite Chernoff tilt.

For the mixture theorem, (6) gives \(T_n=O_C(n^{-3/8})\), because
\(\sum_{i\le n}p_i=O_C(n^{13/24})\) and
\(\sum_{i\le n}p_i^2=O_C(n^{1/12})\).  Thus the total variation error
between \(r_A(n)\) and \(2\operatorname{Poisson}(\lambda_n)\) is
\(O_C(n^{-3/8})\), uniformly over the permitted conditional laws, without
any assumption on \(\lambda_n\).

Set \(L=\log n\), \(\tau=cL/2\), and
\(\varepsilon=\min(c/8,\sqrt c/20)\).  If
\(|\lambda_n-\tau|\ge\varepsilon L\), monotonicity of Poisson variables
and Chebyshev's inequality at the boundary means \(\tau\pm\varepsilon L\)
show that \(|2\operatorname{Poisson}(\lambda_n)-cL|\ge\varepsilon L\)
has probability at least \(1-O(1/L)\), uniformly in \(\lambda_n\).
Otherwise put \(k=\lfloor(c/2-2\varepsilon)L\rfloor\).  Then \(2k\) is
outside the deviation window and \(\lambda_n\ge cL/4\).  Uniform Stirling
and
\[
 \lambda-k+k\log(k/\lambda)\le (\lambda-k)^2/\lambda
 \le (36\varepsilon^2/c+o(1))L
\]
give a probability of at least \(n^{-9/100+o(1)}\).  This dominates
\(O_C(n^{-3/8})\), so the conditional deviation probability exceeds
\(n^{-1/5}\) for all large \(n\), uniformly on the event (6).  Integrate
on that positive-probability event to obtain (7).

### Proof of the all-scale spikiness condition

No sparse envelope is used here.  Put
\(P(N)=\sum_{i\le N}p_i\), \(Q(N)=\sum_{i\le N}p_i^2\).  The counting
identity and Jensen give, directly from the mean hypothesis,
\[
 P(N)^2\le\mathbb E|A\cap[0,N]|^2
 \le\sum_{n\le2N}\mathbb E r_A(n)=O(N\log N).\tag{14a}
\]
Fix a small \(\varepsilon>0\) and let \(b_n\) be the probability of the
lower-tail event in (2).  By the assumed summability, \(\sum b_n<\infty\).
For the Poisson mass at the index used above, Stirling gives
\(a_n=n^{-I_c(\varepsilon)+o(1)}\), while (3) gives
\[
 b_n\ge a_n-5T_n/\lambda_n.\tag{14b}
\]
The diagonal causes no extra error here: if \(S_n\le k_n\), then
\(r_A(n)\le2k_n+1\le(c-\varepsilon)\log n\).  Summing (14b) on
\([N/2,N]\), using \(\lambda_n\asymp\log N\), and using
\(\sum_{n\le N}T_n\le P(N)Q(N)\), yields for any \(\eta>0\) with
\(I_c(\varepsilon)+\eta<1\),
\[
 Q(N)\gg_{c,\varepsilon,\eta}
 N^{1/2-I_c(\varepsilon)-\eta}\sqrt{\log N}.\tag{14c}
\]
Because \(I_c(\varepsilon)\to0\) as \(\varepsilon\downarrow0\), and
\(Q(N)\le P(N)=O(\sqrt{N\log N})\), this proves the second part of (7a).
For the first part, Borel--Cantelli and the Tauberian argument in Section 6
give \(|A\cap[0,N]|\sim2\sqrt{c/\pi}\sqrt{N\log N}\) almost surely.
The uniform \(L^2\) bound in (14a) makes the normalized counts uniformly
integrable, so their expectations have the same asymptotic.  Finally,
\[
 Q(N)\le\#\{i\le N:p_i\ge N^{-\delta}\}+N^{-\delta}P(N)
\]
gives the high-marginal index count.  If instead
\(p_i\le C(i+1)^{-\alpha}\), split at \(N^{1/4}\):
\(Q(N)\le N^{1/4}+C N^{-\alpha/4}P(N)
 \le N^{1/2-\delta_\alpha+o(1)}\), where
\(\delta_\alpha=\tfrac14\min(\alpha,1)>0\), contradicting (7a).
This also proves (7b) without assuming summability: on \([N/2,N]\),
\(\sum T_n/\lambda_n\le N^{1-\delta_\alpha+o(1)}\), whereas
\(\sum a_n=N^{1-I_c(\varepsilon)+o(1)}\); sum (14b) and use
\(I_c(\varepsilon)<\delta_\alpha\).

For a mixture, Tonelli's theorem makes the conditional deviation
probabilities summable for almost every component, simultaneously for a
countable sequence of \(\varepsilon\)'s.  Under each such component,
Borel--Cantelli gives \(S_n/\log n\to c/2\) in probability.  The Palm
coupling implies \(\operatorname{Var}(S_n)\le\lambda_n\).  Hence
\(\lambda_n/\log n\) cannot be unbounded (Chebyshev would put \(S_n\)
far above \(c\log n/2\)), and once bounded, the same variance bound gives
\((S_n-\lambda_n)/\log n\to0\) in probability.  Therefore the conditional
mean is automatically \((c+o(1))\log n\), and the preceding proof applies
componentwise.  This establishes the mixture assertion of Theorem 3.

## 4. An explicit compatible, fixed-cardinality failure

Fix any \(c>0\), and let \(\alpha=\sqrt{c/\pi}\).  Set \(X_0=0\).  For
\(j\ge1\) take consecutive cells
\[
 C_j=\{j^4,\ldots,(j+1)^4-1\},\quad N_j=|C_j|,
\]
and independently select exactly
\[
 m_j=\min\left(N_j,\left\lfloor
 \alpha N_j\sqrt{\frac{\log(j^4+2)}{j^4+1}}
 \right\rfloor\right)
\]
uniformly from \(C_j\).  This defines one honest probability law on all
of \(\mathbb N\), with exact compatibility of all restrictions, and
\(m_j\to\infty\).  Its marginal satisfies
\[
 p_i\sim\alpha\sqrt{\frac{\log i}{i}}.\tag{15}
\]
The usual arcsine Riemann sum gives
\(\sum_{i=0}^np_ip_{n-i}\sim\alpha^2\pi\log n=c\log n\).  The
without-replacement correction comes only from the one interval cell
containing \(n/2\) and is \(O(p_{\lfloor n/2\rfloor})=o(1)\); the
diagonal correction is also \(o(1)\).  Consequently
\[
 \mathbb E r_A(n)=(c+o(1))\log n.\tag{16}
\]
Moreover **every realization** has the correct prefix mass
\[
 |A\cap[0,x]|\sim2\sqrt{c/\pi}\sqrt{x\log x}.\tag{17}
\]
Indeed, complete-cell counts equal their expectations exactly, and the
error in the last partial cell is at most \(m_j=o(\sqrt{x\log x})\).
Nevertheless (2) holds, so this model fails the requested summable-tail
condition.  Equation (16) is an asymptotic mean, not a claim of exact
\(c\log n\) at small or all integers.

For large \(j\), \(m_j^2<N_j\).  A uniform \(m\)-subset of \(N>m^2\)
points with \(2\le m<N\) is not even a complex determinantal process: its
hypothetical fixed-size DPP kernel is a rank-\(m\) projection whose
normalized row vectors give \(N\) equiangular lines in \(\mathbb C^m\),
contradicting the elementary \(N\le m^2\) bound for such lines.  Thus the
microcanonical part of Theorem 1 genuinely goes beyond (D).

### A rigid single-target model with pairwise negative correlations

A separate finite example shows why Theorem 1 must not be extended to
*arbitrary* negatively correlated models just from pairwise covariance.
Let \(k\ge1\), \(s\ge2\), \(M=ks^2\), and \(n=2M-1\).  The
\(n+1=2M\) positions split into \(M\) reflection pairs \(\{i,n-i\}\).
Uniformly choose exactly \(k\) pairs to be fully occupied, then exactly
\(2k(s-1)\) of the remaining pairs to be singly occupied, choosing the
endpoint of each singleton fairly.  The remaining \(k(s-1)^2\) pairs are
empty.  This is a fixed-cardinality microcanonical law, with
\[
 |A|=2ks,\qquad r_A(n)=2k\quad\text{deterministically},\qquad
 \Pr(X_i=1)=p=1/s.
\]
For the two vertices in the same reflection pair,
\(\Pr(X_i=X_j=1)=k/M=p^2\), hence the covariance is zero.  By symmetry and
the fixed total cardinality, any two vertices in different pairs have
covariance
\[
 -\frac{p(1-p)}{2(M-1)}<0.
\]
Thus *all* pairwise covariances are nonpositive, although the count is
perfectly rigid.  For any fixed \(c>0\), choosing
\(s=\lfloor e^{k/c}/\sqrt{k}\rfloor\) gives, as \(k\to\infty\),
\(r_A(n)=(c+o(1))\log n\) and
\(p\sim\sqrt{c\log n/n}\).  The natural upper envelope (1) even holds
uniformly over each finite ground set.

This law is nevertheless **not negatively associated**.  For distinct
reflection pairs \(\{a,a'\},\{b,b'\}\), the increasing functions
\(U=X_aX_b\) and \(V=X_{a'}\lor X_{b'}\) depend on disjoint coordinates, but
\[
 \operatorname{Cov}(U,V)
 =\frac{(s-1)^2}{4s^4(M-1)^2}>0.\tag{17a}
\]
The finite laws also do not solve the projective problem: with the above
choice of \(s\), every fixed coordinate has inclusion probability \(1/s\to0\),
so their only finite-prefix limit is the empty set.  This example rules out
an argument based on pairwise covariances alone, not a possible general
strongly Rayleigh construction.

## 5. A universal variance floor, independent of either class

There is also a weaker obstruction for **every** global random set.  If
\(\mathbb E r_A(n)=c\log n+O(1)\), write
\(B=\sup_{n\ge2}|\mathbb E r_A(n)-c\log n|<\infty\) and
\(L_s=\log(1/(1-s))\).  Then
\[
 \boxed{(1-s)\sum_{n\ge0}\operatorname{Var}(r_A(n))s^n
       \ge cL_s-O_c(\sqrt{L_s})-O_{c,B}(1).}\tag{18}
\]
In particular \(\limsup_n\operatorname{Var}(r_A(n))/\log n\ge c\).
If the mean is exactly \(c\log n\) for all \(n\ge2\), the last error term
is \(O_c(1)\).  This does **not** rule out superpolynomial tail bounds at
the larger \(\varepsilon\log n\) scale: a variance of order \(\log n\)
can coexist with such bounds.

For completeness, here is the deterministic estimate behind (18), uniform
over all Boolean sequences.  Let \(F(z)=\sum X_i z^i\),
\(G(z)=\sum_{n\ge0}H_{n+1}z^n=-\log(1-z)/(z(1-z))\), and
\(T_s^2=\sum(r_A(n)-cH_{n+1})^2s^n\).  Parseval and \(X_i^2=X_i\) give
\[
 F(s)=\int|F(\sqrt{s}e^{i\theta})|^2\frac{d\theta}{2\pi}
 \le T_s+O_c(L_s^2).
\]
The error term is \(c\int|G(\sqrt{s}e^{i\theta})|d\theta/(2\pi)\).
At the positive real point \(s\), Cauchy--Schwarz yields
\[
 \frac{cL_s}{s(1-s)}=cG(s)
 \le F(s)^2+\frac{T_s}{\sqrt{1-s}}.
\]
Solving these two inequalities implies
\(\sqrt{1-s}\,T_s\ge\sqrt{cL_s}-O_c(1)\).  Since
\(H_{n+1}-\log(n+2)\) is uniformly bounded,
\[
 (1-s)\sum_n(r_A(n)-c\log(n+2))^2s^n
 \ge cL_s-O_c(\sqrt{L_s}).\tag{19}
\]
Taking expectations, the squared bias from \(c\log(n+2)\) is \(O_{c,B}(1)\)
under the mean hypothesis, which proves (18).  For a deterministic set,
(19) also gives
\(\limsup |r_A(n)-c\log n|/\sqrt{\log n}\ge\sqrt c\).

## 6. Cyclic templates and the remaining global gap

If a random model satisfied the desired summable deviations around
\(c\log n+o(\log n)\), Borel--Cantelli would give
\(r_A(n)\sim c\log n\) almost surely.  Each such sample's counting function
must satisfy (17).  Indeed,
\(F(t)=\sum_{a\in A}e^{-ta}\) has
\(F(t)^2\sim c t^{-1}\log(1/t)\), and the Laplace Tauberian theorem gives
\(A(x)\sim2\sqrt{c/\pi}\sqrt{x\log x}\).  If the model also has
\(\mathbb E r_A(n)=(c+o(1))\log n\), this same asymptotic holds for
\(\sum_{i\le x}p_i\): the elementary bound
\(A(x)^2\le\sum_{n\le2x}r_A(n)\) gives a uniform \(L^2\) bound on
\(A(x)/\sqrt{x\log x}\), and hence uniform integrability.  This aggregate
marginal constraint does **not** imply the pointwise envelope (1).

For a prefix \(B_M=A\cap[0,M)\), let
\(Q_M(t)=\#\{(a,b)\in B_M^2:a+b\equiv t\pmod M\}\).  The scaled prefix
measure converges to \(\sqrt{c/\pi}\,u^{-1/2}du\) on \((0,1)\).
Consequently, for every \(0<\alpha<\beta<1\),
\[
 \frac1{M\log M}\sum_{\alpha M\le t<\beta M}Q_M(t)
 \longrightarrow c\int_\alpha^\beta
 \left(2-\frac4\pi\arctan\sqrt u\right)du.\tag{20}
\]
The limiting cyclic shape approaches \(2c\) near 0 and \(c\) near 1.  In
particular,
\[
 \liminf_{M\to\infty}\frac1{\log M}
  \inf_{\lambda\in\mathbb R}\max_t|Q_M(t)-\lambda|\ge c/2.\tag{21}
\]
Thus a projective family whose actual prefixes are uniformly cyclic-flat to
\(o(\log M)\), along even a subsequence of scales, cannot be a solution.
This does not forbid templates used in interior blocks or non-flat templates.

The concrete Boolean extension gap is visible without cyclic approximation.
For a frozen \(B=A\cap[0,M)\) and the next block
\(C=\{a-M:a\in A\cap[M,2M)\}\), for all \(0\le t<M\),
\[
 r_A(M+t)=r_B(M+t)+2\sum_{b=0}^t1_B(b)1_C(t-b).\tag{22}
\]
The same Boolean vector \(1_C\) must satisfy all \(M\) rows, while the
old-old term is irrevocable.  A fractional convolution square exists
(`FractionalWitness.md`), but no global Boolean rounding or alteration
with uniform \(o(\log n)\) convolution error is supplied by (22).
`CompatibleBooleanPrefixes.md` gives an exact 64-prefix for which all old
constraints hold, no next-block row is individually impossible, and no
joint Boolean extension exists through 85.

Nothing above rules out a genuinely different globally coupled process.
In particular, every deterministic set is formally a diagonal DPP, but it
violates the sparse-marginal envelope whenever it is infinite; dropping that
hypothesis would therefore encompass the original open problem.  An
asymptotic-mean model with the requested summable tails is equivalent to an
Erdős-66 set via Borel--Cantelli and, conversely, the point mass at such a
set.  Requiring the mean to equal \(c\log n\) **exactly** is a stronger
condition; that converse does not assert it.

## 7. Checks

`python3 Submission/check_global_sparse_process.py` checks the exact-mean
interval identity as formal rational linear combinations of logarithms through
\(n=300\), checks (17a) in 580 exact parameter cases and one 48-outcome
enumeration, verifies (13) in 20,579 exact finite cases, and checks (8)--(11)
against exact finite probabilities for 96 rational DPP kernels and 300
independent microcanonical block laws.  It also prints finite mean and
Poisson-error bounds for the explicit quartic-cell model.  These computations
are checks, not substitutes for the proofs above.  The existing
`compatible_boolean_prefixes.py verify` independently checks the stated
frozen-prefix certificate with rational logarithm enclosures.
