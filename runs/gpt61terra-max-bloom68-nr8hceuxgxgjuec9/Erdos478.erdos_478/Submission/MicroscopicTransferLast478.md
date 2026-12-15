# Microscopic quotient transfer for the actual factorial recurrence

## Outcome and scope

**Erdős 478 remains unresolved here.** In particular, this note neither proves nor disproves
\[
 |\{1!,\ldots,(p-1)!\}\bmod p|/p\longrightarrow 1-e^{-1},
\]
nor proves Poisson singleton occupancy or even the asymptotic second collision moment. `Submission/Spec.lean` was not edited.

Write \(q=p-1\) and \(G=\mathbb F_p^*\). There is, however, an unconditional counterexample family to a rather natural *transfer*, using the actual field-index recurrence, not a synthetic lift. There are primes \(p\), integers \(m=2^B\to\infty\) with \(m=p^{o(1)}\), and nested subgroups
\[
 G=H_0\supset H_1\supset\cdots\supset H_B,
 \qquad H_s=(\mathbb F_p^*)^{2^s},
\]
with the following simultaneous properties.

* A uniformly sampled starting index sees, even as a **whole growing vector** of \(m+1\) consecutive ordinates, an asymptotically independent uniform process on the index-\(m\) quotient. Thus the same is true after every projection to the nested quotients; whenever their indices tend to infinity, their random-phase visit counts on their own scales have the expected Poisson limits.
* Nevertheless, for a uniformly random **independent absolute singleton target** \(U\), after conditioning any \(k\ge2\) actual factorials in the window to lie in \(UH_s\), each has exact conditional hit probability \(1/|H_s|\), but two at offsets \(d<e\) have joint hit probability asymptotic to
  \[
    \frac{(e-d)\,2^{s(k-2)}}{|H_s|^2}\quad(e-d\ge2),
  \]
  simultaneously for all offset sets and all \(s\). For adjacent offsets it is exactly zero; for any three distinct offsets, the joint singleton-hit probability is also exactly zero. In particular, even for \(k=2\), for a \(1-o(1)\) fraction of pairs the ratio to the conditionally independent benchmark tends to infinity. This is a **relative error at the singleton-pair scale**, not an unconditional macroscopic total-variation counterexample to Poisson occupancy.
* With no quotient conditioning at all, the actual number of hits of \(U\) in a random-phase window of length \(m\) has mean \(m/q\), but its two-hit probability is \((1+o(1))m^3/(6q^2)\), a factor \(\sim m/3\) larger than the Poisson probability at that vanishing mean. Moreover, even after conditioning all \(m\) ordinates to hit the target quotient and then conditioning on exactly two singleton hits, their normalized gap tends to \(\mathrm{Beta}(2,2)\), rather than the \(\mathrm{Beta}(1,2)\) law under independent singleton hits. The conditional marked-location laws stay \(8/27\) apart in total variation. This is a genuine independent absolute singleton statistic, but it conditions on a very rare event and is not the fixed-phase, length-\(q\) statistic in the conjecture.
* The fixed initial factorial phase is genuinely exceptional: its first \(2^s\) ordinates all lie in \(H_s\), while the random-phase quotient count tends to Poisson when \(2^s\to\infty\). This gives an unconditional failure of the random-phase-to-fixed-phase transfer on the quotient time scale.
* A stronger fixed-coset and fixed relative-singleton obstruction holds after resetting the starting ordinate to 1. Its original absolute target is \(f_I U'\), and is therefore **adaptive in the starting index**. It must not be confused with an independent absolute singleton target.

These conclusions are proved below by an exact conditional identity, multiplicative-character sums, and a finite Kummer–Chebotarev construction. They contradict the indicated universal conditional-independence and phase-transfer statements, **not** the original support conjecture. The collisions explicitly guaranteed below occur at gaps at most \(m\), contributing only \(O(m^2)=o(p)\); no full-window support deviation follows. The Galois fields may be extremely large, and the construction provides no useful upper bound for their splitting primes. I make no claim of literature-wide novelty.

## 1. An exact singleton-pair transfer identity

Let \(p\) be odd, \(q=p-1\), \(G=\mathbb F_p^*\), and
\[
 f_n=n!\pmod p\quad(0\le n\le q),\qquad
 P_r(X)=\prod_{j=1}^r(X+j).
\]
Fix \(1\le L<q\), set \(J=\{1,\ldots,q-L\}\) and \(Q=|J|=q-L\), and take \(I\) uniform on \(J\). Let \(H\le G\) have index \(m\), with \(b=|H|=q/m\). Choose \(U\) **independently** and uniformly from all of \(G\). For \(1\le d<e\le L\), put \(r=e-d\),
\[
 X=f_{I+d},\quad Y=f_{I+e},\quad
 A=\mathbf1_{X=U},\quad B=\mathbf1_{Y=U},\quad
 \mathcal E_H=\{XH=YH=UH\}.
\]
Finally define the deterministic integer counts
\[
 N_H(d,r)=\#\{n\in J:P_r(n+d)\in H\},\qquad
 D(d,r)=\#\{n\in J:P_r(n+d)=1\}.
\]
The recurrence \(f_{n+1}=(n+1)f_n\) gives \(Y/X=P_r(I+d)\). Whenever \(N_H(d,r)>0\), exactly
\[
 \boxed{\begin{aligned}
 \Pr(\mathcal E_H)&=\frac{N_H}{mQ},\\
 \Pr(A=1\mid\mathcal E_H)
 &=\Pr(B=1\mid\mathcal E_H)=\frac1b,\\
 \Pr(A=B=1\mid\mathcal E_H)&=\frac{D}{bN_H},\\
 \frac{\Pr(A=B=1\mid\mathcal E_H)}
      {\Pr(A=1\mid\mathcal E_H)\Pr(B=1\mid\mathcal E_H)}
 &=\frac{bD}{N_H}.
 \end{aligned}}                                                   \tag{1.1}
\]
Indeed, for each of the \(N_H\) eligible indices there are exactly \(b\) eligible targets \(U\). There is exactly one eligible target realizing \(A=1\), and both singleton hits are possible exactly at the \(D\) equal-value indices. This calculation uses an independent absolute target; the subsequent conditioning on its quotient is explicit.

There is an actual recurrence-sensitive upper bound. \(P_r(X)-1\) has degree \(r\), so \(D\le r\). For \(r=1\), \(D=0\): \(n+d\) is a nonzero least representative and \(n+d+1\ne1\). Character orthogonality and the complete Weil bound give, uniformly in \(d,r,m\),
\[
 \boxed{\quad
 \left|N_H(d,r)-\frac Qm\right|
       \le (r-1)\sqrt p+L+1.\quad}                              \tag{1.2}
\]
For (1.2), the \(r\) roots of \(P_r\) are simple and distinct, every nonprincipal character of \(G/H\) gives a nontrivial Kummer sum, and the complement of \(J\) in \(\mathbb F_p\) has \(L+1\) elements. No product vanishes on \(J\).

Consequently, if
\[
 \varepsilon=\frac mQ\{(r-1)\sqrt p+L+1\}<1,
\]
then the ratio in (1.1) is at most
\[
 \boxed{\quad \frac{rq}{Q(1-\varepsilon)}.\quad}                \tag{1.3}
\]
For \(L=O(m)\), \(m=p^{o(1)}\), this is \((1+o(1))r\), uniformly in all offsets. Section 4 constructs actual factorial primes attaining it, asymptotically, for **every** \(2\le r\le L-1\). Thus the recurrence alone does not give the desired relative ratio \(1+o(1)\), even though the two first-order conditional probabilities in (1.1) are exactly right.

## 2. Quotient mixing does not make the conditional interior uniform

### 2.1 Relative ordinates: an all-prime statement

Let \(\theta:G\to\mu_m\) be of exact order \(m\), so \(H=\ker\theta\). For any distinct \(1\le d_1<\cdots<d_k\le L\) and any \(z_i\in\mu_m\),
\[
 \left|\#\{n\in J:\theta(P_{d_i}(n))=z_i\ \forall i\}
       -\frac{Q}{m^k}\right|
 \le L\sqrt p+L+1.                                                \tag{2.1}
\]
To prove this, expand by character orthogonality. For a nonzero exponent vector, take the largest offset \(d_j\) with nonzero exponent. The factor \(X+d_j\) then has nonzero exponent modulo \(m\), so the product of the \(P_{d_i}\)'s is not an \(m\)-th power. It has at most \(L\) distinct roots; Weil and the \(L+1\) omitted field points give (2.1). The bound is uniform in the vector and in \(m\).

Assume \(m\to\infty\), \(m=p^{o(1)}\), and \(L=O(m)\). For any \(d<e\le L\) and \(a,c\in\mu_m\), the event
\[
 E_{a,c}=\{\theta(P_d(I))=a,\ \theta(P_e(I))=c\}
\]
has \(N_{a,c}=Qm^{-2}(1+o(1))\) possible phases. Conditional on this event, \(P_d(I)\) is supported on at most \(N_{a,c}\) points of its \(b\)-element coset \(C_a=\theta^{-1}(a)\). Hence, uniformly in offsets and quotient values,
\[
 \boxed{\quad d_{\rm TV}\bigl(\mathcal L(P_d(I)\mid E_{a,c}),
                         \operatorname{Unif}(C_a)\bigr)
 \ge 1-\frac{N_{a,c}}b
 =1-\frac{1+o(1)}m\longrightarrow1.\quad}                         \tag{2.2}
\]
If \(d=1\), \(P_1(n)=n+1\) is injective on \(J\), so equality holds in the first inequality. This applies to **every** such prime and every indicated quotient; no special prime family is needed.

This does not contradict the phase-averaged quotient Poisson theorem. The conditional sample has only about \(p/m^2\) possible phases whereas the coset has about \(p/m\) residues. It does show that full total-variation uniformity *inside a coset after conditioning on two quotient hits* is not a valid bridge.

### 2.2 Absolute ordinates and a useful uniform character estimate

The same conclusion holds for the genuine absolute labels \(f_{I+d},f_{I+e}\), not merely for ratios. For completeness, here is the shifted-factorial estimate behind it, also used in the existing quotient theorem.

Suppose \(L\le K/3\), \(K=\lfloor p^{1/4}\rfloor\), and let \(P\) be a product of powers of \(X+1,\ldots,X+L\). For \(E\not\equiv0\pmod m\), uniformly in \(P,E,\theta\),
\[
 \left|\sum_{n\in J}\theta(f_n)^E\theta(P(n))\right|
 \ll K+L+Q\sqrt{\frac{L+1}{K}}
       +\sqrt{Q(K+L)\sqrt p\log(2p)}.                            \tag{2.3}
\]
Here and below the implied constant is absolute. Exponents may be reduced modulo \(m\) at nonzero arguments; the Weil bounds used below depend on the number of distinct zeros and poles, not on their multiplicities or the order of \(\theta\). To see (2.3), trim \(O(K)\) boundary terms and average shifts \(0\le h<K\). The recurrence writes the shifted term as
\(\theta(f_n)^E\theta(P_h(n)^E P(n+h))\). Cauchy gives cross terms indexed by \(u<h\). If \(h-u>2L\), their rational function is
\[
 \frac{P(X+h)}{P(X+u)}\prod_{j=u+1}^h(X+j)^E.
\]
At least one of the \(h-u\) roots of the last product avoids the at most \(2L\) roots and poles of the first ratio, so its exponent is nonzero modulo \(m\). The function is not an \(m\)-th power and has \(O(K+L)\) roots and poles. Weil plus completion gives \(O((K+L)\sqrt p\log(2p))\) for each such cross term. The \(O(K(L+1))\) close pairs are bounded trivially. More explicitly, taking \(J'=\{1,\ldots,Q-K+1\}\) and \(z_h(n)=\theta(P_h(n)^E P(n+h))\), the shift and Cauchy steps are
\[
 \left|\sum_{n\in J}\theta(f_n)^E\theta(P(n))\right|
 \le K+\frac{\sqrt Q}{K}
      \left(\sum_{n\in J'}\left|\sum_{0\le h<K}z_h(n)\right|^2\right)^{1/2},
\]
and the parenthesized sum is
\[
 \ll QK(L+1)+K^2(K+L)\sqrt p\log(2p).
\]
This proves (2.3). If \(E=0\) and \(P\) is not an \(m\)-th power, the complete-field bound plus endpoints is \(O(L\sqrt p+L+1)\).

Expanding a specified vector of \(k\) absolute quotient labels, including a possible offset 0, yields
\[
 \Pr(\theta(f_{I+d_i})=z_i\ \forall i)=m^{-k}+O(\Delta_{p,L}),
                                                                  \tag{2.4}
\]
uniformly in distinct \(0\le d_i\le L\), in \(k\), and in all labels, where, for \(Q\asymp p\), we take the explicit error scale
\[
 \Delta_{p,L}:=p^{-1/8}(\sqrt{L+1}+\sqrt{\log(2p)})
                 +\frac{L}{\sqrt p}+\frac{K+L}{p}.               \tag{2.5}
\]
The bound is independent of \(k\): there are at most \(L\) polynomial roots. If the total exponent \(E\) is zero and the character vector is not, the largest nonzero positive-offset exponent certifies a non-power; if all positive-offset exponents were zero, the offset-0 exponent would also be zero. This proves (2.4).

In particular, for the generic subpower regime above, every two-coordinate absolute quotient pattern has \(Qm^{-2}(1+o(1))\) phases. Thus (2.2), with \(P_d(I)\) replaced by \(f_{I+d}\) and \(E_{a,c}\) replaced by
\(\{\theta(f_{I+d})=a,\theta(f_{I+e})=c\}\), also holds. For at least a \(1-(1+o(1))/m\) fraction of individual residues in the first prescribed coset, the conditional probability of that residue is **zero**. These statements concern random starting phase; they do not estimate a distinguished \(q\)-step factorial window.

Equation (2.4) also proves more than fixed-order quotient mixing if \(m^{L+1}\Delta_{p,L}\to0\): the complete vector \((\theta(f_I),\ldots,\theta(f_{I+L}))\) is within total variation \(O(m^{L+1}\Delta_{p,L})\) of \(L+1\) independent uniform quotient labels. This stronger, growing-dimensional assertion is used only on the specially chosen primes below. It is **not** asserted for every subpower \(m\): \(m^L\) can be much larger than \(p\).

## 3. One number-field construction, with all root marks prescribed

Fix integers \(m,L\ge2\). Put
\[
 F_r(X)=P_r(X)-1\qquad(1\le r\le L),
\]
so \(F_1(X)=X\). Every \(F_r\) with \(r\ge2\) is irreducible over \(\mathbb Q\). Indeed, if the monic polynomial factors into nonconstant monic \(A,B\in\mathbb Z[X]\), then \(A(-j)B(-j)=-1\), so \(A(-j)+B(-j)=0\) for all \(1\le j\le r\). The nonzero polynomial \(A+B\) has degree less than \(r\), a contradiction. Thus the \(F_r\) with \(r\ge2\) are separable, have no integer roots, and have pairwise nonzero resultants. \(F_1=X\) is also coprime to them. Their translated polynomials \(F_r(X-h)\), \(2\le r\le L\), \(|h|\le L\), are pairwise distinct irreducibles: different degrees distinguish \(r\), and for fixed \(r\) the coefficient of \(X^{r-1}\) is \(r(r+1)/2-rh\). Their pairwise resultants are nonzero.

Let \(K_{m,L}\) be a finite Galois extension containing:

1. \(\zeta_m\), the splitting fields of \(F_r\) for \(2\le r\le L\), and an \(m\)-th root of each integer \(1,\ldots,L\);
2. an \(m\)-th root of every algebraic number \(\alpha+h\), for every root \(\alpha\) of every \(F_r\) with \(2\le r\le L\) and every integer \(|h|\le L\).

The numbers \(\alpha+h\) are nonzero, since those \(F_r\) have no integer roots. Taking a Galois closure makes all conjugates and roots available. By Chebotarev, a positive-density set of primes splits completely in this fixed field. Exclude the finitely many primes dividing the relevant discriminants and translated resultants, and take \(p\) larger than \(L!\) and than all nonzero integers \(|F_r(t)|\) with \(2\le r\le L\), \(|t|\le 2L\). For such a prime, choose a prime of \(K_{m,L}\) above \(p\). All the indicated algebraic numbers and their chosen roots are integral; reduction has residue field \(\mathbb F_p\), and the discriminant exclusions match the reductions of the \(\alpha\)'s bijectively with the polynomial roots. Reducing the equations \(\beta^m=\alpha+h\) proves the marked power conditions below. Every remaining splitting prime has the following properties:

* \(m\mid q\), and \(1,\ldots,L\in H=(G)^m\).
* For every \(2\le r\le L\), \(F_r\) has \(r\) distinct roots in \(\mathbb F_p\). Each root's least representative \(x\) satisfies
  \[
    L+1\le x\le q-L.                                             \tag{3.1}
  \]
  Indeed, otherwise \(x\) is congruent to a fixed integer in \([-L,L]\), contradicting the size and nonvanishing of \(F_r\) there.
* For every such root and \(|h|\le L\), \(x+h\in H\). All these shifted roots, for all triples \((r,x,h)\), are distinct: the translated resultants and discriminants were excluded.

The last property has a useful **elementary scale obstruction**. Since all the shifted roots lie in \(H\),
\[
 \boxed{\quad
 \frac qm\ge(2L+1)\sum_{r=2}^L r
 =(2L+1)\left(\frac{L(L+1)}2-1\right).\quad}                    \tag{3.2}
\]
When \(L=m\), this forces \(p-1\gg m^4\), independently of any effective Chebotarev bound. Thus the very strong marked construction with these good-reduction exclusions cannot be pushed to \(m\asymp\sqrt p\); its guaranteed \(O(m^2)\) short-gap collision mass is necessarily \(o(p)\).

Now take \(m=L=2^B\), let \(B\to\infty\), and choose a strictly increasing splitting prime \(p=p_B\) for each field, additionally requiring
\[
 p\ge m^{m^2}\quad\text{and}\quad m^{m+1}\Delta_{p,m}\le\frac1m. \tag{3.3}
\]
The latter can be arranged by choosing each prime sufficiently large; it is also compatible with the displayed lower bound. These are ordinary Chebotarev choices for a *fixed* field at each stage, not a uniform effective estimate as the field grows. In particular \(m=p^{o(1)}\), and all errors below are uniform in the specified offsets and levels.

## 4. What the family does to nested targets

Write \(m_s=2^s\), \(H_s=G^{m_s}\), and \(b_s=q/m_s\) for \(1\le s\le B\). We use the same independent random \(I\in J\) and \(U\in G\) at every level, so the two-hit quotient events \(\mathcal E_{H_s}\) are genuinely nested.

### 4.1 Full quotient-vector mixing, but a fixed-phase burst

By (2.4)–(2.5) and (3.3), the entire \((m+1)\)-vector
\[
 (\theta(f_I),\theta(f_{I+1}),\ldots,\theta(f_{I+m}))
\]
has total-variation distance \(o(1)\) from independent uniform variables in \(\mu_m\). In fact every one of its \(m^{m+1}\) patterns has probability \((1+o(1))m^{-(m+1)}\), uniformly. Projecting gives the corresponding statement simultaneously for all nested levels, and also after conditioning the starting ordinate to lie in a prescribed quotient coset. For every sequence \(s=s_B\le B\) with \(m_s\to\infty\), the random-phase number of hits of a fixed index-\(m_s\) coset among the next \(m_s\) ordinates therefore converges to \(\mathrm{Poisson}(1)\); this future-hit count does so also when the starting ordinate is conditioned to be a hit. If the conditioned starting hit is included in the count, the limit is instead \(1+\mathrm{Poisson}(1)\).

At the distinguished phase \(0\), in contrast, every \(j\le m\) lies in \(H\), so every \(f_j=j!\) lies in \(H_s\). Thus its first \(m_s\) ordinates hit the fixed target \(H_s\) exactly \(m_s\) times. If instead the quotient target is selected independently and uniformly among the \(m_s\) cosets, the fixed-phase hit count is
\[
 \Pr(Z=0)=1-\frac1{m_s},\qquad
 \Pr(Z=m_s)=\frac1{m_s}.                                        \tag{4.1}
\]
It converges in distribution to 0, not \(\mathrm{Poisson}(1)\). Nevertheless, each coset of every \(H_s\) contains \((1+o(1))q/m_s\) occurrences in the full fixed factorial word: use the one-coordinate case of the vector estimate and add the last \(m\) indices. Moreover \(p>m!\), so \(1!,\ldots,m!\) are genuinely distinct as integer residues; target 1 occurs exactly once in that prefix. This is an exact factorial fixed-phase obstruction at a **sublinear quotient time**, not a statement about the full \(q\)-step singleton support.

### 4.2 Independent absolute singleton target: joint conditional failure

For \(1\le d<e\le m\), \(r=e-d\ge2\), each root \(x\) of \(F_r\) in (3.1) gives the valid start \(n=x-d\in J\), and every such start is a root. Thus \(D(d,r)=r\); for \(r=1\), \(D=0\). By (1.2),
\[
 N_{H_s}(d,r)=\frac Q{m_s}(1+o(1))
\]
uniformly in \(s,d,r\). Consequently (1.1) becomes
\[
 \boxed{\quad
 \Pr(A=1\mid\mathcal E_{H_s})
 =\Pr(B=1\mid\mathcal E_{H_s})=\frac1{b_s},\qquad
 \Pr(A=B=1\mid\mathcal E_{H_s})
 =\frac{r(1+o(1))}{b_s^2}\quad(r\ge2),\quad}                    \tag{4.2}
\]
and the joint probability is exactly zero for \(r=1\). Also \(\Pr(\mathcal E_{H_s})=(1+o(1))/m_s^2\), as expected from the quotient law. The target \(U\) here is an independent **absolute field residue**, chosen before the conditioning.

The construction actually controls arbitrary joint conditioning on the nested targets. Let \(T\subseteq\{1,\ldots,m\}\), \(|T|=k\ge2\), and set
\[
 \mathcal E_{T,s}=\{f_{I+j}\in UH_s\text{ for every }j\in T\},\qquad
 A_j=\mathbf1_{f_{I+j}=U}.
\]
The events are nested as \(s\) increases. The full-vector estimate shows, uniformly in \(T,k,s\), that
\[
 \Pr(\mathcal E_{T,s})=(1+o(1))m_s^{-k}.                         \tag{4.2a}
\]
Moreover, for every \(d<e\) in \(T\), putting \(r=e-d\), the exact one-hit marginals and joint hit are
\[
 \boxed{\quad
 \Pr(A_j=1\mid\mathcal E_{T,s})=\frac1{b_s}\ (j\in T),\qquad
 \Pr(A_d=A_e=1\mid\mathcal E_{T,s})=
 \begin{cases}
 (1+o(1))\,r m_s^{k-2}/b_s^2,&r\ge2,\\
 0,&r=1.
 \end{cases}\quad}                                                \tag{4.2b}
\]
To prove this, let \(N_{T,s}\) be the number of phases for which the quotient labels at all offsets in \(T\) are equal. The uniform relative error of the entire quotient vector yields \(N_{T,s}=(1+o(1))Q/m_s^{k-1}\), even when \(k\) grows to \(m\). Each such phase allows exactly \(b_s\) target residues, one of which gives any specified single hit. For \(r\ge2\), all \(r\) collision phases also satisfy *every* quotient condition in the window: if \(x\) is a root of \(F_r\), then \(I=x-d\) and \(I+j=x+(j-d)\in H\subseteq H_s\) for every \(1\le j\le m\). Thus the joint probability is exactly \(r/(b_sN_{T,s})\), proving (4.2b).

There is no corresponding triple hit at all. For any \(d<e<h\) in the window,
\[
 f_{I+d}=f_{I+e}=f_{I+h}
 \quad\Longrightarrow\quad
 F_{e-d}(I+d)=F_{h-d}(I+d)=0.
\]
The two polynomials have no common root on the selected primes; a gap 1 is impossible directly. Therefore, for \(k\ge3\) and any distinct \(d,e,h\in T\),
\[
 \boxed{\quad\Pr(A_d=A_e=A_h=1\mid\mathcal E_{T,s})=0,\quad}    \tag{4.2c}
\]
while conditionally independent singleton hits would have probability \(b_s^{-3}>0\). These are independent-absolute-target statements; the phase is still random. The events with large \(k\) are exceptionally rare even though (4.2a) gives their correct relative quotient frequency.

The average of the true ratios to \(1/b_s^2\), over all \(\binom m2\) offset pairs under the two-hit event, is
\[
 (1+o(1))\left(\frac{m+1}{3}-\frac2m\right).                    \tag{4.3}
\]
Indeed \(\sum_{r=2}^{m-1}r(m-r)=m(m-1)(m+1)/6-(m-1)\). In fact a \(1-o(1)\) fraction of pairs have \(r\ge\sqrt m\), and their individual ratios tend to infinity. Thus even an iid law for the **entire** quotient vector, valid at every nested level, does not supply relative-error control of the conditional singleton joint probability. The distinction between relative and absolute errors is essential: all probabilities in (4.2) still tend to zero. Moreover, a single actual gap-\(r\) collision is re-encountered for \(m-r\) choices of local phase and offset; the \(\asymp m^3\) local count is **not** \(\asymp m^3\) distinct full-word collision edges.

There is also an unconditional singleton statement without any quotient conditioning. Let
\[
 W=\sum_{j=1}^m\mathbf1_{f_{I+j}=U},\qquad
 S_2=\sum_{r=2}^{m-1}r(m-r)
 =\frac{m(m-1)(m+1)}6-(m-1).
\]
By (4.2c) before conditioning, \(W\le2\) for every \((I,U)\). Each of its \(m\) indicators has mean \(1/q\), and the exact pair counts give
\[
 \boxed{\quad
 \Pr(W=2)=\frac{S_2}{Qq},\quad
 \Pr(W=1)=\frac mq-\frac{2S_2}{Qq},\quad
 \Pr(W=0)=1-\frac mq+\frac{S_2}{Qq}.\quad}                     \tag{4.3a}
\]
Thus \(\mathbb EW=m/q\), but
\[
 \frac{\Pr(W=2)}{\Pr(\operatorname{Poisson}(m/q)=2)}
 =(1+o(1))\frac m3\longrightarrow\infty.                          \tag{4.3b}
\]
This is a failure of *relative* Poisson accuracy at a vanishing mean. Both laws still converge weakly to zero, and these short-window statistics do not disprove a singleton Poisson law on the full \(q\)-step fixed phase.

There is also a nonvanishing **conditional marked-location** discrepancy, even inside the complete quotient event. For \(m\ge3\), let \(\mathcal E_{\rm all,s}=\mathcal E_{\{1,\ldots,m\},s}\), and, on \(W=2\), write \(1\le\tau_1<\tau_2\le m\) for the two hit locations. Every double-hit phase is one of the marked root phases, so the argument above gives \(\{W=2\}\subseteq\mathcal E_{\rm all,s}\) for **every** \(s\). Therefore, exactly,
\[
 \Pr\bigl((\tau_1,\tau_2)=(d,e)\mid W=2,\mathcal E_{\rm all,s}\bigr)
 =\frac{(e-d)\mathbf1_{e-d\ge2}}{S_2}.                            \tag{4.3c}
\]
Under a model in which the labels are independent uniform within the target coset after \(\mathcal E_{\rm all,s}\), conditional on exactly two singleton hits all \(\binom m2\) location pairs are instead equally likely. The actual gap distribution consequently has mass \(r(m-r)/S_2\) at \(r\ge2\), while the independent model has mass \((m-r)/\binom m2\) for \(r\ge1\). As \(m\to\infty\), the normalized gap converges weakly to \(\mathrm{Beta}(2,2)\), with density \(6x(1-x)\), rather than \(\mathrm{Beta}(1,2)\), with density \(2(1-x)\). More precisely, the total variation between the two **discrete pair-location laws** is
\[
 \frac12\sum_{r=1}^{m-1}(m-r)
 \left|\frac{r\mathbf1_{r\ge2}}{S_2}-\frac1{\binom m2}\right|
 \longrightarrow \frac12\int_0^1(1-x)|6x-2|\,dx
 =\boxed{\frac8{27}}.                                             \tag{4.3d}
\]
The same value is the total variation between the discrete gap laws, because the likelihood ratio depends only on the gap. The phase is random and \(U\) is the independent absolute target, chosen **before** both conditionings. These conditionings are rare: by (4.2a), \(\Pr(\mathcal E_{\rm all,s})=(1+o(1))m_s^{-m}\), while \(\Pr(W=2,\mathcal E_{\rm all,s})=S_2/(Qq)\to0\). In fact
\[
 \frac{\Pr(W=2\mid\mathcal E_{\rm all,s})}
      {\Pr(\mathrm{Poisson}(m/b_s)=2)}
 =(1+o(1))\,\frac m3\,m_s^{m-2},                                \tag{4.3e}
\]
uniformly in \(s\). This again concerns relative error at a vanishing mean. Indeed, each conditional one-hit marginal is \(1/b_s\), so \(\Pr(W>0\mid\mathcal E_{\rm all,s})\le m/b_s\to0\); the same holds for the independent interior model. Thus the *unconditioned-on-\(W=2\)* binary vectors after \(\mathcal E_{\rm all,s}\) actually have total-variation distance at most \(2m/b_s=o(1)\). Equation (4.3d) does not contradict that fact or the full-word conjecture.

For a particular absolute quotient coset, the locations of the exceptional singleton labels depend on the actual factorials. For a fixed pair, there are only \(r\) collision phases and hence at most \(r\) such absolute singleton targets. We do **not** claim that a predetermined absolute target or a predetermined absolute coset contains one of them for infinitely many selected primes. Formula (4.2) is the non-adaptive, independent-target statement that is actually proved.

### 4.3 Fixed relative coset and marked singleton: a stronger but adaptive statement

Fix \(1\le d<e\le m\) with \(r=e-d\ge2\). Reset the ordinate at the random phase to 1 and write \(V_j=P_j(I)=f_{I+j}/f_I\). For every collision root \(x\) from (3.1), \(I=x-d\) satisfies
\[
 I+j=x+(j-d)\in H\qquad(1\le j\le m).
\]
Therefore every \(V_j\) lies in \(H\) at all \(r\) collision phases of a pair \(d,e\). From (2.1), for each \(a\in\mu_m\),
\[
 N_a^{\rm rel}:=\#\{n\in J:\theta(P_d(n))=\theta(P_e(n))=a\}
 =\frac Q{m^2}(1+o(1)),                                        \tag{4.4}
\]
while the number of equal-label phases in this event is exactly \(r\) for \(a=1\), and 0 for \(a\ne1\).

If \(U'\) is independently uniform in the **fixed relative coset** \(C_a\), the two one-hit probabilities conditional on that quotient event are \(1/b\). The ratio of their joint probability to \(1/b^2\) is
\[
 \boxed{\quad
 \frac{bD_a}{N_a^{\rm rel}}=
 \begin{cases}(1+o(1))mr,&a=1,\\0,&a\ne1.\end{cases}\quad}      \tag{4.5}
\]
This shows extreme concentration in a predetermined relative coset, even though all quotient pairs have the correct frequencies. In original absolute coordinates the target is \(f_IU'\), which depends on \(I\); it is **not** the independent target of (4.2).

One can condition on the entire predetermined quotient path
\[
 \mathcal P=\{\theta(P_j(I))=1\text{ for all }1\le j\le m\}.
\]
By (2.1) and (3.3), its number of phases is
\(N_*=(1+o(1))Q/m^m\). All \(r\) collision phases of every nonadjacent pair lie in \(\mathcal P\), so
\[
 \Pr(V_d=V_e\mid\mathcal P)=\frac r{N_*},\qquad
 \frac{\Pr(V_d=V_e\mid\mathcal P)}{1/b}
 =(1+o(1))r\,m^{m-1}.                                           \tag{4.6}
\]
The whole path is rare but has its correct iid-quotient probability \((1+o(1))m^{-m}\). Its conditional interior is nevertheless almost maximally nonuniform: any one \(V_d\) is supported on at most \(N_*\) elements of \(H\), giving total variation at least \(1-(1+o(1))m^{1-m}\).

There is also an exact **marked relative singleton** count. Let
\(W_1=\#\{1\le j\le m:P_j(I)=1\}\). The root sets of the \(F_j\)'s are disjoint on our primes; the degree-one root \(I=0\) is not in \(J\). All other roots lie in \(\mathcal P\). Consequently
\[
 \boxed{\quad
 \Pr(W_1=1\mid\mathcal P)=
 \frac{m(m+1)/2-1}{N_*},\qquad
 \Pr(W_1\ge2\mid\mathcal P)=0.\quad}                              \tag{4.7}
\]
The relative target 1 corresponds to the actual target \(f_I\), i.e. a Palm target chosen from the starting index. Equation (4.7) is not a fixed absolute singleton estimate.

Finally, write \(c_r=\#\{1\le n\le q-r:f_n=f_{n+r}\}\). The full factorial word has exactly \(c_r=r\) at each gap \(2\le r\le m\), and the corresponding starts are pairwise distinct across those gaps. Hence its deficit is at least \(m(m+1)/2-1\). By (3.2) this forced contribution is \(O(\sqrt p)=o(p)\). It supplies neither an upper bound on the actual deficit nor a positive-proportion disproof.

## 5. The full fixed-phase occupancy and the right TV scale

For the actual **distinguished full word** let
\[
 r(a)=\#\{1\le n\le q:f_n=a\},\quad
 N_C=\sum_{a\in C}r(a),\quad M_C=\#\{a\in C:r(a)>0\},\quad
 C_k=\sum_a{r(a)\choose k},\quad C_k(H)=\sum_C{N_C\choose k}.
\]
There is an exact fixed-phase analogue of (1.1). Choose a uniformly random \(k\)-element subset \(\{I_1<\cdots<I_k\}\subseteq\{1,\ldots,q\}\), independently choose \(U\in G\), and condition on
\(\mathcal E^{(k)}=\{f_{I_j}\in UH\text{ for all }j\}\). If \(C_k(H)>0\), then
\[
 \boxed{\quad
 \Pr(f_{I_j}=U\mid\mathcal E^{(k)})=\frac1b,\qquad
 \Pr(f_{I_1}=\cdots=f_{I_k}=U\mid\mathcal E^{(k)})
 =\frac{C_k}{b\,C_k(H)}.\quad}                                    \tag{5.1}
\]
Indeed there are \(bC_k(H)\) eligible pairs of an index subset and a target, and \(C_k\) of them have all singleton hits. Dividing the joint probability by the independent-interior benchmark \(b^{-k}\) gives \(b^{k-1}C_k/C_k(H)\).

The known uniform factorial character bound of Garaev–Luca–Shparlinski gives
\(N_C=b+O(p^{7/8}(\log p)^{1/4})\), uniformly in cosets. If \(m=p^{o(1)}\), then \(N_C=b(1+o(1))\), and for each fixed \(k\),
\[
 C_k(H)=(1+o(1))\frac{q b^{k-1}}{k!},\qquad
 \frac{\Pr(\text{all singleton hits}\mid\mathcal E^{(k)})}{b^{-k}}
 =(1+o(1))\frac{k!C_k}{q}.                                       \tag{5.2}
\]
Thus at \(k=2\), a relative singleton transfer for the **full fixed phase** is precisely the missing assertion \(C_2\sim q/2\); for all fixed \(k\), it is precisely the stronger Poisson-moment route. Equations (5.1)–(5.2) are accounting identities, **not** estimates of those moments or a solution of the conjecture. In particular, the random-phase local calculations in Section 4 do not provide them.

A second identity helps prevent another false transfer. When \(N_C>0\), let \(\mu_C(a)=r(a)/N_C\) be the law of an occurrence chosen uniformly from indices whose factorial belongs to \(C\), and let \(\nu_C\) be uniform on that \(b\)-element coset. Since
\(d_{\rm TV}(\mu_C,\nu_C)=1-\sum_a\min(r(a)/N_C,1/b)\),
\[
 \boxed{\quad
 0\le d_{\rm TV}(\mu_C,\nu_C)-\left(1-\frac{M_C}{b}\right)
 \le\frac{(N_C-b)_+}{N_C}.\quad}                                \tag{5.3}
\]
If \(N_C\le b\) there is equality with the empty fraction, because every occupied residue has probability at least \(1/b\). If \(N_C>b\), each occupied residue contributes at most \((N_C-b)/(bN_C)\) to the excess, and there are at most \(b\) of them.

Since \(N_C=b(1+o(1))\) uniformly in the same subpower-index range, (5.3) implies the unconditional exact-scale relation
\[
 \boxed{\quad
 \frac1m\sum_{C\in G/H}d_{\rm TV}(\mu_C,\nu_C)
 =1-\frac{|\{f_1,\ldots,f_q\}|}{q}+o(1).\quad}                   \tag{5.4}
\]
The same observation works with the square/nonsquare quotient \(m=2\) on every odd prime. Thus the desired support limit would correspond to an average empirical conditional TV of \(1/e\), **not** to TV tending to zero. Equation (5.4) is an identity-level reformulation, not a proof of that value or an independent conditional criterion. It also distinguishes a fixed empirical factorial word from an annealed iid draw: even a Poisson occupancy profile has many empty residues inside each large coset.

## 6. Finite verification and remaining obstacle

`python3 Submission/check_microscopic_transfer_last478.py` exhaustively checked the exact independent-target counts in 1,410 prime/divisor/offset-set cases over 20 small primes (including conditioning on three or four quotient hits), the injective \(d=1\) TV formula, (5.3) in 15,160 abstract word/coset cases, and (5.1) in 14,152 abstract fixed-phase word/coset/moment cases. Symbolic checks verified irreducibility for degrees 2 through 7 and 105 translated resultants; the script also checks the exact gap-law normalization and the rational integral behind (4.3d), with finite \(m=1024\) TV `0.295866784016`. The proofs above do not depend on these checks.

A larger reproducible finite example is in `Submission/check_microscopic_transfer_last478.cpp`. At the prime \(p=23,824,681\), with \(m=2,L=3\), the roots of \(F_2\) are `3192726, 20631952` and those of \(F_3\) are `20317570, 17696349, 9635437`. The example checks that 2, 3 and every root shifted by \(-3,\ldots,3\) are squares. For offsets \(1,3\), the counts in the square and nonsquare **relative** cosets are respectively
\[
 N^{\rm rel}=(5,955,297,\ 5,957,040),\qquad D^{\rm rel}=(2,0).
\]
The corresponding joint-to-iid ratio in the square coset is `4.000586...`; for an independent absolute target averaged over both target cosets it is `2.0000005...`. Conditioning instead on all three absolute ordinates hitting the random target quotient gives 5,956,167 eligible phases and a pair ratio `4.0000020...`, illustrating (4.2b). The only double-hit location pair in these three-slot windows is \((1,3)\), giving a conditional pair-location TV of \(2/3\) versus the uniform-pair model. The all-square relative path has 2,977,647 phases, of which exactly 5 hit marked relative singleton 1 and none hit it twice. The full factorial support in this one example is 15,060,032 residues, with support/q `0.632118962...`; its average coset-conditional TV is `0.367927121...`. These finite calculations illustrate the formulas only, and do not establish an asymptotic claim.

The remaining arithmetic problem is at long gaps and the distinguished full phase. To prove the stronger Poisson-moment route one would already need the marked full-window estimate
\(\sum_{a\in G}\binom{r(a)}2=q/2+o(p)\), and then higher moments or another direct support argument. Neither (1.3), quotient Poisson, the infinite short-gap family, nor the empirical identity (5.4) supplies it. Conversely, the short-gap construction cannot by itself give a fixed positive support deviation. A successful singleton transfer would have to exploit genuinely new arithmetic beyond coarse quotient statistics and the local conditional bounds proved here.

External standard inputs: the Weil bound for multiplicative and mixed character sums, interval completion, and Chebotarev. The factorial character bound is from Garaev–Luca–Shparlinski, *Character sums and congruences with n!*, arXiv:math/0403422. The prior local quotient and synthetic-lift analyses are `Submission/RareEventFactorialNew478.md` and `Submission/SkewProductDynamics478.md`; the full-vector estimate above includes its own shifted-sum derivation. The SHA-256 of `Submission/Spec.lean` was `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc` before this work.
