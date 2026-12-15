# Erdős 478: prime averages, multiplication identities, and the singleton gap

## 1. Outcome

For an odd prime put

\[
 q=p-1,\quad m=q/2,\quad f_n=n!\pmod p\ (0\le n\le q),\quad
 A_p=\{f_n:1\le n\le q\}.
\]

**The requested proof or disproof is not obtained.** In particular, this
note proves neither \(|A_p|/p\to1-e^{-1}\) for every prime nor a fixed
positive discrepancy for \(|A_p|/p\) on infinitely many primes. Several
results below are about an auxiliary ratio of *three* factorials. Even a
positive-density discrepancy for that auxiliary statistic is not a
counterexample to the support conjecture.

The main derived results are:

* An exact Kummer-field expression for a factorial-ratio index \(J_p\),
  and the unconditional dyadic prime-average lower bound
  \(\liminf \mathbb E_X J_p/\log\log X\ge7/8\). The proof uses the
  abelian-subgroup form of effective Chebotarev, a conductor estimate, and
  quadratic descent of a sufficiently exceptional zero. Under GRH, a
  separate argument gives \(\liminf \mathbb E_XJ_p/\log X\ge7/32\).
  These are **lower bounds**, not asymptotics for \(J_p\), and concern
  the ratio word, not \(|A_p|\).
* Stewart's greatest-prime-factor theorem gives an explicit infinite
  family with \(\operatorname{ord}_p(2)=o(p)\), and extremely many
  ratio collisions. It does **not** give a factorial-support discrepancy.
* A positive-density family admits synthetic nonfactorial words satisfying
  Wilson reflection, the actual duplication constant, and any prescribed
  finite list of Gauss multiplication ratio identities, but with support
  at most \((p-1)/3\). These words fail the actual multiplier permutation
  and character equidistribution. This is a no-transfer example, **not** a
  counterexample to Erdős 478.
* For actual factorials, a root-field argument with explicit overlap
  control gives an unconditional average deficit of size
  \(\log\log X/\log\log\log X\). A precise singleton moment and
  signed-cancellation gap remains at the scale of \(p\).

Here and below
\[
 \mathbb E_X F(p)=\frac{1}{\pi(2X)-\pi(X)}
                     \sum_{X<p\le2X}F(p).
\]
All logs are natural. The finite computations in §6 do not prove an
asymptotic. The literature search was restricted to the local `/corpus`;
external DNS was unavailable. The derivations below are not claimed to be
literature-wide novel. `Submission/Spec.lean` was not edited.

## 2. What the relevant published theorems actually give

The following are the strongest relevant statements located in the local
sources, **not** a claim of an exhaustive up-to-date literature survey.

1. **Grebennikov–Sagdeev–Semchankau–Vasilevskii**,
   *On the sequence \(n!\bmod p\)*, Rev. Mat. Iberoam. (2024),
   `/corpus/src/2204.01153/2204.01153.tex`, Theorem 1, prove
   \[
     |A_pA_p|\ge p-O\bigl(p^{13/14}(\log p)^{4/7}\bigr).
   \]
   Since \(|A_pA_p|\le\binom{|A_p|+1}{2}\), this gives
   \(|A_p|\ge(\sqrt2-o(1))\sqrt p\). The theorem is about a product
   set. A set of positive density greater than \(1/2\) already has full
   product set, so near-completeness of \(A_pA_p\) does not determine
   \(|A_p|/p\).
2. **Garaev–Luca–Shparlinski**, *Character sums and congruences with
   \(n!\)*, `/corpus/src/math_0403422/math0403422.tex`, Theorems
   `Char-Indiv` and `Char-Aver`, prove, for an interval of \(N\) indices
   and nonprincipal \(\chi\),
   \[
     \left|\sum\chi(n!)\right|
        \ll N^{3/4}p^{1/8}(\log p)^{1/4},\qquad
     \sum_\chi\left|\sum\chi(n!)\right|^2\ll pN^{3/2}.
   \]
   For \(N=q\), the first implies equidistribution in each multiplicative
   coset of a subgroup of index \(k\) with an **absolute** error
   \(O(p^{7/8}(\log p)^{1/4})\); it is relatively useful for, for example,
   fixed \(k\), but not for singleton classes \(k=q\). The second gives
   \(C_2(p)=O(p^{3/2})\) for the actual collision count defined in §7,
   not the required \(C_2(p)\sim p/2\).
3. **Klurman–Munsch**, *Distribution of factorials modulo \(p\)*,
   J. Théor. Nombres Bordeaux (2017),
   `/corpus/src/1505.01198/factorialsfinal.tex`, state the unconditional
   average missing-residue lower bound
   \(\gg\log\log X/\log\log\log X\), and under GRH the average lower
   bound \(\gg X^{1/4}/\log X\). Their convention starts at \(2!\),
   which has the same image as ours for \(p\ge5\), since
   \((p-2)!\equiv1!\). Both bounds are sublinear. One must not
   naively identify the sum of root counts at different gaps with distinct
   missed residues: at \(p=23\), odd gaps \(3,5,\ldots,21\) have 8 roots
   in total whereas \(p-|A_p|=7\). Starts can repeat and start 0 is an
   additional boundary. This finite observation does not by itself refute
   the published **averaged** statements; §7 gives a proof of the
   unconditional scale with those issues explicitly removed, and states a
   safe conditional version.
4. **Stevens–de Zeeuw**, *An improved point-line incidence bound over
   arbitrary fields*, Theorem `cartszemtrot`,
   `/corpus/src/1609.06284/1609.06284.tex`, give for a Cartesian set
   \(U\times V\), \(|U|=a\le b=|V|\), and \(M\) lines, under
   \(ab^2\le M^3\) and \(aM\ll p^2\),
   \[
      I(U\times V,\mathcal L)\ll a^{3/4}b^{1/2}M^{3/4}+M.
   \]
   As derived in the pre-existing workspace file
   `Submission/IndependentIncidenceResultants.md`, this gives the stronger
   all-prime, but still sublinear, bound \(|A_p|\gg p^{8/15}\). For
   completeness: put \(B=A_p\), \(K=|B|\), \(S=B^{-1}\), and
   \(R(z)=\#\{(b,x)\in B\times S:b^2x+b=z\}\). Equality of two
   representations is an incidence on \(S\times S\) with line
   \(y=(b/c)^2x+(b-c)/c^2\); off the diagonal, each line occurs at most
   twice. If \(K^3\le c_0p^2\) for a sufficiently small absolute \(c_0>0\),
   the theorem gives
   \(\sum_zR(z)^2\ll K^{11/4}\), so by Cauchy
   \(\sum_{z\in B}R(z)\ll K^{15/8}\). The \(q-2\) triples of consecutive
   factorials give distinct pairs \((b,x)=(f_n,f_{n-1}^{-1})\), because
   \(bx=n\). Otherwise \(K\gg p^{2/3}\), which is stronger. This
   uses actual consecutive multipliers, not merely an arbitrary
   permutation. Neither bound is a positive-proportion estimate.
5. **Tóth** proved prime-modulus equidistribution of roots of a fixed
   irreducible quadratic with positive discriminant; **Duke–Friedlander–
   Iwaniec** treated negative discriminant. Ngo's *On roots of quadratic
   congruences*, `/corpus/src/2107.13301/`, explains these theorems and
   improves a related Weyl linear-form bound for integer moduli. Here the
   actual gap-two polynomial is \(X^2+3X+1\), discriminant 5, and for
   \(p>5\) its collision count is exactly \(1+(5/p)\), hence 0 or 2 and
   prime average 1. Equidistribution of its roots divided by \(p\) is a
   valid stronger fixed-gap statement; even all fixed gaps contribute
   \(o(p)\) collisions, so it does not settle the support.
6. **Moree**, *Asymptotically exact heuristics for (near) primitive roots II*,
   Japan J. Math. 29 (2003), `/corpus/src/math_0104148/math0104148.tex`,
   identifies divisibility of a residual index with splitting in a Kummer
   field, and, under GRH, gives the density for any **fixed exact** residual
   index. These are order/index results, not factorial-support results.
   The quantitative growing-cutoff use in §4 requires additional uniform
   estimates; it does not follow by interchanging a fixed-index limit and
   an infinite weighted sum.
7. The effective Chebotarev theorem used below is **Thorner–Zaman**,
   *A unified and improved Chebotarev density theorem*, Algebra & Number
   Theory 13 (2019), 1039–1068,
   `/corpus/src/1803.02823/CDT_unified.tex`, main theorem and zero-free
   theorem. The conditional version uses their quoted Lagarias–Odlyzko
   GRH estimate. The descent of a real simple zero of a Galois Dedekind
   zeta function to a quadratic subfield is Heilbronn–Stark; an explicit
   statement appears also in
   `/corpus/src/2012.14422/approximateartin-public-v3.tex`, the remark after
   the zero-free transfer theorem. The greatest-prime-factor input is
   Stewart's theorem,
   specified in §5.

## 3. Wilson, Gauss duplication, and a different collision statistic

Wilson gives for \(0\le n\le q\)
\[
 f_nf_{q-n}=(-1)^{n+1}.                                      \tag{3.1}
\]
Because \((m+j)\equiv(2j-1)/2\pmod p\), multiplying over \(j\) gives
\[
 f_n f_{m+n}=f_m\,4^{-n}f_{2n}\qquad(0\le n\le m).         \tag{3.2}
\]
Define the actual **derived ratio word**
\[
 R_n=\frac{f_nf_{m+n}}{f_{2n}}=f_m4^{-n}\quad(1\le n\le m),
 \qquad \omega_p=\operatorname{ord}_p(4),\qquad J_p=m/\omega_p.
\]
Fermat's theorem gives \(\omega_p\mid m\). Each of the \(\omega_p\)
values of \(R_n\) occurs exactly \(J_p\) times. Consequently its ordered
and unordered pair counts are the exact identities
\[
 E_R(p):=\sum_a\#\{n:R_n=a\}^2=mJ_p,\qquad
 C_{2,R}(p):=\sum_a\binom{\#\{n:R_n=a\}}2
              =\frac m2(J_p-1).                            \tag{3.3}
\]
These are not the collision counts of the singleton word \(f_n\).

For a useful comparison, replace \(f_i\), \(1\le i\le q\), by iid
uniform \(U_i\in\mathbb F_p^*\), retaining the same index pattern. If
\(n<s\), then \(U_n\) occurs exactly once and nowhere else in
\(U_nU_{m+n}U_{2s}=U_sU_{m+s}U_{2n}\); conditioning on all other
variables gives probability \(1/q\). Thus
\[
 \mathbb E E_R^*=m+\frac{m(m-1)}q,\qquad
 \mathbb E C_{2,R}^*=\frac{\binom m2}{q}\sim\frac p8.      \tag{3.4}
\]
For every \(p\equiv1\pmod8\), 2 is a square and the criterion in §4 gives
\(2\mid J_p\). Consequently \(C_{2,R}(p)/p\ge1/4-o(1)\), a fixed
separation from the **iid expectation in (3.4)** on a prime family of
natural density \(1/4\). The true factorial support could nevertheless
have the conjectured density; no marginal-support conclusion follows.

## 4. A quantitative average over primes

### 4.1. Exact Kummer fields and degrees

For \(d\ge1\), put
\[
 B_d=\mathbb Q(\zeta_{2d}),\quad
 L_d=B_d(2^{1/d}),\quad
 \kappa_d=[B_d:\mathbb Q],\quad e_d=[L_d:B_d],\quad n_d=\kappa_de_d.
\]
For primes \(p\nmid2d\),
\[
 \begin{aligned}
 d\mid J_p
 &\iff 2d\mid p-1\text{ and }2^{(p-1)/d}\equiv1\pmod p\\
 &\iff p\text{ splits completely in }L_d.                 \tag{4.1}
 \end{aligned}
\]
The first equivalence is \(\operatorname{ord}_p(4)\mid(p-1)/(2d)\);
for the second, \(p\equiv1\pmod{2d}\) makes \(2\) a \(d\)-th power
exactly when the displayed power is 1.

The exact degrees are
\[
 e_d=\begin{cases}d/2,&4\mid d,\\ d,&4\nmid d,\end{cases}
 \qquad
 \frac{\varphi(d)}{n_d}=\frac{w(d)}d,\quad
 w(d)=\begin{cases}1/2,&d\equiv2\pmod4,\\1,&\text{otherwise}.
 \end{cases}                                               \tag{4.2}
\]
Indeed, \(L_d/B_d\) is cyclic and, if its degree is \(e\), then
\(e\mid d\) and \((2^{1/d})^e=2^{1/(d/e)}\in B_d\). If \(d/e\ge3\),
\(\mathbb Q(2^{1/(d/e)})\) is non-Galois by Eisenstein and the existence
of nonreal conjugates; this is impossible inside an abelian extension of
\(\mathbb Q\). The only possible reduction is therefore by 2. It occurs
exactly when \(\sqrt2\in\mathbb Q(\zeta_{2d})\), equivalently
\(8\mid2d\); the quadratic conductor is 8. Formula (4.2) follows from
\(\kappa_d=\varphi(2d)\).

Since \(J=\sum_{d\mid J}\varphi(d)\), ordinary fixed-field Chebotarev
already gives, for every fixed \(D\),
\[
 \liminf_{X\to\infty}\mathbb E_X J_p
 \ge\sum_{d\le D}\frac{\varphi(d)}{n_d}
 =\frac78\log D+O(1).                                       \tag{4.3}
\]
The last equality uses \(w(d)=1\) except on the class 2 mod 4. Letting
\(D\to\infty\) proves divergence, but says nothing about how fast the
average grows. We now justify a growing \(D\).

### 4.2. Uniform unconditional Chebotarev

**Proposition.** Unconditionally,
\[
 \boxed{\displaystyle
 \liminf_{X\to\infty}\frac{\mathbb E_X J_p}{\log\log X}\ge\frac78,\qquad
 \liminf_{X\to\infty}\frac{\mathbb E_X(E_R(p)/p)}{\log\log X}\ge\frac7{16},\qquad
 \liminf_{X\to\infty}\frac{\mathbb E_X(C_{2,R}(p)/p)}{\log\log X}\ge\frac7{32}.}
                                                                  \tag{4.4}
\]

*Proof.* Fix \(0<\varepsilon<1\) and let
\(D=\lfloor(\log X)^{1-\varepsilon}\rfloor\). We claim uniformly for
\(1\le d\le D\) that
\[
 \frac{\#\{X<p\le2X:d\mid J_p\}}{\pi(2X)-\pi(X)}
       =\frac{1+o(1)}{n_d}.                                \tag{4.5}
\]
The case \(d=1\) is trivial. For \(d\ge2\), let
\(H_d=\operatorname{Gal}(L_d/B_d)\), a cyclic subgroup of
\(\operatorname{Gal}(L_d/\mathbb Q)\), and write
\[
 \mathcal Q_d=\max_{\chi\in\widehat{H_d}}N_{B_d/\mathbb Q}\mathfrak f_\chi,
 \qquad Q_d=|D_{B_d}|\mathcal Q_d\,\kappa_d^{\kappa_d}.
\]
We first show
\[
 \log Q_d\ll d\log^2(2d).                                  \tag{4.6}
\]
The cyclotomic discriminant satisfies \(\log|D_{B_d}|\le\kappa_d\log(2d)\).
For a character \(\chi\) of order \(t\), its cyclic quotient field is
\(M=B_d(\alpha^{e_d/t})\), \(\alpha=2^{1/d}\), and has degree \(t\)
over \(B_d\). Its generator satisfies \(X^t-a=0\), with
\(a=2\) if \(e_d=d\) and \(a=\sqrt2\) if \(e_d=d/2\). The relative
field discriminant divides the polynomial discriminant, so its norm is at
most \((2t)^{t\kappa_d}\). The conductor-discriminant formula contains
\(\varphi(t)\) faithful characters of this cyclic quotient, all with
exactly the same conductor as \(\chi\). Thus
\[
 \log N\mathfrak f_\chi
   \le\frac{t}{\varphi(t)}\kappa_d\log(2t)
   \ll\kappa_d\log^2(2d),
\]
using the standard bound \(t/\varphi(t)\ll\log\log(3t)\).
Together with \(\kappa_d\le2d\), this proves (4.6).

Apply Thorner–Zaman's main theorem with base \(B_d=L_d^{H_d}\) and the
identity conjugacy class. Its constants are absolute, the character value
at the identity is 1, and for \(x\ge Q_d^{C}\) it gives
\[
 \pi_{\rm split}(x;L_d)
 =\frac1{n_d}\bigl(\operatorname{Li}(x)-\operatorname{Li}(x^{\beta_d})\bigr)
 \left(1+O\left(e^{-c\log x/\log Q_d}
                 +e^{-c\sqrt{\log x/\kappa_d}}\right)\right), \tag{4.7}
\]
where the second \(\operatorname{Li}\)-term is omitted when no exceptional
zero exists. The range and both errors are uniform for \(d\le D\).

The exceptional term needs an explicit check. The zero-free theorem in the
same source says that a zero sufficiently close to 1, on the scale
\(1/\log Q_d\), is a **real simple zero of \(\zeta_{L_d}\)**. If a
possible \(\beta_d\) is not that close then
\(1-\beta_d\gg1/\log Q_d\). In the close case, Heilbronn–Stark descent
puts it in a subfield of degree at most 2. It cannot be \(\mathbb Q\),
since \(\zeta(s)\ne0\) on \((0,1)\), so it is quadratic. The splitting field \(L_d\)
ramifies only at primes dividing \(2d\); hence any such quadratic field has
fundamental discriminant \(|\Delta|\le8d\). The effective quadratic
zero bound gives, for example,
\((1-\beta_d)^{-1}\ll\sqrt d\log^2(2d)\); alternatively apply the
general Stark bound displayed in §7.1 to the quadratic field. In either case
\((1-\beta_d)\log X\to\infty\) uniformly for \(d\le D\). Thus the
exceptional term is negligible as well. Subtract (4.7) at \(2X\) and
\(X\), and use the prime number theorem, to obtain (4.5).

For primes in the interval, \(d<X\), so none of the primes \(p\mid2d\)
is involved. Combining (4.5), (4.2), and the totient identity yields
\[
 \mathbb E_XJ_p\ge(1-o(1))\sum_{d\le D}\frac{w(d)}d
 =\left(\frac78(1-\varepsilon)+o(1)\right)\log\log X.
\]
Let \(\varepsilon\downarrow0\). Equation (3.3) and
\(m/p=(1-1/p)/2\) give the other two bounds. □

As a check on the strength and scope of this statement, for each fixed
integer \(r\ge2\) the same uniform estimate gives
\[
 \mathbb E_XJ_p^r\ge\left(\frac{7}{8(r-1)}+o(1)\right)
                     D^{r-1},                               \tag{4.8}
\]
because \(J^r\ge\sum_{d\mid J}\varphi(d)d^{r-1}\). These divergent
means can be driven by relatively rare high-index primes; (4.4) does not
assert \(J_p\to\infty\) in prime density.

### 4.3. Conditional improvement and a fixed-index comparison

Assume GRH for the Dedekind zeta functions of the fields \(L_d\). Then
\[
 \boxed{\displaystyle
 \liminf_{X\to\infty}\frac{\mathbb E_X J_p}{\log X}\ge\frac7{32},\quad
 \liminf_{X\to\infty}\frac{\mathbb E_X(E_R(p)/p)}{\log X}\ge\frac7{64},\quad
 \liminf_{X\to\infty}\frac{\mathbb E_X(C_{2,R}(p)/p)}{\log X}\ge\frac7{128}.}
                                                                  \tag{4.9}
\]
To check the uniformity, take \(D=X^{1/4}/(\log X)^3\). The field is
Galois, ramified only at primes dividing \(2d\), and \(n_d\le2d^2\).
The standard local-different estimate gives
\[
 \log|D_{L_d}|\le n_d\{\log(2d)+\log n_d\}\ll n_d\log(2d).
\]
The Lagarias–Odlyzko GRH Chebotarev estimate quoted by Thorner–Zaman is
\[
 \pi_{\rm split}(x;L_d)
 =\frac1{n_d}\left(\operatorname{Li}(x)+
       O\bigl(\sqrt x\log(|D_{L_d}|x^{n_d})\bigr)\right)
\]
in its stated discriminant range. With this \(D\) the range is satisfied
and the error is uniformly \(o(\operatorname{Li}(X))\). Hence (4.5)
holds again, and \((7/8)\log D=(7/32+o(1))\log X\). This proves
(4.9); it is conditional and still concerns the ratio word.

For context, Moree's fixed-exact-index theorem under GRH applies to
\(J_p=r_4(p)/2\), where \(r_4(p)=[\mathbb F_p^*:\langle4\rangle]\).
For example, it gives density
\[
 \operatorname{dens}\{p:J_p=1\}
 =\sum_{k\ge1}\frac{\mu(k)}{n_k}
 =\frac32\prod_{\ell\ {\rm prime}}
       \left(1-\frac1{\ell(\ell-1)}\right)
 \approx0.560933758.                                         \tag{4.10}
\]
This does not contradict the divergent mean, and (4.10) is not an
unconditional assertion of an Artin-type exact-index density.

## 5. Explicit small-order primes, and why they do not disprove 478

Stewart, *On divisors of Lucas and Lehmer numbers*, Theorem 1 and (8),
`/corpus/src/1008.1274/1008.1274.tex`, proves for sufficiently large \(n\)
\[
 P(2^n-1)>n\exp\!\left(\frac{\log n}{104\log\log n}\right),
                                                                  \tag{5.1}
\]
where \(P\) is the greatest prime factor. Stewart notes that 104 can
be replaced by any fixed constant greater than \(14e^2\), with a suitable
threshold. Take \(n=\ell\) over odd
primes and \(p_\ell=P(2^\ell-1)\). Then
\(\operatorname{ord}_{p_\ell}(2)=\ell\): the order divides the prime
\(\ell\), and 2 is not 1 mod \(p_\ell\). Different \(\ell\) give
 different \(p_\ell\); also \(\operatorname{ord}_{p_\ell}(4)=\ell\).
Since \(p_\ell\le2^\ell\), for all sufficiently large \(\ell\),
\[
 \frac{\operatorname{ord}_{p_\ell}(2)}{p_\ell}
 <\exp\!\left[-\frac1{104}
        \frac{\log\log p_\ell}{\log\log\log p_\ell}\right]. \tag{5.2}
\]
For the last inequality use the monotonicity of \(t/\log t\) for
large \(t\) and \(\log\log p_\ell<\log\ell\). Consequently
\(J_{p_\ell}\to\infty\), so (3.3) has \(C_{2,R}(p_\ell)/p_\ell\to\infty\).
The family is explicit and unconditional, but no fixed power saving in
\(\operatorname{ord}_p(2)\) is claimed and, crucially, no inequality
relating this ratio energy to a fixed discrepancy of \(|A_p|/p\) has been
proved.

### A concrete algebraic non-transfer model

This construction makes the logical gap visible even if finitely many
multiplication formulas are retained. Fix any integer \(K\ge2\) and put
\[
 F_K=\mathbb Q(\zeta_3,\sqrt[3]{r}: r\le K\text{ prime}),
 \qquad T=\mathbb Q(\zeta_9).
\]
Over \(\mathbb Q(\zeta_3)\), \(F_K\) has elementary abelian 3-group
Galois group; complex conjugation fixes the positive real cube roots and
inverts that 3-group. Thus the abelianization of
\(\operatorname{Gal}(F_K/\mathbb Q)\) is \(C_2\), and
\(F_K\cap T=\mathbb Q(\zeta_3)\). The pair consisting of the identity
on \(F_K\) and \(\zeta_9\mapsto\zeta_9^4\) on \(T\) is a compatible,
central Frobenius element. Chebotarev gives a **positive-density** family
of primes with
\[
 p\equiv4\pmod9,\qquad 2,3,\ldots,K\text{ all cubes mod }p.  \tag{5.3}
\]
After discarding the finitely many \(p\le K\), for such a prime
\(v_3(q)=1\), and every
\(\operatorname{ord}_p(k)\), \(2\le k\le K\), is coprime to 3. Choose
\(s\) with
\[
 s\equiv0\pmod3,\qquad
 s\equiv1\pmod{4\operatorname{lcm}_{2\le k\le K}\operatorname{ord}_p(k)},
\]
and define the **synthetic**, not factorial, word \(x_n=f_n^s\). Then
all \(x_n\) are cubes, so its support is at most \(q/3\). At the same
time \(x_0=x_1=1\), \(x_q=-1\), \(x_m=f_m\) because \(f_m^4=1\), and
\[
 x_nx_{q-n}=(-1)^{n+1},\qquad
 x_nx_{m+n}=f_m4^{-n}x_{2n}.                                 \tag{5.4}
\]
The second identity retains the **actual** midpoint constant.

More generally, for \(2\le k\le K\), let
\(t_a=\lfloor ap/k\rfloor\), \(0\le a<k\). Multiplication of the
\(k\) arithmetic progressions yields, for \(0\le n\le\lfloor p/k\rfloor\),
\[
 \frac{\prod_{a=0}^{k-1} f_{t_a+n}}
      {(\prod_{a=0}^{k-1}f_{t_a})f_{kn}}=k^{-kn}.            \tag{5.5}
\]
The corresponding ratio of the synthetic \(x\)'s is **identically the
same**, since \(k^s=k\). Its normalization uses the product of synthetic
values; for \(k>2\) this normalization need not equal the actual one.
For (5.5), the remainders \(ap-kt_a\) permute \(0,\ldots,k-1\), so each
one-step numerator is \(k^{-k}f_{kn}/f_{k(n-1)}\).

This is not a factorial counterexample: the consecutive synthetic
multipliers are \(x_n/x_{n-1}=n^s\), all cubes, so they do not permute
\(\mathbb F_p^*\). The cubic character is identically 1 on the
synthetic word, contradicting the actual character equidistribution from
§2. Therefore extra arithmetic—at least the true multiplier order and the
singleton information missing in §7—is essential.

## 6. The Mersenne test is evidence, not an infinite family theorem

For the prime \(p=2^{31}-1=2147483647\), \(\operatorname{ord}_p(2)=31\),
\(m=1073741823\), \(\omega_p=31\), and \(J_p=34636833\). The pre-existing
`/workspace/mersenne_probe.cpp` (also copied to
`Submission/check_prime_averages_mersenne_478.cpp`), compiled and rerun
with 16 OpenMP threads and 256 blocks, gives
\[
\begin{array}{rcl}
 |A_p|&=&1357475164,\\
 |A_p|/p&=&0.632123632650880\ldots,\\
 1-e^{-1}&=&0.632120558828558\ldots,\\
 C_2(p)/p&=&0.499978245469\ldots,\\
 C_3(p)/p&=&0.166635366700\ldots.
\end{array}
\]
The support difference is about \(+3.0738223\cdot10^{-6}\). By contrast,
(3.3) gives exactly
\[
 C_{2,R}(p)=18595507567312368,\qquad C_{2,R}(p)/p\approx8659207.996.
\]
The program needs about 2 GiB of memory. Its first pass checks
\((p-1)!\equiv-1\). Its byte histogram could
in principle wrap, but the sum of the 256 histogram counts weighted by
multiplicity is exactly \(p-1\); every wrap would decrease that sum by
256, so no wrap occurred. Primality can independently be checked by
Lucas–Lehmer. This one prime dramatically illustrates why small order and
huge *ratio* energy cannot be promoted to a support deviation.

From `/workspace/leanproject`, the Mersenne run is reproducible with
`g++ -O3 -fopenmp Submission/check_prime_averages_mersenne_478.cpp -o /tmp/mersenne478`
followed by `OMP_NUM_THREADS=16 /tmp/mersenne478 256`. Additional finite
checks are reproducible by `python3 Submission/check_prime_averages_new478.py`
and `sage Submission/check_kummer_degrees_478.sage`: they verify the displayed
identities on small primes, several synthetic examples, the iid expectation
at small \(p\), and the Kummer degrees for \(d\le20\). These checks do not
replace the proofs or establish any limit.

## 7. Actual factorial support: a safe average and the exact gap

For \(a\in\mathbb F_p^*\) write
\[
 r_p(a)=\#\{1\le n\le q:f_n=a\},\quad
 C_j(p)=\sum_a\binom{r_p(a)}j,\quad D_p=q-|A_p|.
\]
Here \(D_p\) is the number of missed nonzero residues. Every fibre of size
\(r\ge1\) contributes \(r-1\) to \(D_p\), so
\[
 C_2(p)-C_3(p)\le D_p\le C_2(p).                           \tag{7.1}
\]
Also \(C_1=q\), and Bonferroni gives
\[
 \sum_{j=1}^{2k}(-1)^{j+1}C_j(p)\le |A_p|
 \le\sum_{j=1}^{2k-1}(-1)^{j+1}C_j(p).                      \tag{7.2}
\]
Thus the stronger, currently unproved input \(C_j(p)/p\to1/j!\) for
**each fixed** \(j\) along all primes would imply the desired support
limit by fixing \(k\) and then letting \(k\to\infty\). In particular
the Poisson values are \(C_2/p\to1/2\) and \(C_3/p\to1/6\). These
moment limits are sufficient, not necessary for the support limit.

A disproof would follow, for one fixed \(\delta>0\) and infinitely many
primes, from either
\[
 C_2(p)/p\le e^{-1}-\delta
 \quad\text{or}\quad
 (C_2(p)-C_3(p))/p\ge e^{-1}+\delta.                        \tag{7.3}
\]
Neither inequality is established here. In particular no ratio-word
identity above is substituted for either actual singleton count.

### 7.1. Corrected actual-support prime average

We record the following unconditional consequence of the prime ideal
 theorem and Stark's effective exceptional-zero bound:
\[
 \boxed{\displaystyle
 \liminf_{X\to\infty}
 \frac{\log\log\log X}{\log\log X}\,\mathbb E_X D_p\ge1.} \tag{7.4}
\]
This reproduces the scale of the published average in §2, with a dyadic
normalization and explicitly controlled starts; it is \(o(p)\) and does
not imply a positive support discrepancy.

*Proof.* Put
\[
 P_h(T)=\prod_{j=1}^h(T+j),\quad F_h(T)=P_h(T)-1,\quad
 \rho_h(p)=\#\{t\in\mathbb F_p:F_h(t)=0\}.
\]
Each \(F_h\) is irreducible over \(\mathbb Q\): for a factorization into
monic nonconstant \(G,H\in\mathbb Z[T]\), the equations
\(G(-j)H(-j)=-1\), \(1\le j\le h\), force \(G+H\) to vanish at \(h\)
points although its degree is less than \(h\). Distinct \(F_h,F_k\)
therefore have nonzero resultants. If \(h<k\le H\), a complex root
\(\alpha\) of \(F_h\) has \(|\alpha|\le h+1\), and
\[
 0<|\operatorname{Res}(F_h,F_k)|
 \le 2^H(2H+1)^{H^2/4}.                                   \tag{7.5}
\]
Choose \(H=\lfloor c\log\log X/\log\log\log X\rfloor\) for a fixed
\(0<c<1\). For all sufficiently large \(X\), each \(p\in(X,2X]\)
exceeds (7.5) and \(H!+1\). Thus the \(F_h\), \(2\le h\le H\), have
pairwise disjoint roots mod \(p\), and none has root 0. A root has its
least representative \(1\le t\le q-h\), since otherwise one factor of
\(P_h(t)\) is zero, and it gives \(f_t=f_{t+h}\). Distinct roots are
distinct nonfinal indices of fibres, so
\[
 D_p\ge\sum_{h=2}^H\rho_h(p).                              \tag{7.6}
\]

Let \(K_h=\mathbb Q(\alpha_h)\) for a root of \(F_h\). Its degree is
\(h\), and the root bound gives
\(\log|D_{K_h}|\le h(h-1)\log(2h+2)\). The effective prime ideal theorem
applied to \(K_h\), with the general Stark bound
\[
 (1-\beta_h)^{-1}\ll h^h\log|D_{K_h}|+|D_{K_h}|^{1/h},
\]
gives \(\mathbb E_X\rho_h(p)=1+o(1)\) uniformly for \(h\le H\).
Indeed the right-hand side in the zero bound is at most
\((\log X)^{c+o(1)}\), and all polynomial discriminants are \(<X\), so
there are no bad primes in the dyadic interval; higher-degree prime
ideals contribute negligibly. Sum (7.6), then let \(c\uparrow1\). □

Under GRH for the Dedekind zeta functions of these \(K_h\) and for
\(\mathbb Q\), the same root idea, with overlaps not discarded, gives
\[
 \mathbb E_XD_p\gg X^{1/4}/\log X.                         \tag{7.7}
\]
For verification of the range: for \(H<p\), subtract the boundary
losses \(p\mid h!-1\) and the common-root counts of \(F_h,F_k\).
The total losses over \(X<p\le2X\) are respectively
\(O(H^2\log(2H)/\log X)\) and
\(O(H^5\log(2H)/\log X)\), by (7.5) and the bound
\(\#(F_h=F_k=0)\le\min(h,k-h)\). The all-\(x\) GRH prime-ideal bound
of Grenié–Molteni, `/corpus/src/1709.07609/1709.07609.tex`, gives
\[
 \sum_{h=2}^H\sum_{X<p\le2X}\rho_h(p)
 =(H-1)(\pi(2X)-\pi(X))
 +O\!\left(\sqrt X\{H^3\log(2H)+H^2\log X\}
             +\frac{H^4\log(2H)}{\log X}\right).
\]
Taking \(H=cX^{1/4}/\log X\) with a sufficiently small fixed \(c>0\)
makes the main term dominate all errors. This proves (7.7), which is
conditional and far below a linear deficit. More details of these overlap
bounds are in the pre-existing `Submission/IndependentIncidenceResultants.md`.

### 7.2. The missing long-gap cancellation

The exact actual singleton pair count is
\[
 C_2(p)=\sum_{h=1}^{q-1}c_h(p),\qquad
 c_h(p)=\#\left\{1\le n\le q-h:
                 \prod_{j=1}^h(n+j)\equiv1\pmod p\right\}. \tag{7.8}
\]
The degree bound gives \(c_h(p)\le h\), so gaps \(h=o(\sqrt p)\)
contribute only \(o(p)\), regardless of how well their roots are
understood. The conjectural pair moment is equivalent to the signed
long-range estimate
\[
 \sum_{h=1}^{q-1}\left(c_h(p)-\frac{q-h}{q}\right)=o(p).      \tag{7.9}
\]
The centering sums to \((q-1)/2\). It is impossible to obtain (7.9) by
proving the sum of **absolute** per-gap errors is \(o(p)\): each \(c_h\)
is an integer, and for even \(q\),
\[
 \sum_{h=1}^{q-1}\left|c_h-\frac{q-h}{q}\right|
 \ge\sum_{h=1}^{q-1}\frac{\min(h,q-h)}q=\frac q4.           \tag{7.10}
\]
Genuine cancellation across growing gaps, or a different way of estimating
(7.2), is required. Equivalently, multiplicative character orthogonality
for the actual factorials gives the exact identity
\[
 C_2(p)=\frac1{2q}\sum_{\chi\ne\chi_0}
                \left|\sum_{n=1}^{q}\chi(f_n)\right|^2.     \tag{7.11}
\]
The published \(O(p^{3/2})\) bound from §2 is a factor \(p^{1/2}\) away
from the needed \(p/2+o(p)\).

Finally, even proving
\(\mathbb E_X(|A_p|/p-(1-e^{-1}))^2\to0\) would give convergence only
in **prime density**: it would not rule out an infinite exceptional prime
sequence, which is enough to disprove the universal limit. Conversely, a
nonzero limsup of this mean square would supply an infinite fixed-discrepancy
sequence. Neither conclusion is proved here.
