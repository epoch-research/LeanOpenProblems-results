# Erdős 478: numerical adjacency, simultaneous factorial multiplication, and the remaining gap

## Outcome and scope

**The support-density conjecture is not proved or disproved here.**  Let `p` be an odd prime, `q=p-1`,

\[
 f_n=n!\pmod p\quad(0\le n\le q),\qquad
 r(a)=\#\{1\le n\le q:f_n=a\},\qquad
 A=\{a\in\mathbb F_p^*:r(a)>0\},
\]
\[
 S=|A|,\qquad D=q-S.
\]

The assertion in `Submission/Spec.lean` is `S/p -> 1-e^(-1)` over **all** primes, equivalently `D/p -> e^(-1)`.  To disprove it one needs a fixed `epsilon>0` and unbounded primes on which `|S/p-(1-e^(-1))|>=epsilon`.  Neither a finite example nor an `o(p)` or `p^{o(1)}` absolute gap is such a disproof.  No Poisson moment assumption is made below.

The results in this report all use the actual numeric order `1,2,...,p-1`, the actual factorial residues, and their actual multiplicities.  They include:

* exact adjacency-class and consecutive-product character laws, explicit cubic Jacobi-sum constraints **on the actual support**, and elementary symmetric identities;
* a simultaneous multiplication theorem: on an infinite prime sequence, even a growing collection of exact factorial multiplication identities has superlinearly many matched pairs, almost all involving pairwise distinct actual factorial residues;
* a direct, non-Poisson Fourier criterion and an equivalent finite-field gcd criterion.  The unresolved task is a linear-scale estimate of the former signed high-frequency aggregate, or of the latter gcd degree.

These are proved below, but they do not estimate `D/p` at the requested scale.  No literature-wide novelty claim is made.  The 2024 source by Grebennikov, Sagdeev, Semchankau, and Vasilevskii, `/corpus/src/2204.01153/2204.01153.tex`, explicitly states the support asymptotic as a conjecture.  This check is not a claim of an exhaustive search of subsequent literature.  The admitted declarations in `Spec.lean` are not proofs.  **`Submission/Spec.lean` was not changed.**

## 1. True adjacency and exact support-class constraints

Wilson gives

\[
 f_n f_{q-n}=(-1)^{n+1}\quad(0\le n\le q).                 \tag{1}
\]

Thus the multiplicities from even indices in `0,...,q` are invariant under `a -> -a^(-1)`, those from odd indices are invariant under `a -> a^(-1)`, and the original multiplicities obey

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1}).                         \tag{2}
\]

The additional information used here is that the consecutive multiplier is the **specified numeric label**:

\[
 \frac{f_{n+1}}{f_n}=n+1\qquad(0\le n<q).                \tag{3}
\]

Since `f_0=f_1=1`, every endpoint of these `q` edges belongs to `A`.  The directed pairs `(f_n,f_(n+1))` are distinct: their quotient recovers `n+1`.

Let `d|q`, let `chi` have order `d`, write `omega=exp(2 pi i/d)`, and define the **actual support classes**

\[
 S_j=\#\{a\in A:\chi(a)=\omega^j\},\qquad j\in\mathbb Z/d\mathbb Z.
\]

For every `i`, exactly `q/d` of the numeric labels `n+1` have character value `omega^i`.  The injective edges therefore give the non-asymptotic inequalities

\[
 \boxed{\quad \frac qd\le \sum_{j\bmod d} S_jS_{j+i}
        \qquad(i\in\mathbb Z/d\mathbb Z).\quad}            \tag{4}
\]

For example, the quadratic case gives `S_0*S_1 >= q/4` and `S_0^2+S_1^2 >= q/2`.  Summing (4) over `i` gives `S^2>=q`.  These are constraints on support, not just occurrence counts; at their present strength they do not give `S=cp+o(p)` for any positive `c`.

### 1.1. Three-term incidence and the explicit cubic table

Assume `3|q`, and take `chi` of order 3 and `omega=exp(2 pi i/3)`.  Define

\[
 T(a,b,c)=\#\{0\le n\le q-2:(f_n,f_{n+1},f_{n+2})=(a,b,c)\}.
\]

This is a `0-1` tensor because `b/a=n+1` recovers `n`; its support satisfies

\[
 c=b+\frac{b^2}{a}.                                        \tag{5}
\]

Crucially, it has the **actual** multiplicity marginals

\[
 \sum_{b,c}T(a,b,c)=r(a)-\mathbf1_{a=-1},\quad
 \sum_{a,c}T(a,b,c)=r(b)-\mathbf1_{b=-1},\quad
 \sum_{a,b}T(a,b,c)=r(c)-\mathbf1_{c=1}.                  \tag{6}
\]

For `i,j mod 3`, let

\[
 N_{ij}=\#\{1\le t\le p-2:\chi(t)=\omega^i,
                                   \ \chi(t+1)=\omega^j\}.
\]

Writing `J=J(chi,chi)=sum_x chi(x)chi(1-x)` and `sigma(0)=2`, `sigma(1)=sigma(2)=-1`, exact character orthogonality gives

\[
 \boxed{\quad
 9N_{ij}=p-2-\sigma(i)-\sigma(j)-\sigma(i-j)
             +2\operatorname{Re}(J\omega^{-i-j}).\quad}    \tag{7}
\]

Indeed, the four one-nonprincipal-character sums and the two inverse-character sums each reduce to `-1`; the remaining two are `J` and its conjugate.  Here `chi(-1)=1` and the standard Jacobi-sum identity gives `|J|=sqrt(p)`.

The table yields further **direct support** restrictions.  For each pattern `(i,j)`, the three factorial classes are `(h,h+i,h+i+j)` for some `h`.  Projection of its triples to `(a,b)` or `(b,c)` is injective; projection to `(a,c)` has at most two preimages because `(n+1)(n+2)=c/a` is quadratic.  Consequently

\[
 \boxed{\quad N_{ij}\le\sum_{h\bmod3}\min\{
  S_hS_{h+i},\ S_{h+i}S_{h+i+j},\ 2S_hS_{h+i+j}\}.\quad}  \tag{8}
\]

Equations (7)–(8) use the numerical *consecutiveness* of the labels, not merely that they form a permutation.  In particular, each `N_ij=p/9+O(sqrt(p))`.  The resulting cardinality bounds remain at a square-root-type scale and do not determine `S/p`.

There are also exact constraints on the actual occurrence counts

\[
 R_j=\sum_{\chi(a)=\omega^j}r(a).
\]

Wilson gives `R_1=R_2`.  Moreover

\[
 \boxed{\quad
 \frac{2p+23-2\operatorname{Re}J}{27}
 \le R_0\le
 \frac{17p-13+4\operatorname{Re}J}{27},\qquad
 R_1=R_2=\frac{q-R_0}{2}.\quad}                            \tag{9}
\]

For the proof, (6) says the total number of class-0 coordinates among the `p-2` triples is `3(R_0-1)`.  In patterns `(1,1)` and `(2,2)` every triple has exactly one class-0 coordinate; in `(0,0)` it has at most three; in all other patterns at most two.  Insert (7) into these lower and upper counts.  These exact bounds are weaker asymptotically than the known cancellation for a fixed nonprincipal factorial character sum; they do not determine the number of *distinct* residues in each class.

## 2. Exact character laws for products of consecutive factorials

For `2<=d<p`, put

\[
 B_d(n)=\prod_{j=0}^{d-1}f_{n+j}
       =f_n^d\prod_{s=1}^{d-1}(n+s)^{d-s},
 \qquad 0\le n\le p-d.                                    \tag{10}
\]

If `chi^d=1`, the character of `B_d(n)` is exactly the character of the explicit polynomial on the right.  The omitted field positions are zeros of that polynomial.  For nonprincipal `chi`, the factor with exponent 1 shows that it is not an appropriate perfect power; the standard Weil bound gives, for fixed `d`,

\[
 \left|\sum_{n=0}^{p-d}\chi(B_d(n))\right|
 \le (d-2)\sqrt p.                                         \tag{11}
\]

These are global correlations of the actual ordered factorials.  In small orders they sharpen to exact histograms and symmetric-function identities:

* **Two.**  For the quadratic character `eta`,
  \[
   \eta(B_2(n))=\eta(n+1)\quad(0\le n<q),\qquad
   \prod_{n=0}^{q-1}(1-z\eta(B_2(n)))=(1-z^2)^{q/2}.       \tag{12}
  \]
  Thus the two product classes occur exactly `q/2` times each.

* **Three.**  If `3|q`, put `t=n+1`.  Then
  \[
   \chi(B_3(n))=\chi(t^2(t+1))=\chi((t+1)/t).
  \]
  As `t` ranges over `F_p^*` excluding `-1`, `(t+1)/t` ranges bijectively over `F_p^*` excluding `1`.  The counts of character values `1,omega,omega^2` are therefore `q/3-1,q/3,q/3`, and
  \[
   \prod_{n=0}^{q-2}(1-z\chi(B_3(n)))
       =\frac{(1-z^3)^{q/3}}{1-z}.                         \tag{13}
  \]
  Replacing `chi(x)` by `x^(q/3)` interprets (13) as an elementary-symmetric polynomial identity in `F_p[z]`.

* **Four.**  If `p=5 mod 8` and `chi` has order 4, the counts of `chi(B_4(n))=i^j`, `j=0,1,2,3`, on `0<=n<=p-4` are
  \[
    \frac{p-5}{4},\quad\frac{p-1}{4},\quad
    \frac{p-5}{4},\quad\frac{p-1}{4},                     \tag{14}
  \]
  irrespective of which of the two order-4 characters is used.  Their generating polynomial is
  \[
    (1-z^2)^{(p-5)/4}(1+z^2)^{(p-1)/4}.                   \tag{15}
  \]
  To prove this, put `t=n+2`, so `t` ranges over `F_p` excluding `0,+/-1`, and
  `chi(B_4(n))=chi((t-1)^3 t^2 (t+1))`.  The involution `t -> 1/t` changes this character value by `chi(-1)=-1`, so the first character sum is 0.  Its square sum is `sum_(t!=0,+/-1) eta(t^2-1)=-2`.  Fourier inversion on the four classes gives (14).

These formulas do not assert any Poisson law.  Product-class distributions and the tensor marginals in (6) constrain a joint incidence, while `S` depends on whether each individual value occurs at all; no linear-scale extraction of the latter from these formulas is established.

## 3. Simultaneous factorial multiplication with distinct actual values

### 3.1. Duplication and triplication

If `p=1 mod 3`, set `m=q/2`, `N=q/3`.  For `1<=n<=N`, direct multiplication of the actual successive factors gives

\[
 \frac{f_n f_{m+n}}{f_{2n}}=f_m4^{-n},\qquad
 \frac{f_n f_{N+n}f_{2N+n}}{f_{3n}}=f_Nf_{2N}27^{-n}.   \tag{16}
\]

Let

\[
 L=\operatorname{lcm}(\operatorname{ord}_p(4),
                         \operatorname{ord}_p(27)).          \tag{17}
\]

Both ratios in (16) agree at two indices `n,s` **if and only if** `n=s mod L`.  If `N=aL+b`, `0<=b<L`, the exact number of ordered matches, including `n=s`, is

\[
 P=La^2+2ab+b;\qquad T=P-N                                  \tag{18}
\]

is the number of off-diagonal matches.  If `L<=N/2`, Cauchy gives `T>=N^2/(2L)`.

The following theorem shows that these ratio equalities are not, by themselves, equalities of individual factorial values.  It also includes all fixed higher multiplication orders.

### 3.2. The general theorem

Fix `K>=2`, assume `M=lcm(1,...,K)` divides `q`, and set `N=q/K`.  For `2<=k<=K`, define the actual factorial ratio

\[
 R_k(n)=\frac{\prod_{a=0}^{k-1}f_{a q/k+n}}{f_{kn}}
       =C_k(k^k)^{-n},\qquad
 C_k=\prod_{a=0}^{k-1}f_{a q/k},\quad 1\le n\le N.        \tag{19}
\]

The equality follows one `n`-step at a time, since in `F_p`

\[
 \prod_{a=0}^{k-1}(a q/k+n)
 =k^{-k}\prod_{a=0}^{k-1}(kn-a)
 =k^{-k}\frac{f_{kn}}{f_{k(n-1)}}.
\]

Let `L_K` be the lcm of `ord_p(k^k)` for `2<=k<=K`.  The ratio vectors `(R_2(n),...,R_K(n))` and `(R_2(s),...,R_K(s))` agree if and only if `n=s mod L_K`; hence (18) applies with `L=L_K`.

Let `I_K` be the set of **distinct affine index functions**

\[
 \{n\mapsto kn:1\le k\le K\}\ \cup\
 \{n\mapsto n+a q/k:2\le k\le K,\ 1\le a<k\}.            \tag{20}
\]

All their values lie in `1,...,q` on `1<=n<=N`.  They are distinct as functions, but two functions may have the same value at a particular `n`.  The number of functions is

\[
 J_K=K+\sum_{k=2}^{K}\varphi(k)\le K^2.                   \tag{21}
\]

Set `H=floor(p^(1/3))`, and suppose `K H<p`.  Define

\[
 B_{p,K}=1+\left\lfloor\frac q{H+1}\right\rfloor
                +\frac{K H(H+1)}2.                         \tag{22}
\]

**Theorem.**  Among the ordered off-diagonal pairs `n,s<=N` with `n=s mod L_K`, at most

\[
 \boxed{\quad
 (3J_K^2-J_K)B_{p,K}\left\lceil\frac N{L_K}\right\rceil
      +J_K^2N\quad}                                        \tag{23}
\]

have a repeated value in the `2J_K`-element list
`(f_{u(n)}, f_{u(s)})` indexed by the functions `u` in `I_K`.  In particular, if `L_K<=N/2`, the fraction of such bad pairs is

\[
 O_K(p^{-1/3}+L_K/p).                                       \tag{24}
\]

**Proof.** First, any two distinct affine functions `u(n)=alpha*n+beta`, `v(n)=gamma*n+delta`, with positive slopes at most `K` and both index values in `0,...,q` throughout a common integer interval, satisfy

\[
 \#\{n:f_{u(n)}=f_{v(n)}\}\le B_{p,K}.                     \tag{25}
\]

Indeed, if two solutions differ by `h<=H`, division of the two factorial equalities gives

\[
 \prod_{j=1}^{\alpha h}(\alpha n+\beta+j)
 =\prod_{j=1}^{\gamma h}(\gamma n+\delta+j).               \tag{26}
\]

If the slopes differ, the two degrees differ.  If they agree, distinct offsets give a nonzero polynomial of degree `alpha*h-1`: its leading coefficient is `alpha^(alpha*h-1) * alpha*h * (beta-delta)`, nonzero modulo `p`.  In both cases the degree is at most `K h<p`.  Thus there are at most `K h` starts of a solution pair at gap `h`.  The gaps between successive solutions exceeding `H` number at most `floor(q/(H+1))`; summing the short-gap bounds and adding one first solution proves (25).

For (23), each within-`n` or within-`s` comparison has at most `B_(p,K)` bad indices, and each index has at most `ceil(N/L_K)` matched partners.  The `2 binom(J_K,2)` comparisons give `J_K(J_K-1)B_(p,K)ceil(N/L_K)`.  For a cross-comparison, write `s=n+hL_K`, `h!=0`.  There are at most `2 ceil(N/L_K)` possible `h`; all but at most one give distinct affine index functions, and the exceptional identical-functions case contributes at most `N`.  The `J_K^2` cross-comparisons give the rest of (23).  Finally `T>=N^2/(2L_K)` when `L_K<=N/2`, and `B_(p,K)=O_K(p^(2/3))`, giving (24).  All counts here concern actual factorial residues.  □

### 3.3. An infinite prime sequence, even with growing `K`

For a fixed `K`, choose `d` divisible by `M=lcm(1,...,K)`.  By Chebotarev, arbitrarily large primes split completely in the finite Galois extension

\[
 \mathbb Q(\zeta_d,2^{1/d},3^{1/d},\ldots,K^{1/d}).       \tag{27}
\]

For each such sufficiently large prime, `d|q` and every `k<=K` is a `d`-th power modulo `p`.  Hence `L_K|q/d`.  If `d>=2K`, the number `T` of off-diagonal matches satisfies

\[
 T\ge \frac{N^2}{2L_K}\ge\frac{dq}{2K^2}.                \tag{28}
\]

For fixed `K`, choosing `d -> infinity` and then primes arbitrarily large gives `T/p -> infinity`, while (24) says `1-o(1)` of the matched pairs have all `2J_K` factorial values pairwise distinct.  In particular, for `K=3` this holds for the six indices in (16), and (28) is `T>=dq/18`.

A diagonal choice allows `K -> infinity` as well: take each `d` a multiple of `M` with `d>=K^8`, and then choose a strictly increasing splitting prime `p>=K^24`.  From (23), using `J_K<=K^2`, the bad fraction is at most `48 K^6 p^(-1/3)+2K^5/d=o(1)`, while `T/p>=K^6/4`.  Thus these simultaneous coincidences remain abundant even when the number of multiplication identities and the number of pairwise distinct actual residues in a typical matched pair both grow.

This is an unconditional arithmetic theorem, using Chebotarev, **not** an infinite fixed-discrepancy statement about `S/p`.  A ratio equality between products of distinct residues is not an equality of those residues, and no estimate of the number of missing residues follows from (28).

## 4. Elementary symmetric functions and the exact missing estimate

For `X_n=f_n^2`, reflection makes the multiset `{X_1,...,X_q}` invariant under inversion.  Also

\[
 \prod_{n=1}^{q}X_n=(-1)^{q/2+1}=:c.
\]

Writing `e_j` for elementary symmetric functions, the actual factorial squares satisfy

\[
 e_{q-j}(X_1,\ldots,X_q)=c\,e_j(X_1,\ldots,X_q).          \tag{29}
\]

In particular, if `p=1 mod 4`, then `c=-1` and

\[
 e_{q/2}(f_1^2,\ldots,f_q^2)=0\pmod p.                    \tag{30}
\]

These exact congruences and (12)–(15) do not determine support.  A precise equivalent gcd target is as follows.  Put

\[
 Q(T)=\prod_{n=1}^{q}(T-f_n)\in\mathbb F_p[T].
\]

Every occupied multiplicity `r(a)` lies in `1,...,q`, hence is nonzero in `F_p`.  Therefore

\[
 \gcd(Q,Q')=\prod_{a\in A}(T-a)^{r(a)-1},\qquad
 \boxed{\ \deg\gcd(Q,Q')=D.\ }                              \tag{31}
\]

**The missing gcd estimate is** `deg gcd(Q,Q')=p/e+o(p)` over all primes.  The exact symmetric identities above do not give that degree at linear scale.

### 4.1. A direct Fourier version, without Poisson moments

Let the multiplicative characters of `F_p^*` be complex-valued and define the actual transforms

\[
 S_\chi=\sum_a r(a)\chi(a),\qquad H_\chi=\sum_{a\in A}\chi(a).
\]

Orthogonality gives

\[
 \boxed{\quad \sum_{\chi\ne1} S_\chi\overline{H_\chi}=qD,\qquad
 \sum_{\chi\ne1}|H_\chi|^2=SD.\quad}                       \tag{32}
\]

Thus the original conjecture is **equivalent**, with no moment hypothesis, to

\[
 \boxed{\quad
 \frac1{q^2}\sum_{\chi\ne1}S_\chi\overline{H_\chi}
       \longrightarrow e^{-1}\quad\text{over all primes}.\quad} \tag{33}
\]

The sum is real, but its individual terms need not have nonnegative real part.  For example, for the true factorials modulo 13 and the character with `chi(2)=exp(5 pi i/6)`, `Re(S_chi conjugate(H_chi))=1-sqrt(3)<0`.

A standard short-shift/Weil argument gives the uniform bound `max_(chi!=1)|S_chi| << p^(7/8)`.  Briefly, average shifts `0<=j<W` of the factorial sum; after Cauchy, the off-diagonal correlations reduce to character sums of consecutive-factor polynomials of degree `<=W`, giving a square bound `O(Wp+W^3 sqrt(p)+W^3)`.  Taking `W=floor(p^(1/4))` yields the claimed exponent.  Using (32), the contribution to (33) from **any** `K_0=o(p^(1/4))` nonprincipal characters is `o(1)`:

\[
 \left|\sum_{\chi\in\mathcal J}S_\chi\overline{H_\chi}\right|
 \ll p^{7/8}\sqrt{K_0SD}=o(p^2).
\]

Consequently, the fixed-order class calculations above directly control only a negligible part of (33); no indirect estimate of the remaining contribution was obtained.  The precise Fourier gap is to control the signed aggregate of the remaining, generally high-frequency characters against the **adaptive actual support** `H_chi`; entrywise cancellation or the character-class laws proved here do not supply this.  This is the same unresolved scalar as (31), not an assumed Poisson moment condition.

For comparison, if `C_j=sum_a binom(r(a),j)`, then `C_2-C_3<=D<=C_2`: for every occupied residue, `binom(r,2)-binom(r,3)<=r-1<=binom(r,2)`.  An infinite family with either `C_2<=(e^(-1)-epsilon)p` or `C_2-C_3>=(e^(-1)+epsilon)p` for a fixed `epsilon>0` would give a fixed-discrepancy disproof.  Neither condition has been proved here; the known all-prime estimate `C_2=O(p^(3/2))` is too weak for this purpose, and neither `C_j~p/j!` nor any other Poisson moment is assumed.

## 5. Verification and reproducibility

`Submission/check_structural_last478.py` constructs only the actual factorials `f_n` and checks the exact claims.  Run it with `python3 Submission/check_structural_last478.py` from `/workspace/leanproject`.  It checks all 301 primes `5<=p<2001`: Wilson/parity reflection, numeric labels, duplication and triplication, cubic and quartic histograms, (7)–(9), the support-class caps, phase counts, affine dispersion, and the general multiplication identities through `K=4,5` whenever `lcm(1,...,K)|p-1`.  It also checks the general theorem at `(p,K)=(3061,5),(11941,6),(15361,6)` and the polynomial/gcd and complex Fourier identities at `p<=101`.  In particular:

* At `p=193`, `L_3=48`, there are 32 ordered off-diagonal simultaneous matches, and 20 have 12 distinct factorial residues.  For `n=1,s=49`, the indices are
  `1,97,2,65,129,3,49,145,98,113,177,147` and the values are
  `1,137,2,181,168,6,115,148,109,112,29,175`; the common duplication and triplication ratios are `165` and `50`.
* At `p=601`, `K=4`, `N=150`, `L_4=25`, `J_4=9`; there are 750 ordered off-diagonal matched pairs, 354 with all 18 actual residues distinct.
* Direct support counts include `S=615,6348,63243,632283` at `p=1009,10007,100003,1000003` respectively.  These are finite diagnostics, **not** proof of a limiting density or its negation.

The script uses exact integer/finite-field arithmetic for all class, polynomial and phase checks; its separate complex Fourier check is numerical.  The final SHA-256 of the unchanged `Submission/Spec.lean` is `8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
