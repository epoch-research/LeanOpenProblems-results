# Erdős 478: arithmetic and geometric monodromy of interval products

## Status and main conclusions

The Erdős limit

\[
 \frac{|\{n!\bmod p:1\le n<p\}|}{p}\longrightarrow 1-\frac1e
\]

is **not proved or disproved** here. In particular, none of the limits below is an all-prime limit for the full factorial image. The results are unconditional, relying on standard Chebotarev, the prime number theorem in fixed arithmetic progressions, and the standard effective prime-ideal theorem and Stark exceptional-zero bound. They concern actual factorial collision polynomials at the **marked target 1**, as well as a separate, generic-target finite-field geometry. No literature-wide novelty claim is made.

The strongest actual-target results are:

1. Four explicit arithmetic progressions give a set `O` of prime gaps, of relative density `1/324` among the primes, for which the Galois group of `prod_(i=1)^d (X+i)-1` is **exactly `S_d`**. Two explicit progressions give a set `E` of prime half-gaps, of relative density `1/378` among the primes, for which the Galois group at the even gap `2m` is **exactly `C_2 wr S_m`**. The proof uses a mod-7/mod-49 certificate, an elementary small-support prime-degree group lemma, and, for the even case, a Frobenius-at-2 sign-vector argument.
2. For any finite collection of these gaps with distinct underlying prime degrees, the low-order mixed factorial moments of the *actual collision counts* over the rational primes equal those of independent `Poisson(1)` variables for odd gaps and `2 Poisson(1/2)` variables for even gaps. This does **not** assert independent splitting fields: the proof works even with arbitrary entanglement in their abelian quotients.
3. These mixed moments can be made uniform for explicitly growing, but extremely short, gap ranges. For example, on primes `X<p<=2X`, take
   \[
   H(X)=\Bigl\lfloor\exp\sqrt{\log\log\log X}\Bigr\rfloor.
   \]
   For a union of selected odd gaps `[H,2H]` and selected even gaps `[2H,4H]`, the total actual collision count has an unconditional prime-averaged central limit with variance-to-mean ratio `19/13`, not `1`. A randomly selected one of these gaps has limiting second binomial collision moment `19/26`, not the naive Poisson value `1/2`. These are gap-count statements, **not** the factorial-fibre moments in Erdős 478.
4. Separately, for a uniformly varying nonzero target `a`, good-reduction interval products have geometric monodromy `S_d` in odd degree and `C_2 wr S_(d/2)` in even degree. Uniform curve estimates give Poisson(1) and `2 Poisson(1/2)` laws in a slowly growing range. The marked target 1 cannot be substituted for this average; complete-splitting primes give an explicit obstruction.

The distinction in item 3 is essential. An even-gap collision generally has a reflected collision at another starting index and often in a *different* factorial fibre. Hence its overdispersion is compatible with Poisson marginal factorial multiplicities and does not disprove the desired support limit.

`Submission/Spec.lean` was not modified.

## 1. Definitions and the exact statements

Put `q=p-1`,

\[
 P_d(X)=\prod_{i=1}^d(X+i),\quad F_d(X)=P_d(X)-1,\quad
 \rho_d(a;p)=\#\{x\in\mathbb F_p:P_d(x)=a\}.
\]

For `1<=d<=p-2`, let

\[
 c_d(p)=\#\{1\le n\le p-1-d:n!\equiv(n+d)!\pmod p\};
\]

set `c_d(p)=0` when `d>=p-1`. For `d<p` and `a!=0`, each root of `P_d(X)=a` has least representative in `[0,p-d-1]`, since every other representative makes a factor zero. Thus

\[
 c_d(p)=\rho_d(1;p)-{\bf1}_{p\mid(d!-1)}\qquad(1\le d\le p-2). \tag{1}
\]

The endpoint correction includes the special case `d=1`, for which the only root is `0` and `c_1(p)=0`.

Define the following sets **of primes**:

\[
\begin{aligned}
\mathcal O={}&\{d\text{ prime}:d\equiv116\text{ or }815\pmod{931}\}\\
 &\quad\cup\{d\text{ prime}:d\equiv3841\text{ or }12917\pmod{16758}\},\\
\mathcal E={}&\{m\text{ prime}:m\equiv58\text{ or }873\pmod{931}\}.
\end{aligned}                                                     \tag{2}
\]

**Arithmetic Galois theorem.** For every `d in O`,

\[
 \operatorname{Gal}(F_d/\mathbb Q)=S_d.
\]

For every `m in E`,

\[
 \operatorname{Gal}(F_{2m}/\mathbb Q)=C_2\wr S_m
 =C_2^m\rtimes S_m,                                               \tag{3}
\]

in its natural action on `m` pairs of roots. All these prime degrees are greater than `1024`; for instance the first examples include odd gaps `2677,2909` and even gaps `2*2851,2*4597`.

The two congruences modulo `931` each occupy `1/756` of the primes. Since `phi(16758)=4536` and the additional two classes are disjoint from the first two, `O` has relative prime density

\[
 \frac2{756}+\frac2{4536}=\frac1{324}.
\]

Similarly `E` has relative prime density `2/756=1/378`. The possible underlying prime degrees in `O` are `116,815,117,814 (mod 931)` and those in `E` are `58,873 (mod 931)`; in particular these two sets of base primes are disjoint.

**Individual marked-target laws.** For fixed `d in O` and `0<=k<=d`, Chebotarev and (1) give

\[
 \lim_{X\to\infty}\frac{\#\{p\le X:c_d(p)=k\}}{\pi(X)}
 =\frac1{k!}\sum_{s=0}^{d-k}\frac{(-1)^s}{s!}.                    \tag{4}
\]

For fixed `m in E`, the limiting probability that `c_(2m)(p)=2k` is

\[
 \frac{1}{2^k k!}\sum_{s=0}^{m-k}\frac{(-1/2)^s}{s!}
 \qquad(0\le k\le m),                                             \tag{5}
\]

and the limiting probability of an odd count is zero. In particular

\[
 \begin{array}{c|cc}
  \text{gap}&\operatorname{avg}_p c_d(p)&
       \operatorname{avg}_p\binom{c_d(p)}2\\ \hline
  d\in\mathcal O&1&1/2\\
  d=2m,\ m\in\mathcal E&1&1
 \end{array}                                                       \tag{6}
\]

(`avg_p` denotes the ordinary prime-density limit, with the gap fixed first.) As the degree tends to infinity in its indicated family, (4) tends to `Poisson(1)` and (5) to `2 Poisson(1/2)`. Formula (6) already disproves an iid-Poisson model for **all individual gap collision counts**, but does not disprove Poisson factorial-fibre occupancy.

## 2. Mixed moments and an unconditional moving-window theorem

For `H>=1`, let

\[
 \begin{aligned}
 \mathcal O_H&=\{d\in\mathcal O:H\le d\le2H\},\qquad a_H=|\mathcal O_H|,\\
 \mathcal E_H&=\{m\in\mathcal E:H\le m\le2H\},\qquad b_H=|\mathcal E_H|,\\
 \mathcal G_H&=\mathcal O_H\cup\{2m:m\in\mathcal E_H\},\\
 T_H(p)&=\sum_{d\in\mathcal G_H}c_d(p),\qquad
 \mu_H=a_H+b_H,\qquad\nu_H=a_H+2b_H.
 \end{aligned}                                                     \tag{7}
\]

By the prime number theorem in the fixed progressions,

\[
 a_H\sim\frac{H}{324\log H},\quad
 b_H\sim\frac{H}{378\log H},\quad
 \mu_H\sim\frac{13H}{2268\log H},\quad
 \nu_H\sim\frac{19H}{2268\log H}.                                \tag{8}
\]

For every fixed `H` and `0<=j<=min(base degrees in (7))-2`, Chebotarev gives the **exact** limiting binomial moment

\[
 \boxed{\quad
 \lim_{X\to\infty}\frac1{\pi(X)}\sum_{p\le X}\binom{T_H(p)}j
 =[u^j]\exp\!\left(\mu_Hu+\frac{b_H}{2}u^2\right).
 \quad}                                                            \tag{9}
\]

If the set in (7) is empty, the statement is interpreted trivially. The right-hand side is the binomial moment of

\[
 \operatorname{Poisson}(a_H)+2\operatorname{Poisson}(b_H/2),        \tag{10}
\]

with independent summands. For example the limiting mean of `T_H` is `mu_H`, while its limiting variance is `nu_H`.

The order of limits in (9) can be improved. Write `pi_X=pi(2X)-pi(X)`.

**Uniform theorem.** Fix `J>=1` and let `H=H(X)->infinity` satisfy

\[
 H^J\log(2H)=o(\log\log X).                                      \tag{11}
\]

Then for every `0<=j<=J` and every fixed `A>0`,

\[
 \frac1{\pi_X}\sum_{X<p\le2X}\binom{T_H(p)}j
 =[u^j]\exp\!\left(\mu_Hu+\frac{b_H}{2}u^2\right)
  +O_{J,A}((\log X)^{-A}).                                        \tag{12}
\]

The threshold implicit in (12) can depend on the chosen function `H(X)`. In particular, `H=exp(sqrt(log log log X))` rounded down meets (11) for every fixed `J`. With this choice, as `X->infinity` and `p` is uniform among primes in `(X,2X]`,

\[
 \boxed{\quad
 \frac{T_H(p)-\mu_H}{\sqrt{\mu_H}}
 \ \Longrightarrow\ N\!\left(0,\frac{19}{13}\right).
 \quad}                                                            \tag{13}
\]

Also choose `d` uniformly from `G_H`, independently of `p`. Then `c_d(p)` converges in distribution to the mixture

\[
 \frac7{13}\operatorname{Poisson}(1)
 +\frac6{13}\bigl(2\operatorname{Poisson}(1/2)\bigr),              \tag{14}
\]

where the plus sign denotes a mixture, not a sum of random variables. Consequently

\[
 \frac1{\pi_X|\mathcal G_H|}
 \sum_{X<p\le2X}\sum_{d\in\mathcal G_H}\binom{c_d(p)}2
 \longrightarrow\frac{19}{26}.                                     \tag{15}
\]

Equations (13)--(15) really do use the target `1`. They are nevertheless much too short-range for the original problem: here `max G_H<=4H=o(sqrt(p))`, so the elementary degree bound alone gives `T_H(p)=O(H^2)=o(p)`.

## 3. The exact mod-7 and mod-49 certificate

All computations in this section are finite polynomial identities; `Submission/check_geometric_factorial_478.py` verifies them independently using only integer arithmetic. Put over `F_7`

\[
 A=X^7-X,\qquad B_r=\prod_{i=1}^r(X+i).
\]

For `d=7k+r`, `1<=r<=6`,

\[
 P_d=A^kB_r,\qquad P_d'=A^{k-1}(AB_r'-kB_r) \quad\text{in }\mathbb F_7[X]. \tag{16}
\]

Use the following monic irreducible cubics:

\[
\begin{array}{c|c|c|c}
 r&G_r&H_r&E_r(Z)\\\hline
 2&X^3+3X^2+4&X^3+6X^2+2X+3&5Z^2+5Z+2\\
 3&X^3+3X^2+6X+6&X^3+2X^2+2X+6&4Z^2+2Z+4\\
 4&X^3+X^2+X+2&X^3+3X+5&3Z^2+Z+1\\
 5&X^3+4X^2+1&X^3+4X+1&2Z^2+Z+2
\end{array}                                                        \tag{17}
\]

Let `t=M/49`, let `W(Z)=prod_(i=1)^49(Z+i)` in `(Z/49Z)[Z]/(G_r)` or `(Z/49Z)[Z]/(H_r)`, and write `d_0=7k_0+r`. The certificates are:

\[
\begin{array}{c|c|c|c|c|c|c}
 d_0&M&r&k_0& B_rA^{k_0}\bmod(G_r,H_r)&
 F_{d_0}(Z)/7\bmod G_r&F_{d_0}(Z)/7\bmod H_r\\\hline
 815&1862&3&116&(1,6)&E_3&-\\
 1047&1862&4&149&(1,6)&E_4&-\\
 3841&16758&5&548&(1,6)&E_5&-\\
 12917&16758&2&1845&(1,6)&E_2&-\\
 116&1862&4&16&(1,1)&E_4&E_4\\
 1746&1862&3&249&(1,1)&E_3&E_3
\end{array}                                                        \tag{18}
\]

In each row the following further identities hold, for either `f=G_r` or `H_r`:

\[
 \begin{aligned}
 AB_r'-k_0B_r&=rB_rG_rH_r &&\pmod7,\\
 A^t&=1 &&\text{in }\mathbb F_7[X]/(f),\\
 W^t&=1 &&\text{in }(\mathbb Z/49\mathbb Z)[Z]/(f).
 \end{aligned}                                                     \tag{19}
\]

In (18), `F/7=E` abbreviates the exact congruence `F(Z)=7E(Z) mod (49,f)`; the dash means that `F` is nonzero modulo that cubic and no division by 7 is asserted. Each `E_r` is nonzero of degree `<3`, hence a unit modulo either irreducible cubic. For example, for `(d_0,r)=(815,3)` and `f=G_3`,

\[
 \begin{aligned}
 W&=11Z^2+11Z+15,\quad W^{19}=1,\\
 \prod_{i=1}^{31}(Z+i)&=34Z^2+48Z+48,\\
 F_{815}(Z)&=28Z^2+14Z+28\pmod{(49,G_3)}.
 \end{aligned}                                                     \tag{20}
\]

These are identities with integer representatives modulo 49, not numerical asymptotics.

If `d=d_0+sM`, then `k=k_0+7ts`. By (19), the mod-7 values in (18) persist. Each block of 49 consecutive factors is `W` modulo 49, whatever its starting index, so the mod-49 values persist as well. In the first four rows

\[
 \gcd(\overline F_d,\overline F_d')=G_r;                           \tag{21}
\]

in the last two the gcd is `G_r H_r`. Indeed `F_d` is coprime to `AB_r`, the indicated cubics are distinct and irreducible, and `6-1=5` in `F_7`. Since each selected cubic occurs only once in `F_d'`, each of its roots is a **double** root of `F_d`, not of higher multiplicity; all remaining roots are simple.

The mod-49 value shows first-order 7-adic splitting. More explicitly, pass to a strict henselian unramified extension of `Q_7`, and let `z` be a lift of one selected residue root. Hensel factorization isolates a monic quadratic `h` with reduction `(X-zbar)^2`. The other factor is a unit at `z`, and (18) gives `v_7(h(z))=1`. After shifting by `z`, write `h(z+T)=T^2+bT+c`; then `7|b` and `v_7(c)=1`. Its discriminant has valuation 1. Every unit of the strict henselization is a square because its residue field is algebraically closed and `7` is odd, so every such quadratic splits over the same extension obtained by adjoining `sqrt(7)`. All simple roots already lie in the strict henselization. Hence inertia at 7 is exactly

* `2^3` on the roots in the first four rows;
* `2^6` on the roots in the last two rows.

In the even rows reflection `X -> -d-1-X` interchanges `G_r` and `H_r`. Therefore the `2^6` element induces **`2^3` on the `d/2` reflection pairs**. This last assertion is a statement about the induced pair permutation, not about its parity on the original `d` roots.

## 4. A small-support prime-degree lemma, and the odd theorem

First, every `F_d` is irreducible over `Q`. A nontrivial factorization into monic `G,H in Z[X]` would have `G(-i)H(-i)=-1` for `1<=i<=d`. Thus `G(-i)+H(-i)=0` at `d` distinct points, impossible for the nonzero polynomial `G+H` of degree `<d`.

We use the following elementary substitute for the usual Burnside/Jordan theorems.

**Lemma.** If `ell>4^5` is prime and a transitive group of degree `ell` contains an involution of type `2^3`, then the group is `S_ell`.

*Proof.* By orbit-stabilizer and Cauchy's theorem the group contains an `ell`-cycle; identify its action with translations on `F_ell`. Let `S={s_1,...,s_6}` be the support of the involution. Consider the `4^5+1` points

\[
 \bigl(\{h(s_2-s_1)/\ell\},\ldots,\{h(s_6-s_1)/\ell\}\bigr),
 \qquad 0\le h\le4^5,
\]

in `[0,1)^5` and divide the cube into `4^5` equal subcubes. Two lie in the same subcube. Their difference gives `1<=h<=4^5<ell` such that the six residues `h(s_i-s_1)` have integer representatives in `(-ell/4,ell/4)`. Their span `L` is strictly less than `ell/2`. Translation by `L` in this relabelling is a power of the original `ell`-cycle, and the translated support meets the original support in exactly its unique extreme point. If `t,t'` are the two involutions, `(tt')^2` is a single 3-cycle: `tt'` is a 3-cycle times four disjoint transpositions.

Let `N` be the normal closure of this 3-cycle. Its orbits are blocks for the transitive prime-degree group, so the nontrivial group `N` is transitive. A transitive group generated by 3-cycles is the full alternating group: the supports of its generators form a connected 3-uniform hypergraph, and starting with one 3-cycle, adjoining an intersecting 3-cycle extends `A(U)` to `A(U union support)`. For an intersection of size one, conjugating the new cycle by an element of `A(U)` and multiplying by its inverse first produces a 3-cycle with two points in `U` and one outside. Thus `N=A_ell`. The original involution is odd, so the whole group is `S_ell`. □

The first four rows of (18) apply to the four classes in `O`, after imposing odd parity. Every prime in these classes is `>1024`: the only smaller candidate in the first class is `815=5*163`, and the remaining representatives are either even or larger. Irreducibility gives transitivity, and the inertia element has type `2^3`, so the lemma proves the odd part of (3).

## 5. The even full wreath-product theorem

Let `m in E`, put `d=2m`, and set

\[
 U=2X+2m+1,\quad Q_m(Z)=\prod_{i=1}^m\bigl(Z-(2i-1)^2\bigr),\quad
 g_m(Z)=Q_m(Z)-4^m.
\]

Then

\[
 F_{2m}(X)=4^{-m}g_m(U^2).                                       \tag{22}
\]

Reflection pairs the two values of `U` over each root of `g_m`. Irreducibility of `F_(2m)` makes the induced group on these `m` pairs transitive; it is also the Galois group of `g_m`. The even rows of (18) give a `2^3` inertia element on the pairs. Each `m in E` is `>1024`: the smaller representatives `58`, `989=23*43`, and `873=9*97` are composite. The lemma therefore makes the pair group `S_m`.

It remains to show that all independent sign changes occur. Let `L` be the splitting field of `F_(2m)`, `K` that of `g_m`, and let `V=Gal(L/K)`, viewed as a subgroup of `F_2^m`. The projected `S_m` acts on `V` by permuting coordinates.

**A nonzero even sign vector from 2.** Since `m` is odd,

\[
 \overline F_{2m}(X)=(X^2+X)^m+1,\qquad
 \overline F_{2m}'(X)=(X^2+X)^{m-1} \quad\text{over }\mathbb F_2.
\]

The reduction is squarefree, so 2 is unramified in `L`. The reflection pairs reduce to `{x,x+1}` and are indexed by `y=x^2+x` with `y^m=1`. Put `r=ord_m(2)`. Frobenius to the `r`th power fixes every `y`, and on the pair over `y` it changes `x` by

\[
 \operatorname{Tr}_{\mathbb F_{2^r}/\mathbb F_2}(y).
\]

Thus this Frobenius power is a sign vector `v in V`. Its coordinate sum is zero: `sum_(y^m=1)y=0`, so the sum of the traces is zero. It is nonzero: the powers of a primitive `m`th root span `F_(2^r)` over `F_2`, and the trace is a nonzero linear functional. Since `m` is odd, `v` has both a 1 and a 0. Conjugating by a lift of a transposition of one 1-coordinate and one 0-coordinate, and adding, produces a vector `e_i+e_j`; conjugation by the full projected `S_m` gives all such vectors. Hence

\[
 V_0:=\{v\in\mathbb F_2^m:\sum_i v_i=0\}\subseteq V.             \tag{23}
\]

**An odd sign vector.** Let `A_m=(2m-1)!!`. For odd `m`, the product of the roots of `g_m` is

\[
 \Pi_m=A_m^2+4^m.                                                  \tag{24}
\]

For `m>=5`, `4^m<2A_m`, by checking `m=5` and observing that `A_m` grows by `2m+1>4` at each step. Thus `A_m^2<Pi_m<(A_m+1)^2`, so `Pi_m` is not a rational square. Also `7|A_m` and `7` does not divide `Pi_m`.

The unique quadratic subfield of the `S_m`-extension `K/Q` is ramified at 7, because the 7-inertia on the pairs is the odd permutation `2^3`. By contrast `Q(sqrt(Pi_m))` is unramified at 7. The nonsquare `sqrt(Pi_m)` is therefore not in `K`. But `L` contains it: it is the product of one chosen `U` over each of the `m` roots of `g_m`. Some element of `V` changes its sign, hence has odd coordinate sum. Together with (23) this gives `V=F_2^m`. Since the projection is all `S_m`, the full group is `C_2 wr S_m`, proving (3). The restriction `m>=5` is genuinely needed for this argument: `Pi_3=17^2`, and PARI computes the group of `F_6` to have order 24, not the wreath-product order 48.

## 6. Why the mixed moments factor without assuming field independence

For distinct base primes `n_i>=5`, let each `G_i` be either `S_(n_i)` (an odd gap) or `C_2 wr S_(n_i)` (an even gap). Let `G` be the Galois group of the compositum of the corresponding splitting fields. It is a subdirect product of the `G_i`. Put `D_i=[G_i,G_i]`. Explicitly,

\[
 D_i=\begin{cases}
 A_{n_i},&G_i=S_{n_i},\\
 \{v:\sum v=0\}\rtimes A_{n_i},&G_i=C_2\wr S_{n_i}.
 \end{cases}                                                       \tag{25}
\]

Each `D_i` is perfect. In the wreath case, commutators of the even sign vectors with 3-cycles in `A_n` generate all `e_i+e_j`. Its only nonabelian simple composition factor is `A_(n_i)`; the other composition factors are `C_2`. As the `n_i` are distinct, these nonabelian factors are pairwise nonisomorphic.

The subgroup `[G,G]` is a subdirect product of the `D_i`. It must be their full product. Indeed, inductively apply Goursat's lemma to the product of the earlier `D_i` and the next `D_i`. A common quotient is perfect, but has no possible nonabelian simple composition factor in common; it is therefore solvable and perfect, hence trivial. Consequently

\[
 \boxed{[G,G]=\prod_iD_i.}                                        \tag{26}
\]

This allows quadratic or other abelian entanglements between the fields; it does not assert that `G=prod G_i`.

For `j<=n-2`, `A_n` is transitive on ordered `j`-tuples of distinct letters. For `C_2 wr S_n`, its derived group in (25) has the same orbits as the full wreath product on ordered `j`-tuples of distinct roots when `j<=n-2`: the orbit is determined by which positions are reflection mates. There are at most `j` used blocks, leaving at least two unused blocks for parity adjustment of the block permutation, and at least one for parity adjustment of the sign vector. The number of orbits is

\[
 M_j=\sum_{t=0}^{\lfloor j/2\rfloor}
 \frac{j!}{2^t t!(j-2t)!}.                                         \tag{27}
\]

Thus, for any finite set of distinct base primes and orders `j_i<=n_i-2`, the prime average of the product of the falling factorials of the collision counts is exactly the product of `1` for each odd gap and `M_(j_i)` for each even gap. This follows from (26), the orbit-counting lemma, and Chebotarev. The endpoint correction in (1) affects only finitely many primes for each fixed gap. The exponential generating functions are

\[
 \sum_{j\ge0}\frac{u^j}{j!}=e^u,\qquad
 \sum_{j\ge0}\frac{M_j}{j!}u^j=e^{u+u^2/2}.
\]

Vandermonde's identity for binomial coefficients now gives (9). Formulae (4)--(5) follow directly from fixed-point counts in `S_d` and the signed permutation group.

### Uniformity in (12)

We record the uniformity argument to avoid hiding the growing-gap issue in Chebotarev. Fix `J`, and take at most `J` roots of polynomials `F_d` with `d<=4H`. A Galois orbit of such ordered tuples gives a number field `K` generated by the tuple, with degree

\[
 n=[K:\mathbb Q]\le(4H)^J.                                         \tag{28}
\]

Every complex root of `F_d` has absolute value at most `d+1`. If the tuple has `r<=J` coordinates, a grid argument gives a primitive integer element `theta=sum t_i alpha_i` with `0<=t_i<=n^2`: avoid the at most `n(n-1)/2` hyperplanes on which two embeddings of `K` give the same value. Its polynomial discriminant, and hence the field discriminant `D_K`, satisfy

\[
 \log|\operatorname{disc}(\theta)|,\ \log D_K
 \ll_J n^2\log(nH).                                                \tag{29}
\]

Under (11), `n log n` and `(log D_K)/n` are `o(log log X)` uniformly in the relevant fields. The standard effective prime-ideal theorem, applied to the trivial extension `K/K`, gives

\[
 \pi_K(x)=\operatorname{Li}(x)+
 O\!\left(\operatorname{Li}(x^\beta)+
 x\exp[-c\sqrt{\log x/n}]\right),                                 \tag{30}
\]

in the range `log x >> (log D_K)^2/n+n(log n)^2`; the first term is omitted if there is no exceptional zero. Stark's bound is

\[
 (1-\beta)^{-1}\ll n^n\log D_K+D_K^{1/n}.                         \tag{31}
\]

Equations (28)--(29) and (11) make the right side of (31) at most `(log X)^{o(1)}` and ensure the range of (30). Thus the error in (30), uniformly for the finitely many tuple fields, is `O_{J,A}(X/(log X)^A)` for every fixed `A`. Equations (30)--(31) are stated, with the exceptional-zero term, in `/corpus/src/1803.02823/CDT_unified.tex`, equations labelled `CDT` and `Stark`.

All polynomial and `theta` discriminants in question are `<X` for large `X`, by (11) and (29). Therefore no `p in (X,2X]` is a bad reduction or index prime. The number of fixed tuples in a given orbit is the number of degree-one primes of its tuple field over `p`; higher-degree prime ideals of norm at most `2X` contribute `O(n sqrt(X))`. There are only `O_J(H^J)` tuple patterns and boundedly many orbit types for each. Summing their uniform errors proves (12). Moreover `(4H)!<X`, so (1) has no endpoint correction in this window.

For (13), (12) makes every fixed centered moment equal, up to `o(1)`, to that of (10). Its `r`th cumulant is `a_H+2^{r-1}b_H`; all standardized cumulants of order `r>=3` vanish, while `nu_H/mu_H->19/13`. The normal distribution is moment-determinate. The same fixed-order moments and moment determinacy give the one-gap mixture (14); (15) also follows directly from (6), uniformly in the stated range.

## 7. Finite-field geometry for a varying target

This section varies `a in F_p^*`; it is **not** a proof of (4)--(15) and cannot be applied to `a=1` without further input. It does, however, give an independent global description of interval-product fibres.

There are nonzero integers `D_d` for odd `d>=3` and even `d>=4` such that

\[
 \log|D_d|\ll d^3\log(2d),                                       \tag{32}
\]

and, whenever `p>d` and `p` does not divide `D_d`, the geometric and arithmetic monodromy of `P_d(X)-T` over `F_p(T)` are respectively

\[
 S_d\quad(d\text{ odd}),\qquad C_2\wr S_{d/2}\quad(d\text{ even}). \tag{33}
\]

To see the critical-value structure over `R`, a critical point in the interval `(-k-1,-k)` has `X=-k-t`, `0<t<1`, and its absolute polynomial value is the maximum of

\[
 M_k(t)=t^{\overline{k}}(1-t)^{\overline{d-k}},\qquad
 \frac{M_{k+1}(t)}{M_k(t)}=\frac{k+t}{d-k-t},                     \tag{34}
\]

where `x^(overline r)=x(x+1)...(x+r-1)` is the rising factorial. These maxima strictly decrease toward the center, and reflection maps `k` to `d-k`. For odd `d` the two reflected critical values have opposite signs, so all `d-1` critical values are distinct. For even `d=2m` they are distinct except for the reflection pairs, plus a separate central critical value. In (22), the critical values of `Q_m` are therefore distinct and none equals `Q_m(0)`.

For odd `d`, take `Delta(T)=Res_X(P_d(X)-T,P_d'(X))` and `D_d=Res_T(Delta,Delta')`. For even `d=2m`, use `Delta(T)=Res_Z(Q_m(Z)-T,Q_m'(Z))` and multiply `Res_T(Delta,Delta')` by `Delta(Q_m(0))`. The preceding real argument makes these integers nonzero. A Sylvester determinant and coefficient-height estimate gives (32): the product coefficients have logarithmic height `O(d log d)`, `Delta` has height `O(d^2 log d)`, and the final resultant has logarithmic height `O(d^3 log d)`.

At a good prime, odd-degree finite inertia consists of transpositions. The cover is transitive, and its group is generated by finite inertia: the quotient by that inertia would be a tame cover of `P^1` ramified only at infinity, which is impossible by Riemann--Hurwitz unless trivial. Here tameness follows from `p>d`, since the group order divides `d!`. A connected transposition graph gives `S_d`. In the even case `Q_m` has `S_m` monodromy; the branch value `Q_m(0)` gives one sign flip, whose conjugates give `C_2^m`, hence the full wreath product. Because reflection is defined over `F_p`, the arithmetic group is contained in the same wreath product; in both cases it equals the geometric group.

From here on write `(x)_j=x(x-1)...(x-j+1)` for the falling factorial. Let `r_j(d)` be the number of monodromy orbits on ordered `j`-tuples of distinct roots, and put `N=(d)_j`. For `1<=j<=d`, the following uniform estimate holds at every good prime:

\[
 \left|\frac1{p-1}\sum_{a\ne0}(\rho_d(a;p))_j-r_j(d)\right|
 \ll \frac{(j+1)N}{\sqrt p}+\frac{(d+1)N}{p}.                   \tag{35}
\]

For odd `d`, `r_j(d)=1`. For even `d=2m` and `j<=m`, `r_j(d)=M_j` from (27). Proof of (35): the orbit covers are geometrically irreducible and defined over `F_p`. Their degrees sum to `N`. A finite branch permutation moves at most four of the original roots, so it moves at most `4j(d-1)_(j-1)` ordered tuples; there are at most `d` finite branches, and infinity contributes index at most `N`. Riemann--Hurwitz bounds the sum of their genera by `O((j+1)N)`. Weil's curve bound gives the first error; the finitely many removed or restored branch fibres, zero and infinity give the second. This argument counts components and branch points explicitly rather than assuming cancellation at a marked target.

Using the coarser genus bound `O(dN)` for all `0<=j<=d`, binomial inversion gives the full-law estimate

\[
 d_{\rm TV}\bigl(\mathcal L_{a\in\mathbb F_p^*}(\rho_d(a;p)),
                  \mathcal L(\operatorname{fix}(\sigma_d))\bigr)
 \ll \frac{d\,3^d}{\sqrt p},                                      \tag{36}
\]

where `sigma_d` is uniform in the group in (33). Indeed, the error in the `j`th binomial moment is `O(d binom(d,j)/sqrt(p))`, and `sum_j 2^j binom(d,j)=3^d`. The odd fixed-point law tends to `Poisson(1)`; the even law tends to `2 Poisson(1/2)`.

Two quantitative consequences are worth recording:

* For **every** sufficiently large prime `p`, all `d` in the indicated odd/even ranges up to `H=o((log p/log log p)^(1/3))` are good by (32). If `d=d(p)->infinity` in this range, (36) gives the two parity-dependent laws.
* For fixed `j>=2` and `0<alpha<1/(2j)`, (35) holds with an `o(1)` error simultaneously for `2j<=d<=p^alpha` for a density-one set of primes. Indeed, on `X<p<=2X` the bad primes divide a product of certificates with logarithm `O(H^4 log H)`, `H=(2X)^alpha`; their number is `O_alpha(X^(4alpha))`, which is `o(X/log X)` when `alpha<1/4`.

For example, if `H=p^alpha` with fixed `0<alpha<1/4`, or if `H->infinity` in the pointwise logarithmic range above, then

\[
 \frac1H\sum_{d=2}^{H}\frac1{p-1}
 \sum_{a\ne0}\binom{\rho_d(a;p)}2\longrightarrow\frac34            \tag{37}
\]

on the indicated density-one or all-prime range, respectively. The `3/4` is the average of `1/2` for odd degrees and `1` for even degrees. For a concrete warning about bad reduction, `p=29>d=5` but

\[
 P_5'(X)=5(X+7)^2(X-1)^2\pmod{29};
\]

so `p>d` alone does not justify Morse reduction.

## 8. The exact remaining obstacle

For the factorial fibre sizes `r_p(a)=#{1<=n<p:n!=a}`, let

\[
 C_j(p)=\sum_{a\in\mathbb F_p^*}\binom{r_p(a)}j.
\]

The full pair collision count is exactly

\[
 C_2(p)=\sum_{d=1}^{p-2}c_d(p),                                   \tag{38}
\]

and, for `j>=2`,

\[
 C_j(p)=\sum_{1\le h_1<\cdots<h_{j-1}\le p-2}
 \#\left\{1\le n\le p-1-h_{j-1}:
          P_{h_i}(n)=1\text{ for every }i\right\}.                \tag{39}
\]

A sufficient stronger statement for Erdős 478 is `C_j(p)/p->1/j!` for every fixed `j`, followed by Bonferroni. Even the first nontrivial estimate would require the marked long-gap sum in (38) to be `p/2+o(p)` for **each** large prime. The uniform theorem above only concerns selected gaps of size `o(sqrt(p))`, whose entire contribution is `o(p)` by `c_d<=d`. Its higher moments count collections of gap-collision edges, not the common-start configurations in (39). Prime averaging is not an all-prime assertion. Thus no passage from (12), (15), or (37) to the required factorial-fibre moments has been made.

There is also a sharp singleton warning for the generic-target law. For any fixed `H`, Chebotarev gives arbitrarily large primes splitting the compositum of the splitting fields of `F_2,...,F_H` completely. Taking such a prime larger than all relevant discriminants, all `|D_d|`, `H!`, and any prescribed bound gives

\[
 \rho_d(1;p)=c_d(p)=d\qquad(2\le d\le H),
\]

while (36) can make every corresponding **all-target** distribution as close as desired to its generic finite group law. This is a sublinear exceptional construction, not a counterexample to Erdős 478; it proves that even very strong target averages cannot by themselves isolate the marked value 1.

Reflection itself is also compatible with Poisson factorial-fibre marginals. For instance, in a synthetic model discard the `O(1)` boundary and fixed indices, pair the remaining indices by `n <-> p-1-n`, choose one value uniformly and independently per pair, and assign the reflected value using Wilson's reciprocal sign. For any target with `a^2 != 1,-1`, each pair contributes a Bernoulli variable of probability `2/(p-1)`, so its fibre multiplicity tends to `Poisson(1)`. This model is **not** the factorial sequence and does not satisfy its adjacent-multiplier recurrence; it merely confirms that the overdispersion of even gap counts is not a contradiction.

The missing unconditional input is therefore a uniform, marked-target estimate for the macroscopic common-root sums in (38)--(39), or another argument controlling factorial support directly. None of the results above assumes such an estimate.

## 9. Verification

* `python3 Submission/check_geometric_factorial_478.py` checks all six rows of the mod-7/mod-49 certificate, reflection, the exact `1/324` progression density, symmetric/wreath fixed-point moments for small groups, the `p=29,d=5` bad-reduction example, and actual factorial-row/endpoint identities at several primes. It prints `ALL FINITE CHECKS PASSED`.
* `sage Submission/check_geometric_factorial_478.sage` independently checks the full modular gcd at degrees `2677,2909,3841,20599,12917,5702,9194`; critical-value certificates for degrees `3` through `12`; pair-fibre factors; the actual small Galois orders `24` and `3840`; perfect wreath-derived groups in degrees 5 and 7; several characteristic-2 trace vectors; and small finite target averages. It prints `ALL SAGE FINITE CHECKS PASSED`.
* These checks verify finite identities and examples, not Chebotarev, the prime-ideal theorem, Weil's bound, or any limiting statement. The relevant proofs and external inputs are explicit above.
