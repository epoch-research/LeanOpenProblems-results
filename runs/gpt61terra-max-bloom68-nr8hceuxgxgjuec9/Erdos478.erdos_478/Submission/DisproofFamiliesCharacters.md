# Erdős 478: prime-family and character obstructions

**Outcome.** No unconditional infinite family with a fixed positive deviation
from `1 - 1/e` was found. The concrete infinite family below gives only a
constant number of missed values. The models are not factorial sequences.
`Submission/Spec.lean` has not been changed.

Write `m=p-1`, let

\[
D_p=m-|A_p|=\sum_{a\in\mathbb F_p^*}(r_a-1)_+,
\quad r_a=\#\{1\le n\le m:n!\equiv a\pmod p\}.
\]

Then `|A_p|/p = 1 - (D_p+1)/p`; the required upper-side disproof needs
`D_p >= (1/e + ε)p` along infinitely many primes, up to a harmless change in
`ε`. Every index `n` with a *later* occurrence of the same factorial is
nonfinal in its fiber, and `D_p` is exactly the number of these indices.

## 1. An explicit Dirichlet family

**Proposition.** Every prime `p > 89` with `p ≡ 1391 (mod 6440)` satisfies

\[
|A_p|\le p-8.
\tag{1}
\]

There are infinitely many such primes, by Dirichlet, since
`gcd(1391,6440)=1`.

**Proof.** For `d=2,3,4` put

\[
F_d(X)=\prod_{j=1}^d(X+j)-1.
\]

A root `n` in `[1,p-1-d]` gives the later collision `(n+d)! = n!`.
The residue class forces

\[
p\equiv7\pmod8,\quad p\equiv1\pmod5,\quad
p\equiv11\pmod{23},\quad p\equiv5\pmod7.
\]

Quadratic reciprocity gives `(2/p)=(5/p)=1` and
`(-23/p)=(-7/p)=-1`. Thus:

* `F_2=X²+3X+1` has exactly two roots (discriminant `5`).
* `F_3=(X+2)^3-(X+2)-1` has discriminant `-23` and exactly one root.
  For a separable cubic the quadratic character of its discriminant is the
  sign of Frobenius on its three roots, so nonsquare discriminant means
  factorization `1+2`.
* `F_4=(X²+5X+5)²-2` has exactly two roots: write `z²=2`. The two
  quadratics `X²+5X+5=±z` have discriminants `5±4z`, whose product is
  `-7`; one is a square and the other a nonsquare.

All five roots are distinct. Consecutive `F_d,F_{d+1}` cannot share a root:
`F_d(x)=F_{d+1}(x)=0` implies `x+d+1=1` and then `x+d=0`, contradicting
`F_d(x)=0`. If `F_2(x)=F_4(x)=0`, then both
`(x+1)(x+2)` and `(x+3)(x+4)` equal `1`; subtraction gives `x=-5/2`,
which would force `3/4=1`, impossible in odd characteristic.

There are no boundary roots: `F_2(0),F_3(0),F_4(0)` are `1,5,23`; and
if `n≥p-d`, one factor `n+j` is zero. Nor is `n=1` a root: the values
`F_2(1),F_3(1),F_4(1)` are `5,23,119`. Finally, if `t=(p-1)/2`, then
`F_2(t),F_3(t),F_4(t)` are `-1/4, 7/8, 89/16` in the field, so `t` is
not among the five roots for `p>89`.

The distinct index `1` is nonfinal by `1!=(p-2)!=1`. Since `p ≡ 3 (mod 4)`,
Wilson gives `(t!)²=1`; if `t!=1` it repeats at `p-2`, and if `t!=-1` it
repeats at `p-1`. Thus the five roots, `1`, and `t` are seven distinct
nonfinal indices. Hence `D_p≥7`, proving (1). □

## 2. Arbitrarily many fixed-gap collisions by Chebotarev

For every fixed `H≥2`, there is a positive-density set of primes for which

\[
|A_p|\le p-1-\frac{H(H+1)}2.                         \tag{2}
\]

Indeed `F_d` is irreducible in `Q[X]`: if monic positive-degree integer
factors `G,H` existed, then at the `d` points `-1,...,-d` we would have
`G(-j)H(-j)=-1`, hence `G(-j)+H(-j)=0`. But `deg(G+H)<d`, so `G+H=0`,
contradicting monicity. The product of `F_2,...,F_H` is therefore squarefree
in `Q[X]`. By Chebotarev, a positive-density set of primes splits its
splitting field completely; discard the finitely many primes dividing its
polynomial discriminant or some `F_d(0)F_d(1)`. The polynomials then have
`2+3+...+H` pairwise disjoint valid starting roots, all different from `1`.
Adding the Wilson starting index `1` gives exactly the displayed number of
certified nonfinal indices.

This is unconditional, but **H is fixed before p varies**. For arbitrary
`H<p`, the degree bound gives at most `sum_{d≤H} d=H(H+1)/2` short-gap
collision edges, so `H=o(sqrt(p))` cannot certify a linear deficit by this
method. A strong sufficient condition for disproof would be that infinitely
many primes admit `H ≥ c sqrt(p)` with `c>sqrt(2/e)` and that the product
`F_2...F_H` splits into distinct linear factors modulo p. Its distinct roots
would supply `H(H+1)/2 - O(1)` nonfinal indices. Fixed-field Chebotarev gives
no such relation between the prime and the growing extension; no theorem
establishing this condition is claimed.

For context, fixed `d` have average root count 1 over primes, by irreducibility
and the prime ideal theorem, rather than the maximal count `d`. Klurman--Munsch
study this fixed-gap/Chebotarev approach; their unconditional average omitted
bound is only logarithmic in `log p`.

## 3. Actual factorials have iid local character projections

The following is an elementary consequence of the shift-and-Weil method of
Garaev--Luca--Shparlinski. It helps rule out a disproof based on a fixed
multiplicative coset or finitely many forbidden local character patterns.

**Proposition.** Fix integers `d≥2` and `L≥1`. Uniformly over primes
`p≡1 (mod d)`, characters `χ` of exact order `d`, and symbols
`z_0,...,z_{L-1}∈μ_d`,

\[
\#\{1\le n\le p-L:\chi((n+j)!)=z_j\ (0\le j<L)\}
 =\frac{p-L}{d^L}+O_{d,L}(p^{7/8}).                   \tag{3}
\]

In particular the Legendre signs of consecutive factorials have every fixed
binary pattern with asymptotic frequency `2^{-L}`, uniformly over all
congruence families. This does not by itself determine the number of
*distinct* factorial residues. It does yield the sublinear bound

\[
|A_p\cap\chi^{-1}(z)|\ge (1/d-o(1))\sqrt p \quad(z\in\mu_d). \tag{3a}
\]

Indeed, (3) with `L=2` gives `(p-2)/d²+O(p^{7/8})` adjacent pairs whose
two factorials both lie in the chosen coset. They are distinct ordered
pairs of values because their ratios `n+1` are distinct and not 1. If the
coset contains `b` distinct factorial residues, there are at most `b(b-1)`
such pairs. For the quadratic character, each of the square and nonsquare
cosets therefore contributes at least `(1/2-o(1))sqrt(p)` distinct values.
This remains far from positive density.

**Proof.** First, if `χ` has order `d`, `1≤E<d`, and `P` is a nonzero
polynomial of fixed degree at most `D`, then uniformly

\[
\sum_{n=1}^{p-1}\chi^E(n!)\chi(P(n))\ll_{d,D}p^{7/8}.       \tag{4}
\]

Take `K=floor(p^{1/4})` and average shifts by `0≤s<K`. With the convention
that factorials at `n≥p` contribute zero, the shift error is `O(K²)`, and

\[
K S=\sum_{n=1}^{p-1}\chi^E(n!)\sum_{s<K}
\chi\!\left(P(n+s)\prod_{j=1}^{s}(n+j)^E\right)+O(K^2).
\]

Cauchy and completion to `F_p` reduce off-diagonal correlations `u<s` to
Weil sums of

\[
R_{s,u}(X)=\left(\prod_{j=u+1}^{s}(X+j)\right)^E
             \frac{P(X+s)}{P(X+u)},
\]

with `O(K+D)` possible excluded zeros. If `s-u>2D`, one of the distinct
linear factors has no zero in either shifted `P`, and occurs with
multiplicity `E` not divisible by `d`; hence `R_{s,u}` is not a `d`th power.
The Weil bound is `O((K+D)sqrt(p))`. The `O_D(K)` close pairs are bounded
trivially by `p`. Consequently

\[
|KS|^2\ll_D p\bigl(Kp+K^3\sqrt p+K^3\bigr),
\]

up to the harmless `O(K²)` shift error, and `K~p^{1/4}` gives (4).

Expand the indicator in (3) by character orthogonality. A term with
exponents `e_j∈{0,...,d-1}` equals
`χ^E(n!)χ(P(n))`, where `E=sum e_j (mod d)` and
`P(X)=prod_j prod_{a=1}^j (X+a)^{e_j}`. If `E≠0`, use (4). If `E=0` but the
vector is nonzero, let `j>0` be its largest nonzero coordinate. The factor
`X+j` occurs with exponent `e_j`, not divisible by `d`, so the usual Weil
bound gives `O_{d,L}(sqrt p)`. The all-zero term supplies `(p-L)/d^L`;
removing the `O(L)` endpoints in the other sums is harmless. □

## 4. Wilson + increment permutation + all global character sums still do not fix density

For every prime `p=4r+1`, `r≥2`, there exist nonzero residues
`a_0,...,a_m`, `m=4r`, such that

1. `a_0=a_1=1`, `a_m=-1`, and `a_n a_{m-n}=(-1)^{n+1}` for every `n`;
2. the `m` consecutive multipliers `a_n/a_{n-1}` permute `F_p^*`;
3. for every gap `h≥1`, at most one pair `a_n=a_{n+h}` occurs (hence the
   actual factorial bound `≤h` is satisfied);
4. `|{a_1,...,a_m}|=3m/4`;
5. simultaneously for every nonprincipal multiplicative character χ,

   \[
   \left|\sum_{n=1}^{m}\chi(a_n)\right|+
   \left|\sum_{a\in\{a_1,...,a_m\}}\chi(a)\right|
      \ll\sqrt{m\log m}.                               \tag{5}
   \]

Thus even nearly square-root cancellation for **all** global multiplicative
characters, both with and without multiplicity, does not combine with those
other properties to imply the Erdős constant. The model is not a factorial
sequence; the precise failure is explained below.

**Construction and proof.** Let `t=2r`, choose a primitive root `g`, and
work additively modulo `m`. Put `S_0=0`, `S_m=t`; take independent uniform
bits `ε_2,...,ε_t` and `ε_1=0`, and set

\[
S_{2k+1}=k+t\epsilon_{2k+1}\ (0\le k<r),\qquad
S_{2k}=t-k+t\epsilon_{2k}\ (1\le k\le r),
\]
\[
S_{m-n}=(n+1)t-S_n\quad(1\le n<t),\qquad a_n=g^{S_n}.
\]

The midpoint and endpoints satisfy the same relation, proving Wilson.
Modulo `t`, the first-half increments are the permutation
`0,t-1,2,t-3,4,...,t-2,1`. Reflection makes the second-half increments their
respective `+t` translates, so all `m` multipliers are distinct.

For each `1≤k<r`, quotient residues `k,-k (mod t)` are visited twice apiece.
Exactly one of these two quotient fibers has a repeated lift: if
`ε_{2k+1}=ε_{2k}` the collision is on the `k` side, otherwise on the `-k`
side. Its gap is `m-4k-1`. In quotient class 0 there is one additional
collision between indices `1` and `m-1`, at gap `m-2`, whereas the midpoint
class `r` has one visit. These gaps are distinct. Hence there are exactly
`r` doubletons and `2r` singletons, proving properties 3 and 4.

For property 5, let `ζ=χ(g)`. If `ζ^t=1` and `χ` is nonprincipal, summing
first-half quotient residues and their inverses gives the deterministic
bound `|sum_n χ(a_n)|=|1-ζ^{-r}|≤2`. If `ζ^t=-1`, the corresponding sum,
after the two fixed endpoints, is a sum of independent random signs times
complex numbers of modulus at most 2; its mean is bounded. Hoeffding and a
union bound over the at most `m-1` nonprincipal characters give the first
half of (5).

For the support, in each four-element orbit
`{k,k+t,t-k,m-k}` (`1≤k<r`) the unique missing value is uniform on the
orbit, independently of the other orbits. The pair `{r,r+t}` contributes
one further uniformly missing value and `{0,t}` is entirely present. For
nonprincipal `ζ`, the expectation of the Fourier sum over missing values is
`(-1-ζ^t+ζ^r+ζ^{r+t})/4`, of modulus at most 1. Hoeffding and a union bound
prove the second half of (5) simultaneously. □

**What fails.** Write `v_i=log_g(a_i/a_{i-1})`. For actual factorials,
`v_i=log_g i` and `v_{i+1}-v_i=log_g(1+1/i)` is injective on
`1≤i≤m-1`. In the model, all `m-2` adjacent increment differences away
from the midpoint are odd modulo `m`; only `m/2` odd values exist, so this
injectivity fails. Even more concretely, for about `r` first-half starts,
`S_{n+2}-S_n≡1 (mod t)`, hence one nonzero ratio at gap 2 occurs at least
`(r-1)/2` times. Actual factorials have at most 2 occurrences of *each*
gap-2 ratio by the quadratic polynomial `(X+1)(X+2)-c`. Thus (3) above
only matches the bounds for the target ratio 1, not for arbitrary targets.

## 5. Local character patterns can be matched if increment permutation is dropped

There is a complementary probabilistic model on the same prime family.
Choose `π_1,...,π_t` as a uniform permutation of `Z/tZ` subject to
`π_1=0, π_t=r`, set `S_n=π_n+t ε_n` with independent fair bits for
`2≤n≤t`, and reflect as above. Then:

* Wilson still holds, and `c_h≤h` for every collision gap: the first and
  second halves are each injective, so collisions cross their boundary,
  and at most `h` pairs of gap `h` cross it.
* Conditional on `π`, each generic orbit `{k,-k}` of quotient residues has
  expected support size 3 out of 4, and these orbit contributions are
  independent. The exceptional 0 and `r` classes contribute 3 values in
  total. Therefore `E |A|=3r`, `Var |A|=O(r)`, and `|A|/m→3/4` in probability.
* For each fixed `d,L`, all local order-`d` character patterns have
  asymptotic frequency `d^{-L}` in probability, as in (3). A fixed number
  of interior `π_n` are sampled without replacement from `t-2` residues, so
  their lifts differ from independent uniform `Z/mZ` variables by total
  variation `O_{d,L}(1/t)`; reflections preserve uniformity. Two windows
  have overlapping underlying first-half indices for only `O_L(m)` pairs
  of starts, giving variance `O_{d,L}(m)` for every pattern count. This
  holds simultaneously for any finite collection of such conditions.
* The global character bounds (5) also hold with high probability, by the
  same conditional Hoeffding argument as in §4.

This does **not** preserve the multiplier permutation. Indeed, among
`K=floor(t/16)` disjoint first-half adjacent pairs, conditional on the
previous `j-1` quotient differences being distinct, the next repeats one
with probability at least `(j-1)/(2t)`. There are at least `t-2s≥t/2`
available ordered pairs for each old difference after `s≤2j` residues are
used. Thus the probability of all `K` differences being distinct is at most
`exp(-K(K-1)/(4t))`. A repeated quotient difference forces repeated
multipliers once reflection supplies both lifts. This identifies the missing
ingredient rather than claiming a factorial counterexample.

## 6. A precise collision/product threshold

Put `C_j=sum_a binom(r_a,j)`. Pointwise in each fiber,

\[
C_2-C_3\le D_p\le C_2.                                  \tag{6}
\]

For example, infinitely many primes with `C_2 ≤ (1/e-ε)p` would disprove
on the high-image side; infinitely many with `C_2-C_3 ≥ (1/e+ε)p` would
disprove on the low-image side. Neither bound is established. The root
bound `c_h≤h` alone gives only `C_2=O(p^{3/2})` by a sliding-window Cauchy
argument, consistent with the second-moment bound of Garaev--Luca--Shparlinski.
The image-density limit does not itself assert Poisson moments.

Another strong sufficient condition is an infinite family with
`A_p A_p != F_p^*`: then `A_p` and `a/A_p` are disjoint for a missing
product `a`, giving `|A_p|≤(p-1)/2`. Grebennikov et al. prove
`|A_p A_p|≥p-O(p^{13/14}(log p)^{4/7})`, which does not decide whether even
one product can be missing for infinitely many p.

## References in /corpus

* Klurman--Munsch, *Distribution of factorials modulo p*,
  `/corpus/src/1505.01198/factorialsfinal.tex`, arXiv:1505.01198.
* Garaev--Luca--Shparlinski, *Character sums and congruences with n!*,
  `/corpus/src/math_0403422/math0403422.tex`, arXiv:math/0403422.
* Grebennikov--Sagdeev--Semchankau--Vasilevskii, *On the sequence n! mod p*,
  `/corpus/src/2204.01153/2204.01153.tex`, arXiv:2204.01153. Their proven
  lower bound for `|A_p|` is only `(sqrt(2)-o(1))sqrt(p)`.
* Trudgian, *There are no socialist primes less than 10^9*,
  `/corpus/src/1310.6403/SocialistPrimes.tex`, arXiv:1310.6403.
* Cobeli--Zaharescu, *Factorials mod p and the average of modular mappings*,
  `/corpus/src/2011.07582/OnFactorialsModp.tex`, arXiv:2011.07582.
