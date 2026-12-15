# Erdős 478: a density-one deficit from coprime-degree root fields

## Statements and scope

For an odd prime `p`, let

\[
 q=p-1,\qquad A_p=\{n!\bmod p:1\le n\le q\},\qquad D_p=q-|A_p|.
\]

`D_p` is both the number of missed *nonzero* residues and the number of indices with a later occurrence of the same factorial. It counts repeated occurrences, not necessarily distinct residue classes that repeat.

The following is a consequence of standard theorems of Burnside, effective prime-ideal/Chebotarev, and Stark, combined with the explicit factorial polynomials below. No novelty claim is made beyond the literature checked in `/corpus`.

**Unconditional density-one theorem.** Put

\[
 G(x)=\frac{\sqrt{\log\log x}}{(\log\log\log x)^{3/2}}
\]

for sufficiently large `x`. For every fixed `ε>0`, all but
`O_ε(π(X)/G(X))` primes `p≤X` satisfy

\[
 D_p\ge(1-\varepsilon)G(p).                                    \tag{1}
\]

In particular `D_p→∞` in prime density: for every fixed `M`, the primes with `D_p≤M` have density zero. This is an **almost-all-primes** result; it does not prove a growing deficit for each prime, a positive-density deficit, or the Erdős limit. The known unconditional *average* deficit has a lower bound on the faster scale `log log X/log log log X`; an average alone does not yield this density-one conclusion (see §2c of `Submission/IndependentIncidenceResultants.md`).

**GRH variant.** Assume GRH for the Dedekind zeta functions of `Q` and of the fields `K_ℓ`, `M_ℓ`, and `K_ℓK_m` defined below; GRH for all number fields suffices. Then

\[
 D_p\gg \frac{p^{1/6}}{(\log p)^{5/3}\log\log p}              \tag{2}
\]

for a density-one set of primes. This is conditional and sublinear; it is not an all-prime estimate.

## 1. Exact factorial-collision polynomials

Define

\[
 P_d(X)=\prod_{i=1}^{d}(X+i),\quad F_d(X)=P_d(X)-1,\quad
 \rho_d(p)=\#\{x\in\mathbb F_p:F_d(x)=0\}.
\]

When `d<p`, every root has its least representative in `[0,p-d-1]`, because any representative outside that interval makes a factor zero. A root `n≥1` is exactly the singleton equality `n!=(n+d)!`, and thus gives a nonfinal index in a factorial fibre.

Each `F_d` is irreducible over `Q`: if `F_d=GH` with monic nonconstant integer factors, then at each of `-1,...,-d` one has `GH=-1`, so `G+H=0` at all `d` points, impossible for the nonzero polynomial `G+H` of degree `<d`.

Distinct degrees give nonzero resultants. If `1≤d<e≤H`, a root `α` of `F_d` has `|α|≤d+1`, and

\[
 F_e(\alpha)=P_{e-d}(\alpha+d)-1.
\]

Hence

\[
 0<|R_{d,e}|:=|\operatorname{Res}(F_d,F_e)|
 \le 2^H(2H+1)^{H^2/4}.                                    \tag{3}
\]

If `p` exceeds (3) and `H!+1`, then the root sets of all `F_d`, `2≤d≤H`, are disjoint modulo `p`, and none includes `n=0`. Consequently, for every subset `S⊂{2,...,H}`,

\[
 D_p\ge\sum_{d\in S}\rho_d(p).                              \tag{4}
\]

This disjointness cannot simply be assumed at exceptional primes: `R_(3,5)=-101` and `18!≡21!≡23! (mod 101)`.

## 2. A positive-density family with doubly transitive Galois group

Let `𝓛` be the primes `ℓ≥5` satisfying

\[
 \ell\equiv3,11\pmod{14}
 \quad\text{or}\quad
 \ell\equiv13,17\pmod{30}.                                 \tag{5}
\]

By the prime number theorem in fixed arithmetic progressions,

\[
 m(H):=\#\{\ell\le H:\ell\in\mathcal L\}
 \sim \frac12\frac{H}{\log H}.                              \tag{6}
\]

Indeed the conditions select 24 of the 48 invertible classes modulo 210: the first selects proportion `1/3`, the second `1/4`, and they are independent modulo 7 and 15, so their union has density `1/2`.

**Lemma.** For every `ℓ∈𝓛`, the Galois group of `F_ℓ` over `Q` is 2-transitive on its `ℓ` roots.

*Proof.* Put `ℓ=2k+1`. Over `F_2`,

\[
 \overline{F_\ell}(x)=x^k(x+1)^{k+1}+1
   =(x^2+x)^k(x+1)+1.                                       \tag{7}
\]

It has no roots in `F_2`. Its derivative is `(x²+x)^k` if `k` is even, and `x^(k-1)(x+1)^(k+1)` if `k` is odd. Since neither 0 nor 1 is a root, (7) is squarefree.

The following explicitly irreducible polynomials divide (7) in the indicated cases:

| `ℓ` condition | divisor in `F₂[x]` |
|---|---|
| `ℓ≡3 (mod 14)` | `x³+x+1` |
| `ℓ≡11 (mod 14)` | `x³+x²+1` |
| `ℓ≡13 (mod 30)` | `x⁴+x³+1` |
| `ℓ≡17 (mod 30)` | `x⁴+x³+x²+x+1` |

For example, check the division at the least positive representative `ℓ=3,11,13,17`. If `a` is a root of the relevant degree-`r` divisor, then `a(a+1)≠0` in `F_(2^r)`, so its powers have period dividing `2^r-1`; (7) therefore depends on `ℓ` modulo `2(2^r-1)`. This proves the table for all stated residue classes. The divisors are proper for `ℓ≥5` in (5).

Thus Frobenius at 2 is fixed-point-free but is not an `ℓ`-cycle. Irreducibility makes the Galois action transitive of prime degree. Burnside's prime-degree theorem says a transitive group of prime degree is either 2-transitive or, up to conjugacy, a subgroup of `AGL(1,ℓ)`. In the latter group a fixed-point-free element is a nonzero translation, hence an `ℓ`-cycle. The observed Frobenius rules this out. □

## 3. Exact prime-averaged correlations

For fixed `d`, the average of `ρ_d(p)` over rational primes is 1. For `ℓ∈𝓛`, 2-transitivity gives the stronger relation

\[
 \operatorname{avg}_p\rho_\ell(p)(\rho_\ell(p)-1)=1.        \tag{8}
\]

For distinct prime degrees `ℓ,m`, irrespective of possible intersections of their splitting fields,

\[
 \operatorname{avg}_p\rho_\ell(p)\rho_m(p)=1.              \tag{9}
\]

Proof of (9): let the joint Galois group act on the two root sets, of coprime cardinalities `ℓ,m`. Every orbit in their product projects onto both root sets, so its size is divisible by both `ℓ` and `m`; it must therefore have size `ℓm`. Burnside's orbit-counting lemma plus Chebotarev gives (9). This proves pairwise root-count correlation, **not** independence of the splitting fields or arbitrary higher correlations.

For a fixed cutoff `H`, put `T_H(p)=Σ_(ℓ∈𝓛, ℓ≤H) ρ_ℓ(p)`. Equations (8)--(9) give, in the limiting prime average,

\[
 \mathbb E T_H=m(H),\qquad \operatorname{Var}(T_H)=m(H).    \tag{10}
\]

Even without the effective estimates below, (4), (6), (10), and Chebyshev already prove unconditionally that `D_p→∞` in prime density: first fix `H`, let `p→∞`, and then let `H→∞`.

There is also a shorter qualitative proof that does **not** need 2-transitivity. Use *all* prime degrees and define `S_H=Σ_(ℓ≤H) ρ_ℓ(p)/ℓ`, `μ_H=Σ_(ℓ≤H) 1/ℓ`. Distinct degrees have correlation (9), while `ρ_ℓ²≤ℓρ_ℓ` gives `Var(S_H)≤μ_H` in the limiting prime average. For all sufficiently large `p`, (4) gives `D_p≥S_H`. Hence for fixed `M` and `μ_H>M`,

\[
 \overline{\operatorname{dens}}\{p:D_p\le M\}
 \le\frac{\mu_H}{(\mu_H-M)^2}\longrightarrow0
\]

as `H→∞`, since `Σ_ℓ 1/ℓ` diverges. The 2-transitive subfamily is used only to obtain the faster quantitative rates.

## 4. Fields and discriminants needed to let `H` grow

For `ℓ∈𝓛`, let `α,β` be distinct roots of `F_ℓ`, and define

\[
 K_\ell=\mathbb Q(\alpha),\qquad M_\ell=\mathbb Q(\alpha,\beta).
\]

2-transitivity implies `[M_ℓ:Q]=ℓ(ℓ-1)`. For `ℓ≠m`, the degrees of `K_ℓ,K_m` are coprime, so `[K_ℓK_m:Q]=ℓm`. Let `Δ_ℓ=disc(F_ℓ)`. The root bound gives

\[
 \log|\Delta_\ell|\ll \ell^2\log(2\ell).                    \tag{11}
\]

Moreover, the discriminant of the order `Z[α,β]` in `M_ℓ` is `±Δ_ℓ^(2ℓ-3)`. To see this, `Q_α(Y)=F_ℓ(Y)/(Y-α)` is monic and irreducible over `Q(α)`; its discriminant is `Δ_ℓ/F_ℓ'(α)^2`, whose norm is `±Δ_ℓ^(ℓ-2)`. The tower discriminant formula contributes the further `Δ_ℓ^(ℓ-1)`. For `ℓ≠m`, the order `Z[α_ℓ,α_m]` has discriminant `±Δ_ℓ^m Δ_m^ℓ`.

Thus, for all these fields with `ℓ,m≤H`, with degree `n` and absolute field discriminant `D`,

\[
 n\le H^2,\qquad \log D\ll H^3\log(2H),\qquad
 \frac{\log D}{n}\ll H\log(2H).                             \tag{12}
\]

Away from primes dividing the displayed order discriminants, the number of degree-one prime ideals in `K_ℓ`, `M_ℓ`, and `K_ℓK_m` is respectively `ρ_ℓ`, `ρ_ℓ(ρ_ℓ-1)`, and `ρ_ℓρ_m`. Higher-degree prime ideals with norm at most `2X` contribute at most `O(n sqrt(X))`.

## 5. Uniform unconditional estimate and proof of (1)

Use the effective prime-ideal theorem in the trivial extension `L/L`: for a field of degree `n` and discriminant `D`, in its standard range

\[
 \pi_L(x)=\operatorname{Li}(x)+
 O\!\left(\operatorname{Li}(x^\beta)
       +x\exp[-c_0\sqrt{\log x/n}]\right),                  \tag{13}
\]

where the first term is omitted if there is no exceptional zero. The range may be taken as
`log x ≫ (log D)^2/n+n(log n)^2`. Stark's general bound is

\[
 (1-\beta)^{-1}\ll n^n\log D+D^{1/n}.                        \tag{14}
\]

Both (13) and (14) are stated in `/corpus/src/1803.02823/CDT_unified.tex`, equations `CDT` and `Stark`. No GRH or exclusion of quadratic subfields is used here.

Fix any `0<c<1` and set

\[
 H=\left\lfloor c\sqrt{\frac{\log\log X}{\log\log\log X}}\right\rfloor.
\]

By (12), (13)'s range holds uniformly for our fields. Furthermore

\[
 n\log n\le(c^2+o(1))\log\log X,\qquad
 (\log D)/n=o(\log\log X),
\]

so (14) gives `(1-β)^(-1) ≤ (log X)^(c²+o(1))`. Since `c<1`, the exceptional-zero contribution and the exponential error in (13) are both smaller than `X/(log X)^A` for every fixed `A`, uniformly in `ℓ,m≤H`.

The order discriminants, all relevant resultants, and `H!` are `exp(o(log X))`; hence no prime `X<p≤2X` divides them for sufficiently large `X`. It follows, uniformly for distinct selected `ℓ,m≤H`, that each of the three averages in (8)--(9) and `avg ρ_ℓ=1` equals its stated value plus `O_A((log X)^(-A))`. Therefore the dyadic average and variance of `T_H` are

\[
 \mathbb E_X T_H=m(H)+o(1),\qquad
 \operatorname{Var}_X(T_H)=m(H)+o(1).
\]

By (6), `m(H)∼c G(X)`, and (4) holds for **every** prime in the dyadic interval for large `X`. Chebyshev shows that, for fixed `η>0`, the fraction with `D_p<(1-η)m(H)` is `O_η(1/m(H))`. Choose `c<1` and `η>0` so that `c(1-η)>1-ε`, and sum dyadically. Since `G(p)∼G(X)` uniformly for `sqrt(X)≤p≤X`, this proves (1).

## 6. Conditional GRH variant

Under the stated GRH assumptions, the all-`x` uniform prime-ideal estimate is

\[
 \pi_L(x)=\operatorname{Li}(x)
 +O\!\left(\sqrt{x}(\log D+n\log x)\right).                 \tag{15}
\]

For instance, apply Corollary 1.2 of Grenié--Molteni (`/corpus/src/1709.07609/1709.07609.tex`) to the trivial extension `L/L`. This all-`x` form is important when the field discriminants grow with `X`.

Write `M=m(H)` for the number of selected degrees, and define the uniform error

\[
 E(X,H)=\frac{\log X}{\sqrt X}
       \bigl(H^3\log(2H)+H^2\log X\bigr)
       +\frac{H^4\log(2H)}{X}.                              \tag{16}
\]

For distinct selected degrees `ℓ,r≤H`, the dyadic averages of `ρ_ℓ`, `ρ_ℓ(ρ_ℓ-1)`, and `ρ_ℓρ_r` are their respective main terms `1` plus `O(E(X,H))`. Indeed, (12) and (15) bound the prime-ideal errors, and degree-`>1` ideals cost `O(n sqrt(X))`. For primes dividing the relevant polynomial/order discriminants, use the actual *set* of bad primes: for the two-root and cross fields it is contained in the prime divisors of `Δ_ℓ` and `Δ_ℓΔ_r`, respectively. By (11), there are `O(H² log(2H)/log X)` such primes in `(X,2X]`, and each costs at most `H²` in root or ideal count. This gives the last term of (16).

Since there are `M` selected degrees, rather than `H` of them, the uniform estimate yields

\[
 \mathbb E_X (T_H-M)^2=M+O(M^2E(X,H)).                      \tag{17}
\]

Now take

\[
 H=\left\lfloor\frac{X^{1/6}}{(\log X)^{2/3}\log\log X}\right\rfloor.
\]

Then `E(X,H)=o(1)` and `m(H)∼3X^(1/6)/((log X)^(5/3) log log X)`. The primes for which the disjoint-root implication (4) fails divide either some `ℓ!-1` or a pairwise resultant. By (3), their number in `(X,2X]` is

\[
 O\!\left(\frac{H^4\log(2H)}{\log X}\right)
 =o\bigl(\pi(2X)-\pi(X)\bigr).
\]

Together with (17), Chebyshev gives (2), first dyadically and then in prime density. Again, this does not prove any pointwise or linear deficit.

## 7. Checks and references

The binary divisibility and squarefreeness table, the 24/48 residue-class density, the order-discriminant identity in sample degrees, the resultant/root-disjointness implication, and small-prime root correlations are checked in `Submission/check_independent_478.py`. These checks do not replace the external theorems or the argument above.

* P. Müller, *Permutation groups of prime degree, a quick proof of Burnside's theorem*, `/corpus/src/math_0310200/math0310200.tex`.
* Thorner--Zaman, *A unified and improved Chebotarev density theorem*, `/corpus/src/1803.02823/CDT_unified.tex`, especially the displayed effective Chebotarev estimate and Stark bound in the introduction.
* Grenié--Molteni, *An explicit Chebotarev density theorem under GRH*, `/corpus/src/1709.07609/1709.07609.tex`, Corollary 1.2 for the all-`x` uniform prime-ideal estimate.
* Klurman--Munsch, *Distribution of factorials modulo p*, `/corpus/src/1505.01198/factorialsfinal.tex`, for prior prime-averaged factorial-root estimates.
* The incidence, individual-gap, and character-sum work is in `Submission/IndependentIncidenceResultants.md`.

`Submission/Spec.lean` was not modified.
