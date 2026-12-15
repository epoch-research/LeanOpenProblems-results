# Coupled digit paths, both carries, and an unambiguous-pushdown obstruction

## Status and main results

All logarithms are natural and all representations are **ordered**:
\[
 r_A(n)=\sum_{a=0}^n1_A(a)1_A(n-a),\qquad A(x)=|A\cap[0,x)|.
\]
This note does **not** construct a set with `r_A(n) ~ c log n`, and it does not disprove the existence of one. It gives an exact all-target carry reduction and the following additional obstructions to the proposed language/automaton approach. `Submission/Spec.lean` is not modified.

1. If `r_A(n) ~ c log n` for some `c > 0`, then for **every fixed base** `k >= 2`, the language of canonical base-`k` expansions of `A` is **not an unambiguous context-free language**. In particular no fixed deterministic or unambiguous pushdown automaton works, even with an unbounded stack, arbitrary non-product digit coupling, and either digit-reading direction. This is stronger than excluding a fixed DFA. The same proof excludes a proper binary grammar having one fixed positive number of parses per accepted word. More generally it rules out any regularly varying prefix law of rational index in `(0,1)`; an optional application of the six-exponentials theorem covers every real index in that interval. It does **not** exclude inherently ambiguous context-free languages, multiple stacks, or general countable-state transducers.
2. For every fixed high-digit depth `ell`, the exact Boolean membership matrix at the cut after `ell` digits has the **maximal possible row rank** `(k-1)k^(ell-1)` at all sufficiently large total lengths `m`. Hence any exact matrix-product/weighted-automaton realization, even with real or signed weights and position- and horizon-dependent transitions, needs at least that many states at the high-digit cut. The depth is fixed before `m` tends to infinity: no rate uniform in `ell = ell(m)` is claimed.
3. A mixed-radix coupled transducer has an exact pair-state transfer formula carrying both `0` and `1`, including arbitrary shared additive labels in its state. Its endpoint matrix must change the reflected overlap by a factor `1/2`, and an explicit finite minimum/maximum criterion is **equivalent** to the desired all-`n` law. The criterion is an exact reduction, not a proof that its inequalities are feasible.
4. There is an explicit, non-product **random digit path** with exactly the forced square-root prefix distribution, realized by a countable-state, growing-memory sampling transducer. This is a one-point distribution, not a Boolean set and not a representation estimate. A separate deterministic-pushdown example has the right `2^m sqrt(m)` length count in base 4 yet has actual endpoint holes. These examples show exactly what the mass repair does and does not accomplish.

The no-go theorems use only the necessary prefix mass, so they apply to all constructions in the specified automata classes, not merely to independent digit products or to the finite-field designs. Publication priority is not asserted.

## 1. Forced prefix profile and fixed-end digit independence

Assume in this section that
\[
 r_A(n)=(c+o(1))\log n,\qquad c>0.                                  \tag{1.1}
\]
With `F(t) = sum_{a in A} exp(-t a)`,
\[
 F(t)^2=\sum_{n\ge0}r_A(n)e^{-tn}
       \sim c t^{-1}\log(1/t).
\]
The Laplace Tauberian theorem, with `Gamma(3/2) = sqrt(pi)/2`, gives
\[
 \boxed{A(x)\sim 2\sqrt{c/\pi}\,\sqrt{x\log x}.}                   \tag{1.2}
\]
More generally, if
\[
 A(x)\sim Cx^\alpha L(x),\quad C>0,\quad 0<\alpha<1,                \tag{1.3}
\]
where `L` is positive and slowly varying, then for fixed `k`, `ell`, and `u` with `k^(ell-1) <= u < k^ell`, the fraction of the `m`-digit members of `A` whose first `ell` digits form the canonical word for `u` tends to
\[
 p_k(u,\ell)=
 \frac{k^{-\alpha\ell}\big((u+1)^\alpha-u^\alpha\big)}
      {1-k^{-\alpha}}.                                               \tag{1.4}
\]
Indeed the numerator is the number in
`[u k^(m-ell), (u+1) k^(m-ell))`, and the denominator is the number in `[k^(m-1), k^m)`; apply (1.3) at these fixed multiples of `k^m`. There is no assumption of uniform convergence when `ell` grows with `m`.

There is also a useful constraint on how a putative solution may couple its two ends. For every fixed modulus `q` and residue `a`,
\[
 |\{b<x:b\in A,\ b\equiv a\pmod q\}|
 \sim \frac{2}{q}\sqrt{c/\pi}\sqrt{x\log x}.                       \tag{1.5}
\]
A short proof is as follows. For a nontrivial `q`th root of unity `omega`,
\[
 \left(\sum_{b\in A}\omega^b e^{-tb}\right)^2
 =\sum_n r_A(n)\omega^n e^{-tn}=o\!\left(t^{-1}\log(1/t)\right).
\]
For the main term, summation by parts and bounded partial sums of `omega^n` give `sum log(n) omega^n exp(-tn) = O_omega(log(1/t))`. The error in (1.1), bounded in absolute value, is `o(t^-1 log(1/t))`. Fourier inversion and the nonnegative Tauberian theorem give (1.5). Applying it at both endpoints of a fixed macroscopic interval gives, for every fixed high-prefix word `w` and fixed `s >= 0`,
\[
 \Pr_m\{\text{prefix }w,\ a\equiv v\pmod{k^s}\}
 \longrightarrow \frac{p_k(u,\ell)}{k^s},                            \tag{1.6}
\]
where `Pr_m` is uniform on the `m`-digit members and `w` encodes `u`. Thus fixed high digits and fixed low residues are asymptotically independent. This does not preclude correlations at growing depths or correlations in **pairs and carry paths**; those are precisely the remaining possibilities.

## 2. Full-rank prefix memory theorem

### Exact statement

Assume the more general profile (1.3), with any real `0 < alpha < 1`. Fix a base `k >= 2` and a depth `ell >= 1`. Put
\[
 R=(k-1)k^{\ell-1},\qquad
 U_\ell=\{k^{\ell-1},\ldots,k^\ell-1\}.
\]
For each `m >= ell`, form the Boolean matrix `B_m` with rows indexed by `u in U_ell`, columns indexed by all `k`-ary words `v` of length `m-ell`, and
\[
 B_m(u,v)=1_A(\operatorname{val}_k(w_u v)),                         \tag{2.1}
\]
where `w_u` is the length-`ell` canonical word for `u`. Then
\[
 \boxed{\operatorname{rank}_{\mathbb R}B_m=R
 \quad\text{for every sufficiently large }m\text{, for each fixed }\ell.}
                                                                        \tag{2.2}
\]
The same rank holds over `C`. In particular, if the membership function has an exact factorization
\[
 B_m(u,v)=\sum_{h=1}^D L_h(u)R_h(v)                                  \tag{2.3}
\]
with arbitrary real or complex weights, then `D >= R` for all sufficiently large `m`. This applies to any finite weighted automaton or tensor-train/hidden-state representation with `D` states at that cut, even if its weights and the later transitions depend on `m`. A deterministic machine must in fact have different configurations for every pair of distinct length-`ell` canonical prefixes once its continuations are to be correct at all large lengths.

### Proof

Let `a_m = |A intersect [k^(m-1),k^m)|`. For `m >= ell + R`, let `H_m` be the `R` by `R` matrix whose entry `(u,j)` is the fraction of those `a_m` words beginning with `w_u` followed by `j` zeros, `1 <= j <= R`. It is `B_m` times the matrix selecting those suffix cylinders, divided by `a_m`. By (1.3),
\[
 H_m(u,j)\longrightarrow H(u,j):=
 \frac{k^{-\alpha\ell}}{1-k^{-\alpha}}
 \left((u+k^{-j})^\alpha-u^\alpha\right).                            \tag{2.4}
\]
We show that `det H != 0`. In fact, for any distinct positive `x_i` and distinct positive `t_j`,
\[
 \det\big[(x_i+t_j)^\alpha-x_i^\alpha\big]_{i,j=1}^R\ne0.           \tag{2.5}
\]
Suppose a linear combination of the rows vanishes at all `t_j`, and put
\[
 g(t)=\sum_{i=1}^R c_i\big((x_i+t)^\alpha-x_i^\alpha\big).
\]
Then `g(0)=0` and it has `R` additional distinct positive zeros. Rolle's theorem gives at least `R` positive zeros of
`g'(t) = alpha sum_i c_i (x_i+t)^(-beta)`, with `beta = 1-alpha > 0`.

The following elementary Chebyshev fact gives a contradiction: a linear combination of `s` functions `(x_i+t)^(-beta)` with not all coefficients zero, for distinct positive `x_i` and `beta>0`, has at most `s-1` distinct zeros on `(0,infinity)`. In particular these functions are linearly independent. Prove both statements together by induction on `s`. Divide a combination by `(x_s+t)^(-beta)` and differentiate. Apart from a positive common factor, its derivative is
\[
 \sum_{i<s} c_i(x_i-x_s)(x_i+t)^{-\beta-1}.
\]
If nonzero, the induction hypothesis gives at most `s-2` zeros; Rolle then bounds the original combination by `s-1`. If the derivative is identically zero, the induction hypothesis forces all `c_i=0` for `i<s`, and the quotient is a nonzero constant. This proves (2.5), hence `det H != 0`. Continuity of the determinant gives `det H_m != 0` eventually, and (2.2) follows. `m` may need to be very large depending on `ell`. ∎

There is also a finite error certificate. Let
`eta_m = max_{u,j}|H_m(u,j)-H(u,j)|`. If a proposed factorization has `D<R`, then `det H_m=0`, while all the entries of `H_m` and `H` lie in `[0,1]`. Expanding the determinant gives
\[
 \eta_m\ge \frac{|\det H|}{R\,R!}.                                  \tag{2.6}
\]
For example, at `k=2`, `ell=2`, `alpha=1/2`, the rows are `u=2,3`, the columns are `j=1,2`, and
\[
 \det H=-0.0002899620257000192687\ldots\ne0.
\]
The sign for this and several larger examples is certified by exact rational square/cube-root intervals in the accompanying script; the proof of (2.2) does not rely on numerical determinants.

The memory lower bound concerns the *most-significant-digit* cut. If a low-first adder is used, the corresponding cut is after `m-ell` low digits; for fixed `ell` it still has at least `R` states eventually, but this alone yields no specific growth rate as a function of that low-first depth.

## 3. No fixed unambiguous context-free digit language

### Theorem

Let `k >= 2` be fixed. If the canonical base-`k` language of `A` is unambiguous context-free, then it is impossible that
\[
 A(x)\sim Cx^{a/b}L(x)\qquad(x\to\infty),                           \tag{3.1}
\]
where `C>0`, `0<a<b`, `gcd(a,b)=1`, and `L` is positive and slowly varying. Consequently (1.1) is impossible for every such language in every fixed base. This includes every deterministic pushdown language. Reversing productions mirrors parse trees and preserves unambiguity, so it also covers a pushdown automaton reading the digits least-significant first.

The proof needs the *whole family of prefix generating functions*, not merely their total length generating function. In fact the length count `const * 2^m sqrt(m)` is compatible with an unambiguous context-free language; Section 6 gives one.

### A common-field lemma for all prefixes

Remove the optional word representing zero and take a useful unambiguous grammar in binary Chomsky normal form: each production is `X_i -> X_j X_l` or `X_i -> d`, with no empty production. The usual normal-form transformations can be made unambiguity-preserving: remove useless variables, record the unique useful nullable and unit derivations, use fresh variables for terminals in long rules, and binarize each rule with fresh variables. Equivalently, the following argument applies directly to any such grammar.

Let `F_i(z)` count parse trees rooted at `X_i` by terminal length, and let `F=F_S` be the start function. There are only finitely many variables, and
\[
 F_i(z)=t_i z+\sum_{X_i\to X_jX_l}F_j(z)F_l(z).                     \tag{3.2}
\]
The Jacobian of this system with respect to the `F_i` is the identity at `z=0`; the algebraic implicit-function theorem makes every `F_i` algebraic over `Q(z)`. Put
\[
 K=\mathbb Q(z,F_1,\ldots,F_s),\qquad D=[K:\mathbb Q(z)]<\infty.     \tag{3.3}
\]
Every useful nonterminal's parse trees can be embedded in start parse trees with a fixed surrounding terminal context; hence its radius of convergence is at least that of `F`.

For a fixed terminal word `w`, write `d_i(w)` for the number of its parse trees from `X_i`, and define the **prefix remainder series**
\[
 G_{i,w}(z)=\sum_v d_i(wv)z^{|v|}.
\]
For `w` nonempty, splitting a binary parse according to whether its left child has emitted all of `w` gives the exact recurrence
\[
 \begin{aligned}
 G_{i,w}={}&1_{|w|=1}\#\{X_i\to w\}\\
 &+\sum_{X_i\to X_jX_l}\left(
 G_{j,w}F_l+
 \sum_{\substack{w=uv\\1\le |u|<|w|}}d_j(u)G_{l,v}\right).
 \end{aligned}                                                       \tag{3.4}
\]
For a given `w`, these equations are linear in the unknowns `G_{i,w}`. Their coefficient matrix is `I-B(z)`, with
`B_ij(z) = sum_{X_i -> X_j X_l} F_l(z)`, and `B(0)=0`; it is therefore invertible in `K`. Induction on `|w|`, starting from `G_{i,empty}=F_i`, proves that **every** `G_{i,w}` belongs to the same field `K`. Since the start grammar is unambiguous,
\[
 F_w(z):=\sum_{\substack{x\in\mathcal L\\x\text{ starts with }w}}z^{|x|}
 =z^{|w|}G_{S,w}(z)\in K.                                          \tag{3.5}
\]
This is the important uniformity: the prefix word may be arbitrarily long, but no new algebraic function field is introduced.

Now let `rho>0` be algebraic, and take the real branch of this finite function-field extension as `z` approaches `rho` from below. The finite limits of elements of `K` form a single number field `E` satisfying
\[
 \mathbb Q(\rho)\subseteq E,\qquad [E:\mathbb Q(\rho)]\le D.         \tag{3.6}
\]
To see this, algebraic functions have local Puiseux expansions, so every element that is bounded on the real branch has a finite limit. Finite limits are closed under field operations and inversion of nonzero limits. If `D+1` of them were linearly independent over `Q(rho)`, their representing functions would be linearly dependent over `Q(z)`. Normalize a dependence by the smallest order of vanishing at the minimal polynomial of `rho`, then take the limit. At least one coefficient has a nonzero value at `rho`, contradicting independence. This also verifies the degree bound in (3.6).

### Application to the square-root profile, and general rational powers

Under (3.1), the `m`-digit counts satisfy
\[
 [z^m]F(z)\sim C(1-k^{-\alpha})k^{\alpha m}L(k^m),
 \qquad \alpha=a/b,
\]
so the radius of convergence is the positive algebraic number
`rho = k^(-alpha)`. Since `F` is algebraic and has nonnegative coefficients, Pringsheim's theorem makes `rho` a singularity. Some fixed derivative `F^(h)(z)` must tend to `+infinity` as `z` approaches `rho` from below: otherwise its Puiseux expansion would have no pole or nonintegral singular exponent and would be analytic there. For the actual Erdős-66 profile `L(x)=sqrt(log x)`, one can take `h=0`.

The field `K` is closed under differentiation: for an algebraic generator, differentiate its separable minimal polynomial. For every fixed prefix `w`, the ratio
\[
 \frac{F_w^{(h)}(z)}{F^{(h)}(z)}                                    \tag{3.7}
\]
belongs to `K` and lies in `[0,1]` for `0<z<rho`. It is a weighted average of the length-`m` prefix fractions, with nonnegative weights `(m)_h [z^m]F z^(m-h)`. Because the denominator tends to infinity, (1.4) implies that (3.7) tends to `p_k(u,ell)`. Thus every such limit belongs to the **same** number field `E`.

Since `k^(-alpha)=rho` belongs to `E`, (1.4) gives
\[
 (u+1)^\alpha-u^\alpha\in E\quad\text{for every positive integer }u.
\]
Telescoping from `u=1` gives `n^alpha in E` for **every** positive integer `n`. For every prime `p`, Bezout's identity for `a,b` then gives `p^(1/b) in E`. But `X^b-p` is Eisenstein at `p`, so `p` ramifies in `Q(p^(1/b))` and therefore in the fixed number field `E`. A number field has only finitely many ramified primes. This contradiction proves the theorem. ∎

The use of a derivative is necessary for the stated generality: a positive slowly varying `L` can decay fast enough that `F(rho)` is finite. The argument does not assume that the coefficient limits themselves follow from algebraicity; they follow here from the hypothesized all-`x` profile.

### Optional extension to every real exponent

The rational-exponent proof above is sufficient for Erdős 66. With the classical **six-exponentials theorem**, it extends to every real `0<alpha<1`, including transcendental `alpha`. The theorem says that for any `Q`-linearly independent pair `x_1,x_2` and `Q`-linearly independent triple `y_1,y_2,y_3`, at least one of the six `exp(x_i y_j)` is transcendental; see, for example, G. Tomanov, [arXiv:1801.02497](https://arxiv.org/abs/1801.02497), Section 4, or `/corpus/src/1801.02497/1801.02497.tex:462`.

Indeed, for an arbitrary real `alpha`, (1.3) still makes the radius `rho=k^(-alpha)`. If an unambiguous grammar existed, Pringsheim and the algebraicity of `F` would make this `rho` algebraic; hence the common-field and derivative argument still yields `n^alpha in E` for every positive integer `n`. If `alpha` is irrational, take the pair `{1,alpha}` and the triple `{log 2,log 3,log 5}`. Both are `Q`-linearly independent, the latter by unique factorization. The six exponentials are `2,3,5,2^alpha,3^alpha,5^alpha`, all algebraic under the conclusion `n^alpha in E`, contradicting the theorem. Rational `alpha` was already excluded by ramification. Thus an unambiguous context-free base-`k` set cannot have any regularly varying counting function of index strictly between 0 and 1.

### A finite grammar-specific certificate

For `alpha=1/2`, suppose a given unambiguous grammar has radius `rho=k^(-1/2)`; a different radius already contradicts (1.2). With `D` as in (3.3), choose `r` with `2^r>2D`, let `p_r` be the `r`th prime, and choose `h` as above. Define the algebraic, Abelian cylinder ratios
\[
 \widehat p(w)=\lim_{z\uparrow\rho}F_w^{(h)}(z)/F^{(h)}(z).
\]
At least one of the **finitely many** prefixes `w_u`, `1 <= u < p_r`, has
\[
 \widehat p(w_u)\ne
 \frac{k^{-\ell(u)/2}(\sqrt{u+1}-\sqrt u)}{1-k^{-1/2}}.              \tag{3.8}
\]
Otherwise telescoping puts `sqrt(p_1),...,sqrt(p_r)` in `E`; their multiquadratic compositum has degree `2^r`, but `[E:Q] <= 2D`. The grammar's algebraic equations and Puiseux expansions determine these finitely many ratios exactly. This is an explicit finite-cylinder obstruction for a specified grammar, not a universal finite horizon for the original problem.

## 4. An exact coupled mixed-radix carry transducer

The following construction is a reduction for **one compatible set**, with no independence between digit levels.

Let `b_j >= 2`, `M_0=1`, and `M_m=prod_{j<m} b_j`. For each level choose a finite state set `Q_j`, an initial state `q_0 in Q_0`, a deterministic transition
\[
 \delta_j:Q_j\times\{0,\ldots,b_j-1\}\to Q_{j+1},
\]
and a Boolean terminal mask `f_m:Q_m -> {0,1}`. Require, for every state reachable after `m` input digits,
\[
 f_{m+1}(\delta_m(q,0))=f_m(q).                                    \tag{4.1}
\]
Read digits least-significant first. If `x<M_m` has digits `x_j`, let `q_m(x)` be the state reached after those `m` digits. Condition (4.1) makes
\[
 1_A(x):=f_m(q_m(x))                                                 \tag{4.2}
\]
independent of the chosen `m` with `x<M_m`. A state can contain arbitrary additive labels, graph identifiers, or a growing code-path memory; the transitions need not be products or stationary.

For target digit `t`, define a nonnegative integer transfer matrix indexed by `(p,q,gamma) in Q_j^2 x {0,1}` and `(p',q',gamma') in Q_(j+1)^2 x {0,1}`:
\[
 \begin{aligned}
 T_{j,t}[(p,q,\gamma),(p',q',\gamma')]
 =\#\{(d,e):{}&0\le d,e<b_j,\ \delta_j(p,d)=p',\ \delta_j(q,e)=q',\\
               &d+e+\gamma=t+b_j\gamma'\}.
 \end{aligned}                                                       \tag{4.3}
\]
Let `lambda` be the row concentrated at `(q_0,q_0,0)` and put
\[
 \beta_m(p,q,\gamma)=f_m(p)f_m(q)1_{\gamma=0}.
\]
For `n<M_m` with digits `t_0,...,t_(m-1)`, there is an exact bijection between ordered representations and paths, so
\[
 \boxed{r_A(n)=\lambda T_{0,t_0}T_{1,t_1}\cdots T_{m-1,t_{m-1}}\beta_m.}
                                                                        \tag{4.4}
\]
Every intermediate carry `0` and `1` is retained. Only the **final** carry is set to zero, as required for an ordinary sum below `M_m`. A cyclic count would sum over a final carry and cannot replace (4.4).

This is an exact representation of *every* set: take the full trie `Q_j={0,...,M_j-1}`, `delta_j(q,d)=q+d M_j`, and `f_j(q)=1_A(q)`. It becomes a useful construction only when one actually chooses smaller coupled states/transitions and proves the following simultaneous criterion.

For arbitrary mixed radices, define
\[
 E_m(c)=\max_{\substack{0\le t_j<b_j\\t_{m-1}>0}}
 \left|\frac{\lambda T_{0,t_0}\cdots T_{m-1,t_{m-1}}\beta_m}
 {\log(\sum_{j<m}t_jM_j)}-c\right|,\qquad m\ge2.                   \tag{4.5}
\]
Then the constructed set satisfies `r_A(n)/log n -> c` **if and only if** `E_m(c)->0`. This checks every target, not just an average or a typical carry path. For fixed base `b_j=k`, if `L_m` and `U_m` are respectively the minimum and maximum of the numerator in (4.5), the equivalent criterion simplifies to
\[
 L_m/(m\log k)\to c,\qquad U_m/(m\log k)\to c,                     \tag{4.6}
\]
because `log n/(m log k) -> 1` uniformly for `k^(m-1) <= n < k^m`. For growing radices this simplification need not be uniform, which is why (4.5) keeps the actual `log n`.

### Endpoints and net reflected edits

Define a reflected state matrix and the two top-digit masks by
\[
 \begin{aligned}
 P_m(p,q)&=\#\{0\le x<M_m:q_m(x)=p,\ q_m(M_m-1-x)=q\},\\
 f(p)&=f_m(p),\qquad g(p)=f_{m+1}(\delta_m(p,1)).
 \end{aligned}
\]
`P_m` is symmetric. Since the all-maximal lower digits propagate no carry from the initial carry zero, (4.1) and (4.4) give the **exact** endpoint identities
\[
 r_A(M_m-1)=f^tP_mf,\qquad r_A(2M_m-1)=2f^tP_mg.                   \tag{4.7}
\]
Thus any solution must have
\[
 f^tP_mf\sim c\log M_m,\qquad f^tP_mg\sim(c/2)\log M_m.             \tag{4.8}
\]
Writing
\[
 \begin{aligned}
 D_m^-&=\sum_{p,q}P_m(p,q)f(p)f(q)(1-g(q)),\\
 D_m^+&=\sum_{p,q}P_m(p,q)f(p)(1-f(q))g(q),
 \end{aligned}
\]
we have the sharper signed accounting
\[
 D_m^- -D_m^+=f^tP_mf-f^tP_mg\sim(c/2)\log M_m.                   \tag{4.9}
\]
Any newly added reflected partners `D_m^+` demand still more deletions `D_m^-`. A level-independent mask `g=f` violates (4.8). Conversely, satisfying (4.8) alone says nothing about other target digits or internal carries.

### A coupled toy transducer, with both carry values

In base 2, use state `(p,h,s) in {0,1}^3`: `p` is the parity of the number of 1 digits seen, `h` records whether a consecutive `11` has occurred, and `s` is the most recent digit. Start at `(0,0,0)`, set
\[
 \delta(p,h,s;d)=(p\oplus d,\ h\vee(s\wedge d),\ d),\qquad
 f(p,h,s)=1_{p=h}.
\]
Appending a zero leaves acceptance unchanged, although it changes `s`, so (4.1) holds. This is a genuinely coupled digit rule, not a product of independent allowed digits. Its members below 16 are
\[
 \{0,5,7,9,10,11,13,14\}.
\]
Exactly,
\[
 r_A(7)=2,\quad r_A(15)=2,\quad r_A(31)=12.                         \tag{4.10}
\]
Thus it repairs the forbidden product relation at `M=8`, but immediately produces a different large fluctuation; it is not a solution. In fact, for every `m>=3`, the `2^(m-3)` choices with lowest two bits `11` and an odd number of 1s among the other `m-2` bits are accepted. Pigeonholing their ordered pair sums gives a target `n_m<2^(m+1)` with `r_A(n_m)>=2^(m-7)`. Since `r_A(n_m)<=n_m+1`, these targets tend to infinity and give `limsup r_A(n)/n >= 1/256`. At target `10`, `(0,10)` and `(10,0)` have first carry `0`, whereas `(5,5)` has first carry `1`. Both contribute to the exact count `3`, and the script checks (4.4) for every target below 128. The toy's fixed DFA is also excluded asymptotically by Section 3.

## 5. A positive correlated path law, but not a Boolean solution

The square-root mass profile has an exact coupled digit mechanism. Let a latent rate `T>0` have probability density
\[
 \nu(dt)=\frac{1-e^{-t}}{2\sqrt\pi\,t^{3/2}}\,dt.                  \tag{5.1}
\]
It integrates to 1. Conditional on `T=t`, choose the base-`k` digits independently, with the **position-dependent** probabilities
\[
 \Pr_t(D_j=d)=\frac{e^{-td/k^j}}{\sum_{h=0}^{k-1}e^{-th/k^j}},
 \qquad 0\le d<k.                                                    \tag{5.2}
\]
The denominator telescopes. For the length-`ell` word with value `u`,
\[
 \Pr_t(w_u)=\frac{e^{-tu/k^\ell}-e^{-t(u+1)/k^\ell}}{1-e^{-t}}.
\]
Integrating over (5.1),
\[
 \boxed{\Pr(w_u)=k^{-\ell/2}(\sqrt{u+1}-\sqrt u).}                  \tag{5.3}
\]
The identity follows from
`integral_0^infinity (e^(-at)-e^(-bt)) t^(-3/2) dt = 2 sqrt(pi)(sqrt(b)-sqrt(a))` for `0<=a<b`. Thus the output real `X=sum_j D_j k^(-j)` has distribution `Pr(X<=x)=sqrt(x)`. Conditioning on `X>=1/k` gives exactly the canonical-length cylinder law (1.4) with `alpha=1/2`. The digits are coupled through one global latent variable; their unconditional law is not a product.

Equivalently, sample a uniform infinite base-`k` digit stream `U` and output the digits of `U^2`. A countable-state transducer can store a finite input prefix, square the rational interval containing `U`, and output the next digit once that squared interval lies in one digit cylinder. Every output digit is determined after finitely many input digits almost surely because `U^2` is almost surely not a `k`-adic boundary. The states and waiting times grow; the finite-state rank obstruction is not contradicted.

This is a **one-point probability law**, not a collection of compatible Boolean memberships. It does not count collisions, old/new pairs, or either carry for `r_A(n)`. Replacing it with independent samples at each scale would also lose prefix compatibility. Equations (4.4)--(4.6), not (5.3), are the missing all-target requirement.

For a stronger existing *Boolean* coupled scaffold, `Submission/AllScaleNoCarry.md` constructs one computable set with the exact mass constant in (1.2) for `c=1/log 2`, and with
\[
 r_A(n)=2\lfloor m/2\rfloor\quad(2^m-L_m\le n\le2^m-1),\qquad
 L_m=\max\!\left(1,\left\lfloor 2^{\lfloor(m-1)/2\rfloor}/m\right\rfloor\right),
\]
for all sufficiently large `m`. It uses frozen-prefix reflection anchors, not independent digit products. It also has the **proved hole** `r_A(2^m-L_m-1)=0` for every `m>=2`. Thus it repairs long endpoint windows at every scale but explicitly fails (4.5). The construction and its asymptotic mass proof are in that separate note; the present pushdown and rank obstructions also apply to its correct all-scale prefix profile.

## 6. Correct length growth can coexist with endpoint holes

There is a deterministic-pushdown base-4 language whose number of words of length `m` has exactly the scalar order demanded by (1.2), but whose all-maximal endpoints are holes. This shows why excluding only a bad length-generating-function singularity is insufficient.

Use digits `0,1,2,3`, with `2,3` marked versions of bits `0,1`; project a digit to its parity. Accept a canonical word precisely when it has exactly one marked digit and the projected number of zeros minus ones is `0` or `1`. A deterministic stack keeps the signed excess by canceling opposite symbols; a finite control counts marks and enforces the first digit nonzero. Let `A` be the represented integers and `b=floor(m/2)`. The exact `m`-digit count is
\[
 a_m=\binom m b\left(1+\frac{(m-1)b}{m}\right)
 \sim \frac12\,2^m\sqrt{\frac{2m}{\pi}}.                          \tag{6.1}
\]
Indeed the projected balanced word has `b` ones; the unique marker is either first, giving all `binom(m,b)` words, or elsewhere, in which case the first bit must be 1. Consequently
\[
 A(4^m)\sim 2^m\sqrt{2m/\pi},                                      \tag{6.2}
\]
the correct `2^m sqrt(m)` order and even a precise constant along this one geometric sequence.

Nevertheless, for **every** `m>=3`,
\[
 r_A(4^m-1)=0.                                                      \tag{6.3}
\]
At the target whose `m` base-4 digits are all `3`, no carry can arise from an incoming zero, since `d+e <= 6 < 7`. Hence the two input digits at every position sum exactly to 3, so at least one of them is marked at every position. Two accepted words have only two marks in total, fewer than `m`. This is an exact ordinary-sum hole, not a cyclic or heuristic one.

The full prefix profile also fails: the fraction of `m`-digit accepted words with leading digit 2 or 3 is `1/(1+(m-1)b/m) -> 0`, while (1.4) with `alpha=1/2` would force `2-sqrt(2)`. The sample is deterministic context-free, but it does not contradict Section 3 because (6.2) is only a length/power-of-4 assertion, not an all-`x` asymptotic.

## 7. What remains, and verification

The unambiguous-pushdown result is an actual obstruction, not an assertion that countable memory or inherently ambiguous grammars are impossible. A viable construction could retain essentially the entire high prefix, use growing labels and genuinely non-product transitions, and still satisfy the rank condition. The mixture in Section 5 is compatible with the rank obstruction, but has no Boolean convolution guarantee. The finite-state criterion (4.5) exposes the precise unproved task: construct one sequence of compatible masks/transitions and one `c>0` for which the **minimum and maximum over all target paths**, including both carries, meet the same logarithmic target. Neither finite cyclic flatness nor the endpoint repair in (4.8) establishes this.

`python3 Submission/check_pushdown_carry.py` checks:

* every target below 128 for the coupled binary automaton, its zero-padding compatibility, both first-carry contributions at 10, and all reflected-state endpoint identities through six levels;
* every target at every prefix level for a non-product mixed radix `[3,2,4,2]` trie;
* exact rational-interval nonzero determinant certificates for several sizes and exponents `1/2` and `2/3`, and exact full-rank cylinder counts for the actual Boolean squares set at 93 selected lengths;
* the prefix-remainder recurrence (3.4) on a deliberately ambiguous binary grammar through terminal length 7;
* the exact deterministic-pushdown length counts and the endpoint holes for `m=3,...,9`;
* the conditional digit product and the latent-rate integral numerically, if `mpmath` is available.

Separately, `lake build Submission.PushdownToy` kernel-checks the zero-padding compatibility of the binary machine, equality of its globally defined set with the displayed 32-prefix, the four ordered counts in (4.10) and at 10, the exact three ordered pairs and the split into first-carry counts `0:2` and `1:1` at 10, and the violation of the independent-product endpoint rule. The general transfer-matrix, rank, and unambiguous-pushdown theorems are mathematical proofs in this note, not Lean formalizations.

The finite checks are consistency tests, not substitutes for the asymptotic proofs above. The specification hash before and after this work is `7d1511a09a4b87741d1a3be4ed8fd584ba18591e61bc68ec0ee808ff79be8f6b`.
