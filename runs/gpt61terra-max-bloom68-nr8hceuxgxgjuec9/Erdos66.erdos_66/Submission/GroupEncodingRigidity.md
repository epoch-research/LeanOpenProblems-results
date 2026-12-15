# Nonlinear encodings, ordinary carries, and insertion of the Boolean group code

All representations are **ordered** and all logarithms are natural. This note proves focused obstructions, not a construction or disproof of Erdős 66. In particular, it does not show that every nonlinear encoding, every thinning, or every multi-scale construction fails. The principal new point is that the actual Boolean code of `FourSquareColoredCoding.md`, not merely its labels, has a very rigid system of additive quadruples. Even after deleting `o(|B|)` code points, an encoding with the required square-root profile must split some *equal group sums* by a macroscopic amount modulo the entire integer interval. Thus the group convolution cannot be transported by a single group-sum-dependent value with an `o(M)` carry error.

The exact digit carry formula, a genuine boundary calculation, a rank-warp example with logarithm-squared spikes, and a conditional narrow-window stitching obstruction are given below. A superficially plausible near-boundary identity is **false**: a group count accounts for a restricted carry class, not necessarily the entire ordinary count. Section 4 keeps the missing terms explicit.

## 1. The code and the necessary profile

Use the notation of Section 3 of `FourSquareColoredCoding.md`, but write
\[
 d=7^{3k},\quad q=7^d,\quad s=7^{2k},\quad L=2d+k,\quad
 N=7^L=q^2 7^k,\quad S=sq. \tag{1}
\]
The code is the disjoint union of the `s` graphs
\[
 P_t(x)=(x,-t+x^2/(1+t),c(t)),\qquad
 B=\{P_t(x):t\in E,\ x\in K\}, \tag{2}
\]
where `K=F_q`, `E` is an `F_7`-subspace of size `s`, `E∩F_7={0}`, and `c:E→F_7^k` is linear. The labels in (2) are injective for the code in the cited note. We use
\[
 S^2/N=d,\qquad r_B(z)=d+O(d(5/7)^k)\quad\text{uniformly in }z,
 \qquad {d\over\log N}\longrightarrow\kappa:={1\over2\log7}. \tag{3}
\]
For any `F_7`-basis of the ambient group, encode the coordinate vector by base-seven digits, obtaining `D⊂[0,N)`. The Fourier/cylinder estimate in the cited note gives
\[
 \sup_{0\le X\le N}\left| |D\cap[0,X)|-S X/N\right|
 \le 6L\,s\sqrt q+1=o(S), \tag{4}
\]
This holds for *any* linear mixing of the coordinates before the digit encoding.

If an infinite `A⊂N` has `r_A(n)∼c log n`, necessarily `c>0` and
\[
 A(x):=|A\cap[0,x)|\sim K_c\sqrt{x\log x},\qquad
 K_c=2\sqrt{c/\pi}. \tag{5}
\]
Indeed, the Laplace transform of `1_A` has square asymptotic to
`c t^{-1} log(1/t)`, and the Laplace Tauberian theorem yields (5). Hence, for each fixed `0≤u≤1`,
\[
 {A(uM)\over A(M)}\longrightarrow\sqrt u. \tag{6}
\]
The limiting distribution has density `1/(2√u)` on `(0,1)`.

## 2. Nonlinear, order-preserving maps of the *entire* digit cube

**Theorem 1.** Along any unbounded sequence of these codes, let
`f:[0,N)∩Z→[0,M)∩Z` be *any* strictly increasing injection, and put
`F=f(D)`. No set `A` satisfying `r_A(n)∼c log n` can have
\[
 |(A\cap[0,M))\setminus F|=o(S) \tag{7}
\]
along that sequence. Arbitrary deletions from `F` are allowed. The map `f` need not preserve addition and may vary with `k`.

*Proof.* Since `f` is an increasing integer injection, `M≥N` and `f(j)≥j`. If (7) held, (5) and `A(M)≤S+o(S)` would imply
\[
 {M\over N}\le {\kappa\over K_c^2}+o(1),\qquad
 {S\over A(M)}\le {\sqrt\kappa\over K_c}+o(1). \tag{8}
\]
The first inequality uses `log M≥log N`; if its right side is less than 1, we are already done. Otherwise choose constants `C_0,C_1` bounding the two ratios. For fixed sufficiently small `θ>0`, (4) and `f(j)≥j` give
\[
 A(\theta M)\le |D\cap[0,\theta M)|+o(S)
                  \le(C_0\theta+o(1))S.
\]
Dividing by `A(M)` contradicts (6), since `√θ>C_0C_1θ` for small fixed `θ`. ∎

This does **not** apply to an order-preserving map defined only on the sparse set `D`: it may collapse large gaps in the unused digit cube. Section 5 gives such a map and exactly computes its failure. It also does not cover a macroscopic number of new points, a different initial ordering of the group, or installation in an interior block rather than as a complete prefix.

## 3. Freiman rigidity, including most deletions and modular carries

### 3a. An exact torsion theorem

Let `T` be any abelian group. A map `φ:B→T` is a Freiman 2-homomorphism if
\[
 b_1+b_2=b_3+b_4\text{ in }G
 \quad\Longrightarrow\quad
 \phi(b_1)+\phi(b_2)=\phi(b_3)+\phi(b_4)\text{ in }T. \tag{9}
\]

**Theorem 2.** Every map satisfying (9) has
\[
 \boxed{7\bigl(\phi(b)-\phi(b')\bigr)=0\quad(b,b'\in B).} \tag{10}
\]
Consequently every such map to `Z` is constant, while every such map to a cyclic group `Z/MZ` has at most `gcd(7,M)≤7` distinct values. In particular, no injection of this code into **any** cyclic group, and no injection into `Z`, can preserve all of its additive quadruples. A CRT target with pairwise coprime moduli is cyclic, so CRT does not evade this conclusion. The proof uses the graph geometry, not the character signs or convolution estimate in (3); the robust theorem below uses the same geometry and label injectivity.

*Proof.* `P_t(0)=(0,-t,c(t))` is a subgroup as `t` varies. Thus
`h(t)=φ(P_t(0))−φ(P_0(0))` is a group homomorphism on `E`, and
`7h(t)=0`.

Fix distinct `t,t'`. Set
\[
 a={t-t'\over2+t+t'},\quad b=1+a,\quad e=1-a. \tag{11}
\]
The denominators are nonzero and `a,b,e` are nonzero, because `1,2∉E` and `t≠t'`. Completing the square gives the exact group equality
\[
 P_t(x)+P_{t'}(y)
 =P_t(ax+by)+P_{t'}(ex-ay)\quad(x,y\in K). \tag{12}
\]
The linear map `(x,y)↦(ax+by,ex−ay)` has determinant `−1` and is an involution.

Write `f(x)=φ(P_t(x))`, `g(y)=φ(P_{t'}(y))`. Taking mixed differences of (12) and using independence of the two transformed coordinates shows that, for every `h`, `Δ_h^2 f(u)` is independent of `u`. Call the constant `C_h`. Because `7h=0`, telescoping first differences over the seven-cycle gives `7C_h=0`; telescoping the values gives
\[
 0=f(7h)-f(0)=7(f(h)-f(0))+21C_h.
\]
Hence `7(f(h)−f(0))=0`. This holds for every graph, since every label has a distinct partner. Combining it with the subgroup calculation proves (10). ∎

For a full code there is also a simple **ordinary-real quantitative** version. If the absolute defect in (9) is at most `Δ_R`, average (12) over `y`: both transformed arguments run bijectively over `K`, so `|f(x)−mean(f)|≤Δ_R`. Averaging the approximate subgroup law over `E` gives `|h(t)|≤Δ_R`; thus every image lies within `3Δ_R` of `φ(P_0(0))`. An image with the profile (6) has diameter `(1−o(1))M`, so `Δ_R≥(1/6−o(1))M`.

### 3b. Robust circular version

The preceding exact theorem alone would not rule out deleting the tiny subgroup `P_t(0)`. The following does not require those points to survive.

**Theorem 3.** Let `0<η<1/16`, let `B'⊂B` have
`|B\B'|≤η²S`, and let `φ:B'→R/MZ` be arbitrary. Define the *circular Freiman defect*
\[
 \Delta=\max_{\substack{b_i\in B'\\b_1+b_2=b_3+b_4}}
 \left\|\phi(b_1)+\phi(b_2)-\phi(b_3)-\phi(b_4)\right\|_M,
 \quad \|v\|_M=\min_{j\in Z}|v-jM|. \tag{13}
\]
There is `γ∈R/MZ` such that, for all but at most `7ηS` points of `B'`,
\[
 \boxed{\|7\phi(b)-\gamma\|_M\le223\Delta.} \tag{14}
\]

*Proof, with the deletion and error counts.* Call a label `t` good if at most `ηq` of its `q` graph points are missing. At most `ηs` labels are bad. There are at least two good labels. For a good `t`, select a distinct good `t'` and use (11)--(12). Let `X_t,X_{t'}` be their retained `x`-sets.

Suppose `u,u'` and their translates by `h,2h` are all in `X_t`. Put input increments `H=h/a`, `J=h/b`. For a common auxiliary `v`, invert (12) at `(u,v)` and `(u',v)`. The four reflection equalities in the mixed difference at either location involve at most eight requirements depending bijectively on `v`: two in `X_t` and six in `X_{t'}`. The already specified three `X_t` requirements at `u` or `u'` are fixed. Avoiding at most `16ηq<q` bad values of `v`, all eight reflection equalities hold. The two mixed differences therefore imply
\[
 \|\Delta_h^2 f(u)-\Delta_h^2 f(u')\|_M\le8\Delta. \tag{15}
\]
If the whole orbit `x+jh`, `0≤j<7`, is in `X_t`, then (15) compares every second difference on it to the one at `x`. The exact cyclic identity
\[
 7(f(x+h)-f(x))=\sum_{j=0}^6(j-3)\,\Delta_h^2 f(x+jh) \tag{16}
\]
and `Σ_{j=1}^6|j−3|=9` give
\[
 \|7(f(x+h)-f(x))\|_M\le72\Delta. \tag{17}
\]
Fix any `x_t∈X_t` and write `γ_t=7φ(P_t(x_t))`. Each `x_t+jh`, `1≤j≤6`, is uniform as `h` varies, so at most `6ηq` choices of `h` fail to give a complete orbit. Therefore all but `6ηq` graph points have `||7φ(P_t(x))−γ_t||_M≤72Δ`.

The second ruling of (2) links these phases without requiring `x=0`. For every `U∈K`,
\[
 C_U(t):=P_t((1+t)U)
 =(U,U^2,0)+(tU,t(U^2-1),c(t)) \tag{18}
\]
is affine in `t`. On averaging over `U`, at most `ηq` values of `U` have more than `ηs` missing labels in this ruling. For a remaining `U`, any two retained labels `t,t'` satisfy
\[
 \|7(\phi(C_U(t))-\phi(C_U(t')))\|_M\le7\Delta. \tag{19}
\]
Indeed, if `h=t−t'≠0`, at least one seven-point `h`-orbit of labels is entirely retained: at most `7ηs<s` labels lie in broken orbits. Apply the Freiman relation to `C_U(t)+C_U(v_j)=C_U(t')+C_U(v_{j+1})` around that orbit and telescope. The case `h=0` is trivial.

Fix a good label `t_0`. For every good `t`, choose a `U` for which the ruling is good and both `C_U(t),C_U(t_0)` satisfy their graph phase bounds. At most `(1+6+6)ηq<q` choices are excluded, since `U↦(1+t)U` is bijective. Equations (17) and (19) yield `||γ_t−γ_{t_0}||_M≤151Δ`; a further graph-phase error gives (14) with `γ=γ_{t_0}`. The bad labels contribute at most `ηS` points and the exceptional points of good labels at most `6ηS`. ∎

**Square-root-profile consequence.** Suppose `|B\B'|=o(S)` and the normalized empirical distribution of the integer representatives of `φ(b)`, counted with multiplicity over `b∈B'`, tends to (6). Then
\[
 \boxed{\Delta\ge(1/446-o(1))M.} \tag{20}
\]
Indeed, (14) puts all but `o(S)` images into seven circular arcs of total length at most `446Δ`. The measure in (6) has decreasing density, so a set of normalized Lebesgue length `ℓ` has limiting mass at most `√ℓ`. Uniform convergence of distribution functions to the continuous limit controls these seven moving arcs. Their mass must tend to 1, proving (20). More generally, assuming the same profile limit and `|B\B'|≤η²S` for a fixed `η<1/16`, the same argument gives
\[
 \liminf {\Delta\over M}\ge {1\over446}\left(1-{7\eta\over1-\eta^2}\right)^2>0. \tag{20a}
\]
Thus a small fixed positive deletion fraction is also covered. Injectivity is not needed for the rigidity statement, although it is needed when the images are meant to be a Boolean set.

In particular, if one asks for a function `F:G→R/MZ` with
\[
 \|\phi(b)+\phi(b')-F(b+b')\|_M\le e_M
 \quad\text{for every }b,b'\in B', \tag{21}
\]
then `Δ≤2e_M`, so `e_M≥(1/892−o(1))M`. If `φ` is injective, the same conclusion applies when `o(S)` extra integer points are added to the encoded `B'`: adding `o(S)` points does not change its normalized profile. This is a **worst-case** obstruction, not a lower bound on the number of bad quadruples. It does not exclude several macroscopic carry branches, substantial thinning beyond the small fraction controlled above, macroscopic additions, or a scheme that does not require (21).

## 4. Exact ordinary carries and boundaries

Let `x_i,y_i∈{0,…,6}` be the digits of two code points and write `n=Σ_{i<L}n_i7^i<N`. For terminal carry `t∈{0,1}`, the exact ordinary representation count is
\[
 r_D(n+tN)=\sum_{\substack{c_0=0,\ c_L=t\\c_1,\ldots,c_{L-1}\in\{0,1\}}}
 \#\left\{(x,y)\in B^2:
 x_i+y_i=n_i+7c_{i+1}-c_i\ (0\le i<L)\right\}. \tag{22}
\]
For a specified path the group-sum digits are `(n_i−c_i) mod 7`, but (22) additionally imposes all digit inequalities. The flat total `r_B(z)` is not a count for an individual path, and the unrestricted group totals cannot simply be summed as if they were (22).

There is one exact no-carry endpoint. Let `z_*=(6,…,6)`. Each digitwise sum congruent to 6 is exactly 6, and ordinary addition to `N−1` also has no carries. Thus
\[
 r_D(N-1)=r_B(z_*)=d+O(d(5/7)^k). \tag{23}
\]
By contrast, for `1≤h≤6`, let `z_h=(6−h,6,…,6)`. A pair with this **group** sum has ordinary sum either `N−1−h` or `N+6−h`. The correct identity is
\[
 r_D(N-1-h)+r_D(N+6-h)=r_B(z_h)+E_h,\quad E_h\ge0, \tag{24}
\]
where `E_h` counts pairs at those two ordinary sums whose group sum is **not** `z_h`. It is not legitimate to set `E_h=0`: the finite check below gives `E_1=8` while `r_B(z_1)=6`.

For any actual `A`, set `P=A∩[0,N)` and `C={u<N:N+u∈A}`. For `0≤t<N`, including every ordinary carry,
\[
 r_A(N+t)=r_P(N+t)+2\sum_{a=0}^t1_P(a)1_C(t-a). \tag{25}
\]
At `t=6−h`, the second term is at most `2(7−h)`. Thus, if an unedited digit code were a prefix and the three ordinary counts at `N−1`, `N−1−h`, `N+6−h` were each `(1+o(1))d`, (23)--(25) would force `E_h=(1+o(1))d`: a whole logarithmic contribution must come from *other* carry/group-sum classes. This is a necessary boundary condition, not a contradiction by itself.

There is, independently, a quantitative failure for complete linear-digit prefixes. By (4), normalized digit-code points are uniform on `[0,1]`; their ordinary self-sums have triangular density `u` on `(0,1)` and `2−u` on `(1,2)`. Thus for fixed `0≤a<b≤1`,
\[
 {1\over Nd}\sum_{aN\le n<bN}r_D(n)
 ={b^2-a^2\over2}+o(1). \tag{26}
\]
The estimate is uniform over all bases; it follows by convolving the empirical measure, without ignoring carries. If `|P△D|=o(S)`, the same interval estimate holds for `r_A(n)` below `N`. Comparing intervals arbitrarily close to the two ends gives, for every fixed `0<β<1` and every real `c`,
\[
 \liminf_{k\to\infty}{1\over d_k}
 \max_{N_k^\beta\le n<N_k}|r_A(n)-c\log n|\ge{1\over2}. \tag{27}
\]
So even `o(S)` arbitrary edits of a full linear-digit prefix cannot yield a solution. Theorem 1 additionally allows arbitrary deletions, provided only `o(S)` points are added.

### 4a. Inserting a uniform code in the next block

The following finite estimate shows exactly how the frozen prefix and the next block interact. Reset `P=A∩[0,M)` and `C={u<M:M+u∈A}`, so that (25) holds with `M` in place of `N`. Put
\[
 W=\sqrt{M\log M},\quad a=\sqrt{c/\pi},\quad
 p={|P|\over W},\quad \alpha={|C|\over W}.
\]
Define `ε_P,ε_C` as the suprema of the differences of the (strict) distribution functions of the following measures:
\[
 W^{-1}\sum_{x\in P}\delta_{x/M}\quad\text{versus}\quad
 a x^{-1/2}1_{(0,1)}dx,\qquad
 W^{-1}\sum_{x\in C}\delta_{x/M}\quad\text{versus}\quad
 \alpha1_{(0,1)}dx.
\]
Then for every `0≤u<v≤1`, exactly counting all pairs in (25),
\[
 \left|{1\over M\log M}\sum_{uM\le t<vM}r_A(M+t)
       -\int_u^v R_\alpha(w)\,dw\right|
 \le 2\{\epsilon_P(p+2a+2\alpha)+4a\epsilon_C\}, \tag{28}
\]
where
\[
 R_\alpha(w)=c\!\left(1-{4\over\pi}\arctan\sqrt w\right)
                   +4\alpha a\sqrt w. \tag{29}
\]
The first term is old--old with its high carry; the second is twice old--new. There is no new--new term below `2M`.

For the error in (28), if `μ,ν` and `μ_0,ν_0` are finite measures and their strict distribution functions have sup errors `ε_μ,ε_ν`, then the convolution distribution functions differ by at most `ε_μ|ν|+|μ_0|ε_ν`. Apply this once to old--old and once to old--new, and take the difference of the two endpoint distribution functions. The integral in (29) comes from
\[
 {c\over\pi}\int_w^1{dx\over\sqrt{x(1+w-x)}}
 =c\!\left(1-{4\over\pi}\arctan\sqrt w\right),\qquad
 2\alpha a\int_0^w x^{-1/2}dx=4\alpha a\sqrt w.
\]
No local equidistribution or pointwise limit for the code is assumed.

Suppose `ε_P,ε_C→0` and `α` is bounded along some sequence. Then for **every** choice of the block mass `α`,
\[
 \liminf {1\over\log M}\max_{M\le n<2M}|r_A(n)-c\log n|
 \ge \sigma c,\quad
 \sigma={4\over3\pi}\left(2\arctan{1\over2}-{\pi\over4}\right)
 =0.06022298\ldots . \tag{30}
\]
To see this, compare small output windows around `w=1/4` and immediately below `w=1`. Their limiting residuals are
`(2c/π)(α/a−2 arctan(1/2))` and `(4c/π)(α/a−π/4)`. The minimax value over `α≥0` is the right side of (30). The discrepancy estimate (28) transfers the window averages to actual integer counts.

If `A` were a solution, (5) makes `ε_P→0`. A complete digit-code block of length `M=N`, or one with `o(S)` symmetric edits, has `ε_C→0` by (4), with `α→√κ`. Therefore even **inserting** such an unthinned uniform code as the entire block `[M,2M)` fails, regardless of the earlier exact sums or any later additions. Arbitrary nonuniform thinning is not covered.

## 5. A profile-correcting rank warp, and an explicit spike

There is a genuine order-preserving map defined on the *code points alone* which repairs the macroscopic profile. Enumerate `D={b_0<⋯<b_{S-1}}` and put
\[
 \phi(b_j)=a_j:=j+\left\lfloor{(N-S)j^2\over S^2}\right\rfloor,
 \qquad 0\le j<S. \tag{31}
\]
It is strictly increasing and maps into `[0,N)`. Since `S/N→0`,
`a_j/N=(j/S)^2+o(1)` uniformly, and
\[
 {\#\{j:a_j<uN\}\over S}\longrightarrow\sqrt u. \tag{32}
\]
Writing `A_N={a_j}`, the normalized ordinary self-sum measure also has the correct macroscopic **constant** density below `N`:
\[
 {1\over Nd}\sum_{uN\le n<vN}r_{A_N}(n)
 \longrightarrow {\pi\over4}(v-u)\quad(0<u<v<1). \tag{33}
\]
For `1<w<2`, the limiting density is `π/4−arctan√(w−1)`. Equations (32)--(33) have exactly the forced leading coefficient `c_0=π/(8 log 7)` from (5). More generally, to match any prescribed `c>0` at the macroscopic level, take `M∼(πκ/(4c))N` and replace `N` by `M` in (31). Then `M>S` eventually, (32) holds with `M` in place of `N`, and the corresponding interval averages below `M` have limit `c(v−u)` after division by `M log M`. These are finite-scale interval averages, not pointwise estimates or a nested construction.

Nevertheless, the original `M=N` warp has explicit large ordinary spikes. Because `S²=dN`, for every integer `ℓ≥1` with `d²ℓ²<S`,
\[
 a_{d\ell}=d\ell(\ell+1)-1. \tag{34}
\]
Choose
\[
 h=\left\lfloor{\log(S/(2d^2))\over\log65}\right\rfloor,\qquad
 n_h=d(65^h-1)/2-2. \tag{35}
\]
The two-square formula gives `r_2(2·65^h)=4(h+1)²`; its signed coordinates are odd and nonzero. Passing to positive coordinates and discarding at most two ordered pairs with a coordinate equal to 1 leaves at least `(h+1)²−2` ordered pairs `(ℓ,m)` with `ℓ,m≥1` and
\[
 \ell(\ell+1)+m(m+1)=(65^h-1)/2.
\]
Their indices satisfy `d²ℓ²,d²m²<S`, so (34) gives
\[
 r_{A_N}(n_h)\ge(h+1)^2-2,\qquad
 h\sim{\log N\over2\log65},\quad \log n_h\sim{1\over2}\log N. \tag{36}
\]
Thus `r_{A_N}(n_h)/log n_h→∞`. No infinite set can contain these *entire* warped codes along an unbounded sequence of scales, even with arbitrary extra points. This example does not rule out a different warp or deletion: the displayed quadratic slice itself is a vanishing fraction of `A_N`.

## 6. Narrow-window insertion cannot repair a frozen prefix cheaply

Let `1≤M≤T`, `P=A∩[0,T)`, and `D={d<M:T+d∈A}`. For every `0≤t<M`, later points and two new points cannot contribute, so
\[
 r_A(T+t)-r_P(T+t)=2\sum_{a=0}^t1_P(a)1_D(t-a), \tag{37}
\]
and summing gives the exact boundary estimate
\[
 \sum_{t<M}(r_A(T+t)-r_P(T+t))
 =2\sum_{a\in P\cap[0,M)}|D\cap[0,M-a)|
 \le2|P\cap[0,M)|\,|D|. \tag{38}
\]
Suppose `M/T→0`, `A` has the necessary global prefix upper bound in (5), and the inserted block is *locally calibrated* in the sense
\[
 |D|\le C M\sqrt{\log T/T}. \tag{39}
\]
The last bound is an additional hypothesis; it is **not** claimed to follow uniformly on every shrinking interval from (5). Equations (38)--(39) yield
\[
 {1\over M}\sum_{t<M}(r_A(T+t)-r_P(T+t))
 =O\!\left(\sqrt{M/T}\,\log T\right). \tag{40}
\]
Consequently, if the final counts are `c log n+o(log n)` uniformly in this window, then the *frozen* counts already satisfy
\[
 {1\over M\log T}\sum_{t<M}|r_P(T+t)-c\log(T+t)|=o(1). \tag{41}
\]
In particular, one cannot repair a positive fraction of `Θ(log T)` deficits there by a block satisfying (39), and overshoots cannot be deleted at all. More explicitly, if at least `δM` frozen counts are at most `(c−η)log T` and all final counts are at least `(c−e)log T`, with `e<η`, then (38) forces
\[
 |D|\ge {\delta(\eta-e)M\log T\over2|P\cap[0,M)|}. \tag{42}
\]
If the denominator is zero, no such repair is possible. This is a focused no-go for naive narrow-window stitching, not for a preplanned prefix already satisfying (41).

There is also a mass obstruction to tiling a bulk region with **unthinned** native-scale codes. If `M→∞`, `M/T→0`, and a fixed positive proportion of the disjoint `M`-cells in `[T,2T)` each contain a full code of size `S\asymp√(M log M)`, then the block contains at least a constant times `(T/M)√(M log M)` points. Relative to the required `Θ(√(T log T))` mass, this diverges as
\[
 \sqrt{(T/M)(\log M/\log T)}\longrightarrow\infty. \tag{43}
\]
Hence a bulk tiling must thin/dilute the codes or use only a vanishing proportion of cells. Sparse exceptional insertions and macroscopically larger additions are not excluded.

## 7. Verification and remaining gap

`python3 Submission/check_group_encoding_rigidity.py` checks 100,842 reflection identities and 2,401 affine-ruling identities in a small `F_49` analogue with injective color labels. It exhausts its 117,649 ordered pairs, checks all digit carry paths, computes Freiman relation ranks 342/343 over `F_2` and 337/343 over `F_7`, verifies the restricted boundary identity (24) and positive leakage, checks (34)--(36) for three small exponents, and numerically checks (28) in three windows. Separately, Gaussian-integer enumeration at the actual `k=1` parameter sizes verifies 24,964 spike representations at exponent `h=157`; this uses only the code's exact cardinality, not an enumeration of the enormous code. The `F_49` sample is not the asymptotic sign code and its group convolution is not flat; these are finite checks of the identities, not a proof of the limits.

The unresolved construction problem is to control **several** macroscopically separated carry classes and all old--new cross-convolutions in one nested chain, while maintaining Booleanity and the profile (6). The theorems above do not rule out such a construction, an encoding with more substantial thinning or macroscopic additions, or a different finite group code. In particular, none proves nonexistence of an Erdős-66 set.
