# Factorial blocks: unconditional Fourier projections and the dependency barrier

## Outcome

The factorial residue density and the proposed full block discrepancy remain **unproved**. The following gives an unconditional, adaptive-block estimate for any common small set of multiplicative Fourier modes. It does not assume that the previous support is independent of the factorial sequence. It does not control the full spectrum, and a concrete factorial-dependent test set shows why a uniform-in-support completion is false. No change was made to `Spec.lean`.

Let `p` be an odd prime, `q=p-1`, `F_n=n! (mod p)` for `0<=n<=q`, and `G=F_p^*`. All intervals of indices below are contained in `[1,q]`. A block may be chosen after examining the whole word; all estimates are deterministic and uniform over the choices. Put `U_I(chi)=sum_{n in I} chi(F_n)` for a nonprincipal multiplicative character `chi`.

## 1. A uniform estimate for disjoint adaptive blocks

**Proposition.** For every `1<=H<p` and every family of pairwise disjoint intervals `I_j` of lengths at most `H`, uniformly in every nonprincipal multiplicative character `chi`,

\[
 \sum_j |U_{I_j}(\chi)|^2
 \ll p\log^2(2H)+H^3\sqrt p\,\log(2p)\log(2H).             \tag{1}
\]

The implicit constant is absolute, including uniformity in the order of `chi`.

**Proof.** For a dyadic length `L=2^k<=H`, consider all full intervals `I_m=[mL+1,(m+1)L]` contained in `[1,q]`, `0<=m<M=floor(q/L)`. For `1<=s<t<=L`,

\[
 \chi(F_{mL+t})\overline{\chi(F_{mL+s})}
 =\chi\!\left(\prod_{u=s+1}^t(mL+u)\right).
\]

The polynomial on the right has degree `d=t-s`, distinct linear roots modulo `p`, and is not a power of the order of `chi`. The mixed multiplicative/additive Weil bound and completion of `[0,M)` give, uniformly in all the parameters,

\[
 \left|\sum_{m=0}^{M-1}\chi\!\left(\prod_{u=s+1}^t(mL+u)\right)\right|
 \ll d\sqrt p\log(2p).
\]

Indeed, every completed mixed sum is `O(d sqrt(p))`, and the `L^1` norm of the finite Fourier transform of an interval is `O(p log(2p))`. Expanding the square and using `sum_{s<t}(t-s)=O(L^3)` yields

\[
 \sum_{m<M}|U_{I_m}(\chi)|^2
 \ll p+L^3\sqrt p\log(2p).                                \tag{2}
\]

Every interval of length at most `H` decomposes into at most two aligned dyadic intervals of each scale, hence at most `O(log(2H))` intervals total. Cauchy--Schwarz bounds its squared sum by `O(log(2H))` times the sum of the squared dyadic pieces. For pairwise disjoint `I_j`, the dyadic pieces used at a given scale are distinct; summing (2) over scales proves (1). This holds simultaneously for all possible adaptive partitions. □

## 2. What this proves for the actual previous supports

Let `S_j` be *any* subsets of `G`, including the true factorial previous supports, and define

\[
 c_{j,\chi}=\frac1q\sum_{a\in S_j}\overline{\chi(a)},\qquad
 U_{j,\chi}=U_{I_j}(\chi).
\]

Parseval gives

\[
 \sum_{\chi\ne1}|c_{j,\chi}|^2
 =\frac{|S_j|}{q}\left(1-\frac{|S_j|}{q}\right)\le\frac14. \tag{3}
\]

For any set `T` of `K` nonprincipal characters, the same `T` for all blocks (but otherwise chosen arbitrarily, even after seeing the whole sequence and partition), Cauchy and (1) yield

\[
 \sum_j\left|\sum_{\chi\in T}c_{j,\chi}U_{j,\chi}\right|^2
 \ll K\left[p\log^2(2H)+H^3\sqrt p\log(2p)\log(2H)\right]. \tag{4}
\]

This is an unconditional estimate on a piece of the *actual* discrepancy, with coefficients determined by the actual past. In particular, with

\[
 H=\lfloor p^{1/6}\rfloor,\qquad K=o(p^{1/6}/\log^2p),
\]

(4) is `o(pH)`. No independent-set or random-support averaging occurs.

For the full Fourier expansion, counting block entries with multiplicity,

\[
 \sum_{n\in I_j}{\bf1}_{S_j}(F_n)-\frac{|I_j||S_j|}{q}
 =\sum_{\chi\ne1} c_{j,\chi}U_{j,\chi}.                   \tag{5}
\]

Equation (4) does **not** bound the remaining `q-1-K` modes, whose coefficients and phases are correlated with the same factorial word.

As a concrete structured-test corollary, fix a character `chi` of order `d`, and let each `S_j` be an arbitrary union of fibers of `chi`; the chosen unions can vary adaptively. Their Fourier expansions have only the `d` powers of `chi`. For the set of block values `B_j={F_n:n in I_j}` and the normalization in the question,

\[
 \sum_j\left(|B_j\cap S_j|-\frac{|I_j||S_j|}{p}\right)^2
 \ll d p\log^2p+H^3+H/p                                   \tag{6}
\]

when `H=floor(p^(1/6))`. Consequently this is `o(pH)` whenever `d=o(p^(1/6)/log^2p)`. To justify the set and denominator corrections, for gap `1<=r<H`, the collision equation `F_n=F_{n+r}` is the nonzero degree-`r` polynomial equation `prod_{u=1}^r(n+u)=1`; thus the total number of within-block duplicate entries is at most `H(H-1)/2`. Their squared correction sums to `O(H^3)`. Replacing `q` by `p` contributes at most `|I_j|/p` per block and squared total `O(H/p)`.

The coset corollary does not apply to the genuine macroscopic previous supports. In fact, (1) and Cauchy, by partitioning `[1,M]` into intervals of length at most `floor(p^(1/6))`, give uniformly over nonprincipal `chi` and all `M<=q`

\[
 \left|\sum_{n=1}^M\chi(F_n)\right|\ll p^{11/12}\log p.    \tag{7}
\]

For fixed `d` and every `epsilon p<=M<=(1-epsilon)p`, expansion in powers of a character of order `d` shows that each of its `d` fibers contains `M/d+o(p)` factorial *occurrences*. Thus `S_M={F_n:1<=n<=M}` meets every fiber, but is not all of `G` since `|S_M|<=M<q`; it is not a union of those fibers. The same conclusion holds uniformly for orders `d=o(p^(1/12)/log p)`.

## 3. Two exact barriers to completing the Fourier argument

### A single dependent set can have large block discrepancy

Set `M=floor(q/2)` and `S={F_1,...,F_M}`. Take the `L=floor(M/H)` consecutive length-`H` blocks contained in `[1,M]`, where `H=o(sqrt(p))`. For every block, `B_j` is contained in `S`, while `s=|S|<=M<=p/2`. Let `e_j=H-|B_j|`. The fixed-gap root bound gives `sum_j e_j<=H(H-1)/2=o(p)`. Therefore

\[
 \sum_{j<L}\left(|B_j\cap S|-\frac{H|S|}{p}\right)
 \ge\frac{LH}{2}-\frac{H(H-1)}2=(1/4-o(1))p.
\]

By Cauchy,

\[
 \sum_{j<L}\left(|B_j\cap S|-\frac{H|S|}{p}\right)^2
 \ge(1/8-o(1))pH.                                         \tag{8}
\]

So the desired `o(pH)` estimate cannot hold uniformly even for one fixed set `S` chosen as a natural function of the factorial sequence. The displayed `S` is **not** the true previous support for those earlier blocks, so (8) is not a counterexample to the desired factorial discrepancy. Combined with (4), it proves that the omitted high-frequency Fourier tail can actually contribute `Omega(pH)` for dependent test sets; controlling any `o(p^(1/6)/log^2 p)` common modes does not remove that obstacle.

A related invalid randomization is to multiply the entire word by a uniformly random `z in G`: both the current block and the past support acquire the same factor, so their intersection is unchanged. In Fourier space, the coefficient of `zS` acquires `conj(chi(z))` and the block sum acquires `chi(z)`; these phases cancel exactly.

### A different character in each block defeats modewise bounds

Put `H=floor(log(q)/(2 log(8)))`. For *any* list of `h<=H` group elements `g^{a_1},...,g^{a_h}`, compare the `q` points `({ka_i/q})_i`, `0<=k<q`, in `8^h` boxes. Since `q>8^h`, two points occupy one box. Their nonzero difference supplies a character `chi` with `Re chi(g^{a_i})>=1/sqrt(2)` for all `i`. Thus after observing each of the `N~q/H` length-`H` factorial blocks, one can choose a different nonprincipal `chi_j` with

\[
 \sum_j |U_{I_j}(\chi_j)|^2\ge(1/2-o(1))pH.              \tag{9}
\]

Nevertheless (1) is `o(pH)` for each *fixed* character at this `H`, uniformly in that character. Thus even selecting one frequency per block is not controlled by the common-frequency estimate. The construction uses the current block to choose `chi_j`, and (9) does not establish a large discrepancy for the real previous support.

## 4. Wilson reflection: exact restrictions but no density determination

Wilson gives `F_n F_{q-n}=(-1)^(n+1)`. For the actual multiplicities `r(a)=#{1<=n<=q:F_n=a}`, reflection in the quotient by sign yields the exact relation

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1})\qquad(a\in G).            \tag{10}
\]

To see the endpoint, first count indices `0,...,q`; reflection bijects the two sides. Removing index `0`, whose value is `1`, removes the same contribution from both sides.

Outside the `O(1)` exceptional elements satisfying `a^2=+1` or `a^2=-1`, the orbit `{a,-a,a^{-1},-a^{-1}}` has four elements and cannot contain exactly one occupied residue. Nevertheless (10), mean multiplicity one, and the two parity involutions do not fix the density. For example, on every generic orbit the counts `(2,0,1,1)` in this order have total four and occupy three elements. They split into even- and odd-reflection-invariant parts `(1,0,0,1)` and `(1,0,1,0)`. This is a self-dual occupancy pattern of density `3/4`, **not a factorial word**. Conversely, if `X,Y,Z,W` are independent `Poisson(1/2)`, the pattern `(X+Z,Y+W,Y+Z,X+W)` satisfies (10) and has `Poisson(1)` marginals, compatible with density `1-1/e`. Reflection alone therefore neither proves nor disproves the target.

### A stronger nonfactorial model: permutation, Wilson, and every gap bound

The explicit construction in `CostasObstructions.md` also rules out deriving the block criterion from Wilson, permutation of the multipliers, and the polynomial *collision-count* bounds alone. For `q=4r`, `t=2r` and additive residues modulo `q`, set `S_0=0`,

\[
 S_{2k+1}=k\quad(0\le k<r),\qquad S_{2k}=t-k\quad(1\le k\le r),
\]

`S_q=t`, and `S_{q-i}=(i+1)t-S_i` for `1<=i<t`. The midpoint also satisfies this relation. The first-half increments `v_i=S_i-S_{i-1}`, reduced modulo `t`, are `0,t-1,2,t-3,...,1`, a complete transversal, while `v_{q+1-i}=v_i+t`. Thus the `q` increments permute `Z/qZ`. The only equal-prefix pairs in `1,...,q` are `S_1=S_{q-1}` and `S_{2k+1}=S_{q-2k}` for `1<=k<r`; their gaps `q-2` and `q-4k-1` are distinct. Consequently every gap has at most one collision, and the image has exactly `3q/4` elements.

For infinitely many primes `p=q+1`, let `x_n=g^{S_n}` for a primitive root `g`. These synthetic words have multiplier permutation, `x_1=1`, Wilson's exact reflection, and all fixed-gap collision bounds `c_d<=d`, but image density `3/4`. For every partition into `N<=Cp/H` blocks with `H=o(sqrt(p))`, (11) below and Cauchy give

\[
 \liminf_{p\to\infty}\frac{\sum_jD_j^2}{pH}
 \ge\frac{(1/e-1/4)^2}{C}>0.
\]

The internal duplicate error is `O(H^2)=o(p)`, and the limiting endpoint differs by `1/e-1/4` from the ideal recurrence. Thus **no choice of adaptive partition** can rescue the desired estimate for this model. It is not the factorial sequence: the numeric order of its multipliers differs, and even lag-one Costas fails (the multiplier-log differences at positions `2` and `t-1` are both `3`).

## 5. The block criterion implies a stronger full-prefix law

For a partition with boundaries `b_j`, let `s_j` be the true prefix-support size, `h_j=b_{j+1}-b_j`, `D_j=|B_j cap S_j|-h_j s_j/p`, and `e_j=h_j-|B_j|`. The exact recurrence is

\[
 s_{j+1}=(1-h_j/p)s_j+h_j-D_j-e_j.                         \tag{11}
\]

If `N<=Cp/H` and `H=o(sqrt(p))`, the short-gap bound gives `sum e_j=o(p)`. Iterating (11), using Cauchy, and interpolating within a block show

\[
 \sup_{0\le t\le1}
 \left|\frac{|\{F_n:1\le n\le\min(q,\lfloor tp\rfloor)\}|}{p}
       -(1-e^{-t})\right|
 \le \sqrt{C\,\frac{\sum_jD_j^2}{pH}}+O(H^2/p+H/p+1/p).   \tag{12}
\]

Thus the proposed squared-discrepancy bound would prove the whole macroscopic occupancy trajectory, not merely its value at `t=1`. This is a deterministic consequence, not an unconditional proof of the required small discrepancy.
