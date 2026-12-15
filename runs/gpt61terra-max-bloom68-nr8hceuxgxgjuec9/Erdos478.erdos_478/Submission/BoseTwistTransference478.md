# A mean-preserving Bose obstruction to exceptional-twist transference

## Scope

This is a **synthetic countermodel**, not an estimate for the ordered factorials.  It strengthens the obstruction in `ExceptionalTwistTransference478.md`: it has the correct twist average not just globally but on **every** multiplicative coset, a uniform all-twist character bound stronger than the available factorial bound, and a uniform all-twist fibre bound stronger than the known factorial bound.  It also satisfies every fixed-gap degree bound `c_d(1)<=d` at the exceptional twist.  Nevertheless its exceptional collision count is of the maximal known order `q^(3/2)`, and its exceptional support is only `O(sqrt(q))`.

The construction lives on an infinite sequence of abstract cyclic groups of orders `q=2(ell^2-1)`, for odd primes `ell`.  Whenever `p=q+1` is prime it can be represented by actual nonzero field elements; this happens, for example, for `ell=7,11,13,17,43`.  It is **not known here** whether this produces infinitely many prime fields.  It also fails the actual *all-twist* gap-two polynomial bound and the full Costas property.  Thus it does not disprove any factorial assertion; it shows precisely why the numerical order `1,2,...,p-1`, not just these averaged and singleton constraints, remains necessary.  `Submission/Spec.lean` was not edited.

## 1. A simultaneous theorem

Let `ell>=5` be an odd prime, `K=ell-1`, `T=ell^2-1`, `q=2T`, and write `e_q(x)=exp(2 pi i x/q)`.  An additive word `s_0,...,s_q` in `Z/qZ` has increments `v_i=s_i-s_(i-1)`.  For a twist parameter `u in Z/qZ`, let

\[
 F_u(n)=s_n+un,\quad r_u(x)=\#\{1\le n\le q:F_u(n)=x\},\quad
 C_2(u)=\sum_x{r_u(x)\choose2}.
\]

For `s|q`, the parameter coset `u=b mod s` corresponds, when `q=p-1` and `g` is primitive, to the multiplicative coset `g^b (F_p^*)^s` under `a=g^u`.

**Theorem.** For every sufficiently large `ell` there is such a word with all of the following properties simultaneously, with absolute implied constants.

1. `v_1=0`, the `v_i` form a permutation of `Z/qZ`, and
   \[
   v_{q+1-i}=v_i+T,\qquad s_n+s_{q-n}=(n+1)T.             \tag{1}
   \]
   These are the multiplier-permutation and exact Wilson identities.
2. At the exceptional twist `u=0`, for every `1<=d<q`,
   \[
   c_d(0):=\#\{1\le n\le q-d:s_n=s_{n+d}\}\le d,\quad
   C_2(0)=\tfrac12K^3+\tfrac14K^2+3K
      \sim\frac{q^{3/2}}{4\sqrt2},                         \tag{2}
   \]
   and `|{s_1,...,s_q}|=11K/2`.
3. Uniformly in every divisor `s|q` and every coset `b mod s`,
   \[
   \boxed{\quad
   \frac{s}{q}\sum_{u\equiv b\,({\rm mod}\ s)} C_2(u)
   =\frac{q-1}{2}+O\!\left(s\tau(q)q^{3/4}\sqrt{\log(2q)}\right).
   \quad}                                                   \tag{3}
   \]
   Thus, on the entire infinite abstract family, this is stronger than the factorial coset-mean error `O(s tau(q)^2 q^(9/10))`.  It has the same asymptotic mean on **every** coset where that factorial error is `o(q)`.
4. The character and fibre estimates hold uniformly:
   \[
   \boxed{\quad
   \sup_{1\le k<q,\ \alpha\in\mathbb R}
      \left|\sum_{n=1}^q e_q(ks_n)e^{2\pi i\alpha n}\right|
      \ll q^{3/4}\sqrt{\log(2q)},\qquad
   \max_{u,x}r_u(x)\ll q^{1/2}\log(2q).
   \quad}                                                   \tag{4}
   \]
5. With `rho_d(w)=#{1<=n<=q-d:s_(n+d)-s_n=w}`, the total all-target gap energy has optimal order:
   \[
     \sum_{d=1}^{q-1}\sum_{w\in\mathbb Z/q\mathbb Z}\rho_d(w)^2
     \le 40q^2.                                            \tag{4a}
   \]

In particular the first bound in (4) is stronger than the actual uniform `O(p^(7/8))` real-frequency factorial bound, and the second is stronger than the actual uniform `O(p^(2/3))` fibre bound.  Yet, for every fixed `k>=1`,

\[
 \mathbb E_u\bigl|C_2(u)-q/2\bigr|^{2k}
 \ge q^{-1}|C_2(0)-q/2|^{2k}\gg_k q^{3k-1},               \tag{5}
\]

so the `o(q^(2k-1))` criterion needed to remove every exceptional twist fails very strongly.  In fact, the `4K` fibres of size `K/2` in the exceptional histogram give `C_j(0) asy_j q^((j+1)/2)` for each fixed `j>=2`.  Hence for every fixed `j>=4`, even the **raw twist average** obeys `E_u C_j(u) >>_j q^((j-1)/2)`, much larger than the Poisson prediction `q/j!`.

The exact all-twist factorial degree bound is *not* among the retained properties.  For `ell>=11`, a particular twist of this word has more than two gap-two collisions.  Thus even (2) is only the gap-degree condition at `u=0`; (3)--(4) are nevertheless uniform in `u`.

## 2. Bose set and word construction

Let `theta` generate `F_(ell^2)^*`, and define residues modulo `T` by

\[
 B_z=\log_\theta\!\left(\frac{\theta+z}{\theta}\right),
 \qquad z\in F_\ell,\qquad H=(\ell+1)\mathbb Z/T\mathbb Z.
\]

Then `B_0=0`, `|H|=K`, all ordered nonzero differences of the `B_z` are distinct, and

\[
 (B-B)\setminus\{0\}=(\mathbb Z/T\mathbb Z)\setminus H,\quad
 B\cap H=B\cap(-B)=\{0\}.                                \tag{6}
\]

For example, equality of `(theta+x)/(theta+y)` and `(theta+x')/(theta+y')` with `x!=y` gives `x-y=x'-y'` and `xy'=x'y` by comparing the coefficients of `1,theta`, hence `(x,y)=(x',y')`.  A nontrivial ratio is not in `F_ell^*`; counting then gives (6).  Consequently, for every nonprincipal character `psi` of `Z/TZ`,

\[
 \left|\sum_{z\in F_\ell}\psi(B_z)\right|^2
 =\ell-\sum_{h\in H}\psi(h)\in\{1,\ell\}.                 \tag{7}
\]

Randomly choose a bijection `z -> b_z` from `F_ell^*` to `B\{0}`, set `b_0=0`, and independently choose signs `sigma_z in {0,1}` for `z!=0`, with `sigma_0=0`.  Use representatives `0<=b_z<T`.  Define the first half of the word by

\[
 s_0=s_1=0,\qquad
 s_{1+(a-1)\ell+j}=b_{aj\bmod\ell}+(a+\sigma_{aj\bmod\ell})T
 \quad(1\le a\le K,\ 1\le j\le\ell).                    \tag{8}
\]

The values are taken modulo `q`.  Put `J=1+K ell`, and let
`(w_0,...,w_(K-1))=(0,K-1,1,K-2,2,...,K/2)` in `Z/KZ`.  For `1<=j<K`, set `s_(J+j)=(ell+1)w_j`.  Thus `J+K-1=T` and `s_T=T/2`.  Finally set

\[
 s_{q-n}=(n+1)T-s_n\pmod q\qquad(0\le n<T).               \tag{9}
\]

For every choice of the random bijection and signs, these definitions are consistent and have (1).  Indeed, modulo `T`, the increments from indices 2 through `J` run over all ordered nonzero `B`-differences once: `a` and `j` enumerate every ordered pair of distinct elements of `F_ell`.  The filler increments run over all nonzero elements of `H`, and `v_1=0`.  The reflected half supplies the other lift modulo `2T` of every increment.

Moreover, **the entire equality relation on the prefixes at `u=0` is independent of the bijection and signs**.  Within the first block, and within its reflected block, equality requires the same label `z`, where the common sign cancels.  Across these blocks, (6) forces `z=0`; between a block and the filler, (6) again forces `z=0`.  All zero-label and filler values are unchanged.  The reference labelling therefore has exactly the same fixed-twist collisions and support as every random labelling.

For that reference labelling, the explicit gap count and histogram are proved in Section 6 of `MultidimensionalLargeSieve478.md`.  Briefly, for `d<T`, write the zero-target gap count as `A(d)+F(d)+Z(d)`, for within-block, filler, and cross-block pairs.  The direct row count gives

\[
\begin{array}{ll}
 A(d)=d-1\ (d<\ell\text{ odd}),\quad A(d)=0\ (d<\ell\text{ even}),
 & A(\ell)=K,\\
 A(\ell+v)\le\ell-2\ (v\text{ even}),\quad
 A(\ell+v)\le2v-2\ (v\text{ odd}),
 & A(d)\le2K\ (d\ge2\ell),
\end{array}                                                \tag{10}
\]

for `1<=v<ell`.  Also `F(d)<=1`, supported on odd `3<=d<=2ell-7`; `Z(d)<=K/2+1`, is zero for `d<2ell-4`, and on `[2ell-4,3ell-4)` is nonzero only at `2ell-4`, where it is 1.  These inequalities give `c_d(0)<=d`; for `d>=T` this is the trivial bound `c_d(0)<=q-d<=d`.  The quotient nonzero targets contribute `4K` fibres of multiplicity `K/2`; the zero quotient and filler give the remaining stated histogram.  This yields (2) and the support size `11K/2`.

The proof of the all-target energy bound (4a) in Section 6 of that note also applies to **every** relabelling and choice of signs here.  It first reduces targets modulo `T`, which can only increase energy.  For a nonzero quotient target, the Bose difference and sum uniqueness determine at most two pairs of labels, and the row-index equation has at most two solutions, giving core multiplicity at most 16.  The sole exception is gap `d_*` in (13), with `K` distinct targets of core multiplicity at most `K+16`; quotient target zero has core multiplicity at most `3K`.  The `2K` positions outside the two full core blocks contribute at most `8qK^2` to their own squared energy.  Thus the detailed calculation there gives `34qK^2+16q^2+2K(K+16)^2<=40q^2`.  These arguments use only the Sidon properties of the *set* `B`, not which label was assigned which element; the lifts and signs disappear on reducing modulo `T`.

The construction is not the actual factorial word.  Specifically, for every `1<=a<K/2`,

\[
 s_{J+2a}-s_{J+2a-2}=\ell+1.                               \tag{11}
\]

Since `ell+1` is even, some twist satisfies `2u=-(ell+1) mod q` and has at least `K/2-1>2` gap-two collisions when `ell>=11`.  The actual factorial equation `a^2(n+1)(n+2)=1` has at most two roots for **every** twist.  Also the two reversed triples of labels in rows `a=1` and `a=K` give a repeated lag-one multiplier difference, so the full Costas property fails.

## 3. Expected coset averages

All random choices below are the label bijection and signs in (8).  A nonzero label appears in exactly `2K` positions in the two main blocks; at most `4K` observed positions are special, meaning zero-label or outside those blocks.

For a pair at gap `d`, character orthogonality on the coset `u=b mod s` gives

\[
 \mathbb E_{u\equiv b\ (s)}
  {\bf1}_{F_u(n+d)=F_u(n)}
 =\frac1q\sum_{\substack{k\bmod q\\q\mid kds}}
   e_q\!\left(k(s_{n+d}-s_n+db)\right).                  \tag{12}
\]

The principal terms, summed over the `q(q-1)/2` pairs, give `(q-1)/2`.  There are `gcd(ds,q)<=s gcd(d,q)` characters in (12).

Suppose both endpoints have **different nonzero labels**.  If `k` is odd, averaging the independent signs gives zero.  If `k=2h` is nonzero and even, the two assigned Bose elements are a uniform ordered distinct pair.  By (7), the absolute value of their two-character average is `O(1/ell)`: its numerator is a product of two Bose character sums, plus a diagonal correction of size at most `K`, divided by `K(K-1)`.  This remains true for either sign of either endpoint.

Pairs with a special endpoint contribute at most `O(ell)` pairs at each fixed gap.  The same is true for pairs whose endpoints have the **same nonzero label**, except at the single gap

\[
 d_*:=\ell^2+\ell-4,\qquad
 \gcd(d_*,q)\le2(\ell-3).                                 \tag{13}
\]

Here is the count.  In one block, for fixed `d` there are at most two row differences; for each starting row the equation `aj=a'j'` determines at most one `j`, except the impossible positive-gap same-row case.  Across the two blocks, equality of the labels means `aj=a'j'` and the gap fixes `a+a'` up to at most two possibilities and fixes `j+j'`.  For each row `a`, this determines `j` unless `a+a'=ell` and `j+j'=ell`; the latter is exactly `d=d_*`.  At `d_*` use the trivial `O(q)` pair count and the gcd bound in (13).

Using `sum_(d<=q) gcd(d,q)<=q tau(q)` in (12), the preceding estimates imply, **uniformly in every coset**,

\[
 \left|\mathbb E_{\pi,\sigma}\frac{s}{q}
       \sum_{u\equiv b\ (s)} C_2(u)-\frac{q-1}{2}\right|
 \ll s\ell\tau(q).                                         \tag{14}
\]

Here `pi` denotes the random bijection, not the number pi.

## 4. Simultaneous concentration and uniform fibres

Changing one observed value `s_n` changes a coset-averaged collision count by at most `2s tau(q)`: for each gap there are at most two affected pairs and their collision probability is at most `gcd(ds,q)/q`.  Swapping two labels in `pi` changes at most `4K` observed values; flipping one sign changes at most `2K`.  Expose the random permutation and then the signs.  In the permutation exposure, couple two choices by one transposition.  Azuma's inequality therefore gives

\[
 \Pr\!\left(\left|\overline C_{s,b}-\mathbb E\overline C_{s,b}\right|>X\right)
 \le 2\exp\!\left(-cX^2/(s^2K^3\tau(q)^2)\right).          \tag{15}
\]

There are at most `sum_(s|q)s<=q tau(q)<=q^2` parameter cosets.  With a sufficiently large absolute constant in `X=Cs K^(3/2) tau(q) sqrt(log(2q))`, a union bound and (14) prove that (3) holds for all of them with probability tending to 1.

For a nonprincipal `k`, the expected real-frequency sum in (4) is `O(ell^(3/2))`: odd `k` kills every nonzero label by its random sign, and even `k` has one-label average `O(ell^(-1/2))` by (7).  The special indices cost `O(ell)`.  A label transposition or sign flip changes this sum by `O(K)`, so the same exposure gives an `O(K^(3/2) sqrt(log q))` deviation uniformly on a grid of `O(q^2)` frequencies and all `q-1` nonprincipal `k`.  The derivative in `alpha` is `O(q^2)`, so this grid approximates every real frequency within `O(1)`.  This proves the first part of (4), simultaneously with (3).

For the fibre bound, fix a twist `u`, a target `x`, and all signs.  For each nonzero label `z` and possible assigned Bose element `b`, let `A_(z,b)` be the number of the `2K` positions of label `z` which would hit `x`.  Each row sum satisfies `sum_b A_(z,b)<=2K`, because the value at any one position is an injective function of the assigned `b`.  Set `a_(z,b)=A_(z,b)/(2K)` and `Y_z=a_(z,pi(z))`; then `0<=Y_z<=1` and `sum_(z,b)a_(z,b)<=K`.  For `j<=K/2`, expanding the elementary symmetric function and using the uniform injection gives

\[
 \mathbb E e_j(Y_1,\ldots,Y_K)
 \le \frac{K^j}{j!(K)_j}\le\frac{2^j}{j!}.                \tag{16}
\]

If `sum Y_z>=2j`, then `e_j(Y)>=(j^j/j!)`, because the sum remaining after selecting `h` indices is at least `sum Y_z-h`.  Hence

\[
 \Pr\!\left(\sum_zY_z\ge2j\right)\le(2/j)^j.            \tag{17}
\]

Take `j=ceil(4 log(2q))`.  A union bound over all `q^2` twists and targets gives `o(1)` failure probability, even conditional on arbitrary signs.  The special positions add at most `4K`, so `max_(u,x) r_u(x)=O(K log q)`.  Intersecting the three high-probability events yields one word satisfying the theorem.

## 5. Verification and interpretation

`sage Submission/check_bose_twist_transference_478.sage` checks the explicit Bose identities, arbitrary relabelling/sign invariance of the complete equality relation, permutation and Wilson reflection, the gap bounds at `u=0`, the gap-two failure at another twist, the exceptional-gap count, exact coset-root identities, and character/fibre statistics on seven finite examples.  It also exhausts all `4! 2^4=384` words at `ell=5` and independently checks their averaged collision counts against the local two-label formula in all 24 cosets of indices `1,2,3,4,6,8`.  At `ell=11`, where `p=241` is prime, the synthetic word has support 55 and `C_2(1)=555`; the actual factorial word has support 146 and `C_2(1)=141`.  These finite checks do not prove the asymptotic assertions; the proof above is the probabilistic existence argument.

Together with the separate **all-prime** synthetic construction in `ExceptionalTwistTransference478.md`, this shows two complementary obstructions: one applies on every large prime but violates the actual target-1 gap-two bound; the present stronger model retains every such target-1 bound and all the displayed averaged/spectral controls, but is only known to form an infinite abstract cyclic family and fails all-twist gap degree/full Costas.  Neither construction bounds `C_2(1)` for the true factorial word.  The missing input must distinguish the genuine ordered multiplier sequence, or exploit some other actual arithmetic structure not retained here.
