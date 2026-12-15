# Erdős 66: carry identities and obstructions to compatible templates

## Status

No set satisfying Erdős 66 is constructed here, and no general disproof is
claimed. The results below are conditional necessary conditions and rigorous
obstructions to specified construction schemes. In particular, the flat
finite cyclic examples, even if available as assumed in the question, do not
by themselves solve the prefix problem. `Spec.lean` is unchanged.

All representation functions here count **ordered** pairs. Put

\[
r_A(n)=\#\{(a,b)\in A^2:a+b=n\}.
\]
Suppose, for deriving necessary conditions, that
\(r_A(n)=(c+o(1))\log n\), where necessarily \(c>0\). Every limiting assertion
in Sections 1--3 is conditional on this hypothesis.

## 1. The forced density of every prefix

Let \(A(x)=|A\cap[0,x]|\) and \(F(t)=\sum_{a\in A}e^{-ta}\). Since
\(F(t)^2=\sum_n r_A(n)e^{-tn}\) and
\(\sum_{n\ge1}(\log n)e^{-tn}\sim t^{-1}\log(1/t)\),

\[
 F(t)\sim\sqrt c\,t^{-1/2}\sqrt{\log(1/t)} \qquad(t\downarrow0).
\]
The Laplace-transform Tauberian theorem gives the **constant**, not merely an
order of magnitude:

\[
 \boxed{A(x)\sim 2\sqrt{c/\pi}\,\sqrt{x\log x}.}\tag{1}
\]

One can also see the needed special case directly from the continuity theorem
for Laplace transforms. For
\(\mu_M=(M\log M)^{-1/2}\sum_{a\in A}\delta_{a/M}\),

\[
 \int e^{-sx}\,d\mu_M(x)
 =\frac{F(s/M)}{\sqrt{M\log M}}\longrightarrow\sqrt{c/s}.
\]
After exponential tilting, these are transforms of finite measures, so
\(\mu_M\) converges vaguely to

\[
 d\mu(x)=\sqrt{c/\pi}\,x^{-1/2}\,dx \quad(x>0).\tag{2}
\]
This proves (1) and, for every fixed \(0\le u<v\),

\[
 \frac{|A\cap[uM,vM)|}{\sqrt{M\log M}}
 \longrightarrow 2\sqrt{c/\pi}\,(\sqrt v-\sqrt u).\tag{3}
\]
In particular, for each fixed block index \(i\ge0\), if
\(B_i=\{b<M:iM+b\in A\}\),

\[
 |B_i|\sim 2\sqrt{c/\pi}\,(\sqrt{i+1}-\sqrt i)\sqrt{M\log M}.
\tag{4}
\]
Thus \(|B_1|/|B_0|\to\sqrt2-1\), and in particular
\(|B_0\setminus B_1|\ge(2-\sqrt2-o(1))|B_0|\). The first two templates
cannot be close in relative cardinality; closeness of *bulk* blocks at large
indices is a different matter. Formula (4) is for each **fixed** \(i\), not
a uniform short-interval estimate for indices growing with \(M\).

## 2. Cyclic-flat sets cannot be actual prefixes

Let \(B=A\cap[0,M)\) and

\[
 Q_M(t)=\#\{(a,b)\in B^2:a+b\equiv t\pmod M\},\qquad 0\le t<M.
\]
The following finite identities are exact:

\[
 \sum_{t=0}^{M-1}Q_M(t)=|B|^2,\qquad
 Q_M(M-1)=r_A(M-1).\tag{5}
\]
The second holds because two digits below \(M\) cannot sum to \(2M-1\).
Consequently, by (1),

\[
 \frac1M\sum_t Q_M(t)\sim \frac{4c}{\pi}\log M,
 \qquad Q_M(M-1)\sim c\log M.\tag{6}
\]
Already (6) says that no exact prefixes along an unbounded sequence can have
\(Q_M(t)=\lambda_M+o(\log M)\) uniformly, **for any choice** of constants
\(\lambda_M\). This applies to all cyclic constructions, not just graphs.

There is a stronger macroscopic shape. The restriction of (2) to \([0,1]\),
followed by convolution on the circle, gives, for \(0<\alpha<\beta<1\),

\[
 \frac1{M\log M}\sum_{\alpha M\le t<\beta M}Q_M(t)
 \longrightarrow
 c\int_\alpha^\beta\left(2-\frac4\pi\arctan\sqrt u\right)\,du.\tag{7}
\]
Indeed, the no-wrap density is
\((c/\pi)\int_0^u[x(u-x)]^{-1/2}dx=c\), and the wrap density is

\[
 \frac c\pi\int_u^1[x(1+u-x)]^{-1/2}dx
 =c\left(1-\frac4\pi\arctan\sqrt u\right).
\]
In (7), the values are **averaged over macroscopic intervals**; it does not
claim pointwise convergence of \(Q_M(\lfloor uM\rfloor)\). The limiting density
approaches \(2c\) as \(u\downarrow0\) and \(c\) as \(u\uparrow1\). Combining
this with (5),

\[
 \boxed{\liminf_{M\to\infty}\frac{1}{\log M}
 \inf_{\lambda\in\mathbb R}\max_{0\le t<M}|Q_M(t)-\lambda|
 \ge \frac c2.}\tag{8}
\]
Thus even a perfect finite cyclic template cannot be installed as the prefix
at infinitely many scales with \(o(\log M)\) cyclic error. One must instead
build prefixes with the non-flat shape (7), or use cyclic templates only in
suitable *interior blocks*.

The incompatibility is robust, for **arbitrary** cyclic-flat sets, not just
polynomial graphs. Let \(C_M=A\cap[0,M)\), and let \(B_M\subset[0,M)\) be
any sets whose cyclic self-convolutions satisfy
\(\max_t|Q_{B_M}(t)-\lambda_M|=o(\log M)\), for arbitrary constants
\(\lambda_M\). Put \(D_M=|C_M\triangle B_M|\). Then

\[
 \boxed{D_M\ge(\sqrt2-1-o(1))|C_M|,\qquad
        D_M\ge(\tfrac12-o(1))|B_M|.}\tag{8a}
\]
To prove this, if \(|B_M|\gg\sqrt{M\log M}\) and \(h\) is any fixed
nonzero integer, the exact Fourier identity gives

\[
 \left|\sum_{b\in B_M}e^{-2\pi i h b/M}\right|^2
 =|\widehat{Q_{B_M}}(h)|
 \le M\max_t|Q_{B_M}(t)-\lambda_M|=o(|B_M|^2).\tag{8b}
\]
Thus the normalized \(B_M\)'s are equidistributed on the circle. To use
this when no size is assumed, observe that failure of either inequality in
(8a) on a subsequence would make \(|B_M|\) comparable to \(|C_M|\), so
(8b) applies. Compare lower-versus-upper imbalances in \([0,M/2)\): (3)
gives \((\sqrt2-1)|C_M|+o(|C_M|)\) for \(C_M\) and \(o(|B_M|)\) for
\(B_M\), proving the first bound. On \([0,M/4)\) versus its complement,
\(C_M\)'s imbalance is \(o(|C_M|)\), whereas \(B_M\)'s is
\(-|B_M|/2+o(|B_M|)\), proving the second. Changing one point changes an
imbalance by at most one.

### A universal fluctuation floor

An independent all-scale estimate applies to **every** \(A\subset\mathbb N\)
and every \(c>0\), with no cyclic-template assumption:

\[
 \boxed{\limsup_{n\to\infty}
 \frac{|r_A(n)-c\log n|}{\sqrt{\log n}}\ge\sqrt c.}\tag{8c}
\]
`UniversalFluctuations.md` proves the stronger weighted mean-square bound
\((1-s)\sum_n(r_A(n)-c\log(n+2))^2s^n\ge c\log(1/(1-s))
-O_c(\sqrt{\log(1/(1-s))})\). The proof uses Parseval for
\(F(z)=\sum_{a\in A}z^a\) and the identity
\(\sum_{n\ge0}H_{n+1}z^n=-\log(1-z)/(z(1-z))\); the Boolean equality
\(1_A^2=1_A\) is essential. This floor is much smaller than \(\log n\),
so it does not settle the original problem. Conversely,
`FractionalWitness.md` gives one globally compatible sequence
\(b_n\in[0,1]\) with \((b*b)(n)=H_{n+1}\) exactly, hence \(\log n+O(1)\).
It is not Boolean; no rounding with uniform \(o(\log n)\) error is known here.

## 3. Exact block identities and the end-of-block compatibility test

For arbitrary \(A\), modulus \(M\), and block digits \(B_i\), write for
\(0\le t<M\)

\[
 L_{ij}(t)=\#\{(u,v)\in B_i\times B_j:u+v=t\},\quad
 H_{ij}(t)=\#\{(u,v)\in B_i\times B_j:u+v=t+M\},\quad
 Q_{ij}=L_{ij}+H_{ij}.
\]
For \(k\ge0\) the exact carry decomposition is

\[
 r_A(kM+t)=\sum_{i=0}^k L_{i,k-i}(t)
           +\sum_{i=0}^{k-1}H_{i,k-1-i}(t).\tag{9}
\]
For \(k\ge1\), pairing the carry and no-carry terms yields

\[
 r_A(kM+t)=L_{0k}(t)+\sum_{i=0}^{k-1}Q_{i,k-1-i}(t)+E_k(t),
 \quad
 E_k(t)=\sum_{i=0}^{k-1}\bigl(L_{i+1,k-1-i}(t)-L_{i,k-1-i}(t)\bigr).
 \tag{10}
\]
In general \(|E_k(t)|\le\sum_i |B_{i+1}\triangle B_i|\). Later we use a
much better bound when the changes are entire sparse graphs.

At \(t=M-1\), there is no carry. In particular,

\[
 r_A(M-1)=L_{00}(M-1),\qquad
 r_A(2M-1)=2L_{01}(M-1).\tag{11}
\]
An Erdős 66 set must therefore satisfy
\(L_{01}(M-1)=(c/2+o(1))\log M\) while
\(L_{00}(M-1)=(c+o(1))\log M\). Since a deleted second-block digit can
remove at most one reflected ordered representation,

\[
 \boxed{|B_0\setminus B_1|\ge(c/2-o(1))\log M.}\tag{12}
\]
This is independent of the earlier no-go theorem for global independent
mixed-radix products. In `CarryBlocks.lean`, (11), its exact finite deletion
inequality, and the weaker explicit eventual bound \((c/5)\log M\) are proved
in Lean without `sorry`.

## 4. What the proposed slow-block estimate would require

Take an odd prime \(p\), put \(M=p^2\), fix \(\gamma\in\mathbb F_p^*\), and
encode the graph

\[
 G_h=\{x+p\langle\gamma x^2+\alpha_hx+\beta_h\rangle_p:0\le x<p\},\tag{13}
\]
where \(\langle\cdot\rangle_p\) is the representative in \([0,p)\).
These are actual subsets of the cyclic group \(\mathbb Z/p^2\mathbb Z\); the
base-\(p\) carry is not ignored. For every two graphs and every cyclic residue,
the cross-representation count is at most 4: after fixing the carry from the
low digit, each of the two possible carry cases is a quadratic equation with
leading coefficient \(2\gamma\).

Suppose \(B_i=\bigcup_{h\in S_i}G_h\), with \(s_i=|S_i|\). Graphs may
intersect. Since changing a graph can affect a cross count by at most 4 per
partner graph, (10) implies

\[
 \left|r_A(kM+t)-\sum_{i=0}^{k-1}Q_{i,k-1-i}(t)\right|
 \le 4s_0s_k+4\sum_{i=0}^{k-1}|S_{i+1}\triangle S_i|s_{k-1-i}.\tag{14}
\]
This estimate is uniform in \(t\), including ordinary carries and cyclic wrap.

For a concrete bookkeeping model, take one nested dictionary
\(S_i=\{1,\ldots,s_i\}\) and
\(s_i=\lfloor T/\sqrt{i+1}\rfloor\). If, *hypothetically*,
\(Q_{ij}(t)=s_i s_j+O(\varepsilon s_i s_j)\) uniformly for the pairs in
(10), then for \(1\ll k\ll T^2\)

\[
 r_A(kM+t)=\pi T^2+
 O\!\left(T^2k^{-1/2}+T\sqrt{k}+\varepsilon T^2\right).\tag{15}
\]
To check the constants, use
\(\sum_{i=0}^{k-1}[(i+1)(k-i)]^{-1/2}=\pi+O(k^{-1/2})\),
rounding error \(O(T\sqrt k)\), and
\(\sum_i(s_i-s_{i+1})s_{k-1-i}=O(T^2/\sqrt k+T\sqrt k)\).
If \(T^2=(c/\pi)\log M\), these *hypotheses* would yield
\(r_A(n)\sim c\log n\) on the corresponding block window. However, the
cross-flatness hypothesis is false for this common-curvature graph model,
as the next section proves. Also, the trial \(s_i\) is not the forced
fixed-\(i\) prefix profile (4): when overlaps are negligible, the required
count is \(s_i\sim2T(\sqrt{i+1}-\sqrt i)\), with \(s_0\sim2T\) rather than
\(T\). Equation (15) is an estimate under an unavailable hypothesis, not an
all-scale construction.

`VariableCurvatureWindow.md` proves a realizable variant: for each \(c>0\),
\(0<\kappa<1\), and sufficiently large odd prime \(p\), varying-curvature
graphs with stepwise-constant offsets give a genuine finite window
\(T^\kappa p^2\lesssim n\lesssim T^{2-\kappa}p^2\) with uniform error
\(O((\log p)^{1-\kappa/128})\), where \(T^2=(c/\pi)\log(p^2)\). Its exact
zeroth template cannot be a true prefix, even after \(o(|B_0|)\) edits, by
Section 6 below. The window estimate therefore does not claim an all-scale
solution.

## 5. An all-scale obstruction for common-curvature graph blocks

For \(t=py\), with \(y\in\mathbb F_p\), write \(\chi\) for the quadratic
character, with \(\chi(0)=0\). The exact cyclic two-graph identity is

\[
 \begin{aligned}
 Q_{hg}(py)={}&1+\chi\bigl(8\gamma y+d_{hg}\bigr)
 -\mathbf1_{y=\beta_h+\beta_g+1}
 +\mathbf1_{y=\beta_h+\beta_g},\\
 d_{hg}={}&(\alpha_h-\alpha_g)^2-8\gamma(\beta_h+\beta_g+1).
 \end{aligned}\tag{16}
\]
All expressions on the right are in \(\mathbb F_p\). To derive it, for a
nonzero low digit \(x\) the other digit is \(-x\), their integer sum has
carry 1, and the high-digit equation is
\(2\gamma x^2+(\alpha_h-\alpha_g)x+\beta_h+\beta_g+1-y=0\).
The two indicator terms remove its spurious \(x=0\) root and restore the
actual zero-carry \(x=0\) case. This explicitly accounts for both carries.

### 5a. Nested dictionaries: actual holes, not just a large error

Let \(s_i=\lfloor T/\sqrt{i+1}\rfloor\), \(S_i=[1,s_i]\),
\(T^2=O(\log p)\), and let \(k\to\infty\). At target block \(k\),
only graph pairs belonging to blocks with indices summing to \(k\) or
\(k-1\) can occur. At least one block index is at least
\(\lfloor(k-1)/2\rfloor\), so the number of distinct **unordered** graph
pairs involved is at most

\[
 s_0s_{\lfloor(k-1)/2\rfloor}
 =O(T^2/\sqrt{k})=o(\log p).\tag{17}
\]
For \(d\) distinct shifts \(D\subset\mathbb F_p\), the number of \(y\) with
\(\chi(8\gamma y+d')=-1\) for every \(d'\in D\) is at least

\[
 p/2^d-(d/2)\sqrt p-d.\tag{18}
\]
This follows by expanding \(2^{-d}\sum_y\prod_{d'\in D}(1-\chi(8\gamma y+d'))\),
using the Weil bound \((j-1)\sqrt p\) for a product of \(j\) distinct
linear factors, and subtracting at most \(d\) roots. For \(d=o(\log p)\),
(18) is \(p^{1-o(1)}\); we can additionally avoid every exceptional value
\(\beta_h+\beta_g\). Thus (16) makes **every** relevant graph-pair cyclic
count zero. By (9),

\[
 \boxed{\text{there exists }y\in[0,p)\text{ with }
 r_A(kp^2+py)=0.}\tag{19}
\]
This remains true with overlaps between graphs, and needs no slow-change
estimate. Hence a family of these exact first-block templates at infinitely
many scales cannot be an Erdős 66 set.

### 5b. Even rotating the graph identities slowly does not fix this curvature

The preceding hole relies on a single nested dictionary. A more general
oscillation obstruction covers changing graph identities too.

Assume \(p\to\infty\), all the graphs used in the first \(k+1\) blocks have
one common nonzero \(\gamma\), and their total number is \(p^{o(1)}\). Let
\(W_k=\sum_{i=0}^{k-1}s_i s_{k-1-i}\). Suppose for constants \(0<a<C<\infty\)

\[
 a\log p\le W_k\le C\log p,\qquad
 s_0s_k+\sum_{i=0}^{k-1}|S_{i+1}\triangle S_i|s_{k-1-i}=o(\log p).
 \tag{20}
\]
Then for some fixed \(\eta>0\) and all large \(p\), two residues \(y_+,y_-\)
satisfy

\[
 |r_A(kp^2+py_+)-r_A(kp^2+py_-)|\ge\eta\log p.\tag{21}
\]
If \(k\) is, for instance, polylogarithmic in \(p\), (21) contradicts the
uniform \(o(\log n)\) error required at these two integers. Thus the
carry-pairing idea cannot solve the problem using only slowly changing
**common-curvature** graphs at representation level \(\Theta(\log p)\),
even when graph identities are refreshed.

Proof of (21). Except at \(p^{o(1)}\) values of \(y\), the cyclic sum in
(10) is exactly a weighted graph-pair sum. Indeed, two distinct graphs in
(13) intersect in at most one point; for each intersection point and each
partner graph, at most one \(y\) can yield low target digit zero. Discard
those values and the finitely many indicator exceptions in (16). The sum
then has the form

\[
 W_k+\sum_{d\in D}w_d\chi(8\gamma y+d),\qquad
 w_d\ge0,\quad \sum_d w_d=W_k,\quad |D|\le W_k\le C\log p.\tag{22}
\]
Choose the \(h=\min(|D|,\lfloor\log p/(4\log2)\rfloor)\) largest weights.
Their total is at least \(\delta_C W_k\) for some \(\delta_C>0\). By the
same character-sum expansion as (18), for either prescribed sign there are
\((1+o(1))p/2^h\) nonexceptional \(y\) on which all these \(h\) characters
have that sign. For any other shift, its average on that set is \(o(1)\):
expanding the conditioning product bounds its unnormalized sum by
\(O(h\sqrt p+p^{o(1)})\), whereas \(p/2^h\ge p^{3/4}\). Consequently (22)
has values at least \(\delta_CW_k-o(W_k)\) above and below \(W_k\). Apply
(14) and (20) to obtain (21).

The same argument with a single block is a finite-scale corollary: for any
union \(B\) of \(s\) distinct graphs of the form (13), if
\(1\le s^2\le C\log p\), then the cyclic self-convolution has oscillation at
least \(\eta_C s^2\) for large \(p\). Thus even the finite cyclic-flat
hypothesis is unavailable for this *restricted common-curvature* family.

This does **not** rule out varying curvatures: then the coefficient of \(y\)
in the discriminant can have either quadratic character, and coincident
shifts may acquire opposite signed weights and cancel. Nor does it rule out
other finite-field graph models or different radix encodings. There is no
conflict with a cyclic-flat construction using a broader graph family.

## 6. Complete polynomial graphs cannot be close to a true prefix

This obstruction allows **varying curvatures**. Let \(p\to\infty\), \(M=p^2\),
fix a degree bound \(d\), and take distinct nonconstant polynomials
\(P_h\in\mathbb F_p[X]\) of degree at most \(d<p\). Let

\[
 B=\bigcup_{h=1}^{s}\{x+p\langle P_h(x)\rangle_p:x\in\mathbb F_p\},
 \qquad 1\le s,\quad s=o(p/d).
\]
Deleting \(x=0\) from any graphs changes the following estimates only by
\(O(s)\). Complete polynomial graphs are equidistributed in every fixed
macroscopic interval:

\[
 \frac{|B\cap[0,\theta M)|}{|B|}
 =\theta+O\!\left(\frac{d\log p}{\sqrt p}+\frac{ds}{p}\right)
 \qquad(0<\theta<1).\tag{23}
\]
For one graph, completion of an interval character sum and the Weil bound
for \(\sum_x e_p(tP_h(x))\) give
\(\#\{x:P_h(x)\in I\}=|I|+O(d\sqrt p\log p)\), uniformly in the
polynomial and interval. A partial final high-digit fiber costs at most
\(d\). Distinct graphs meet at at most \(d\) points, so inclusion-exclusion
loses at most \(d\binom{s}{2}\). These facts prove (23). There is also an
obstruction that does not use Tauberian theory: a uniformly distributed
prefix makes the ratio of pair sums below \(\theta M\) and below \(M\) tend
to \(\theta^2\), whereas \(r_A(n)\sim c\log n\) forces the ratio \(\theta\).

By contrast, (3) forces an Erdős 66 prefix to have lower-half fraction
\(1/\sqrt2\), not \(1/2\). For \(C=A\cap[0,M)\), the same half- and
quarter-interval imbalance argument as in (8a) gives

\[
 |C\triangle B|\ge(\sqrt2-1-o(1))|C|,\qquad
 |C\triangle B|\ge(\tfrac12-o(1))|B|.\tag{24}
\]
No cyclic-flatness assumption is needed here: (23) supplies the required
uniform distribution directly. For the error terms, use both
\(|B|\le|C|+|C\triangle B|\) and its reverse. Thus an old prefix cannot be
made compatible with such a new full-graph template by \(o(|B|)\) edits.
Even if the early
block is discarded in the carry-pairing estimate, cross sums between its
arbitrary frozen contents and new graph blocks still require new control;
the graph-pair bound (14) no longer applies to that interface.

### 6a. A frozen-prefix resonance, even with the correct mass profile

For a nonzero \(a\in\mathbb F_p\), put
\(G=\{x+p\langle ax^2+\eta\rangle_p:1\le x<p\}\). Its reflection in
\(\mathbb Z/p^2\mathbb Z\) is another complete quadratic graph,

\[
 H=-G=\{x+p\langle-ax^2-\eta-1\rangle_p:1\le x<p\}.\tag{24a}
\]
If a frozen prefix \(C\) contains \(H\) and any later block \(B_i\) contains
\(G\), then, exactly,

\[
 Q_{C,G}(0)=p-1,\qquad r_A((i+1)p^2)\ge2(p-1)\quad(i\ge1).\tag{24b}
\]
The second inequality counts the pairs \((p^2-g,ip^2+g)\) and their
reversals. `CarryBlocks.lean` proves its general cross-count version. In
particular any true solution must obey the necessary reflection cap

\[
 |B_i\cap(M-C)|\le(c/2+o(1))\log((i+1)M)\quad(i\ge1),\tag{24c}
\]
where \(C=A\cap[0,M)\), \(M-C=\{M-x:x\in C,\ x>0\}\), and the limit is
along any sequence with \((i+1)M\to\infty\).

This cannot be dismissed as merely a wrong macroscopic profile. For every
fixed \(c>0\), `PrefixResonance.md` proves the existence of frozen prefixes
\(C\) with the **correct** mass profile (3), \(r_C(n)=O_c(\log M)\) for
all \(n<M\), and \(H\subset C\). In fact \(H\) can be added to a prefix
with that profile while changing all its old counts by only \(o(\log M)\).
Nevertheless (24b) gives a spike of size \(p-1\gg\log M\) against \(G\).

With \(T=\sqrt{(c/\pi)\log M}\) and fixed \(0<\delta<1\), the same
argument works for an entire predetermined union \(G\) of
\(s\le T^{1-\delta}\) distinct non-opposite-curvature graphs: one can plant
its reflection in the prefix with the same old-count guarantee, then
\(Q_{C,G}(0)=|G|\sim sp\), despite the average being only
\(|C||G|/M\sim2Ts=o(\log M)\). This includes each predetermined bulk
block of the varying-curvature window. The construction is not shown to
satisfy the Erdős 66 asymptotic on the old range; it proves that the mass
profile and coarse old bounds do not by themselves control the old/new
interface. Adaptive avoidance or stronger cross-correlation hypotheses might
still work.

## 7. A genuinely prefix-compatible binary graph, and why it fails

Let \(K_j=\mathbb F_{2^{k_j}}\subset K_{j+1}\) with
\(k_j\mid k_{j+1}\), and choose compatible ordered \(\mathbb F_2\)-bases.
Write field elements by their coordinates \(x_i,y_i\), and interleave

\[
 I(x,y)=\sum_{i\ge0}(2x_i+y_i)4^i.
\]
Then \(I(x,y)<4^{k_j}\) iff both field elements lie in \(K_j\). Given any
\(T\subset\bigcup_jK_j\), define the infinite set

\[
 A_T=\{I(x,x^3+\beta):x\in\bigcup_jK_j,\ \beta\in T\}.
\]
This is a genuine compatible construction at *all* tower scales:
\(x^3\in K_j\) for \(x\in K_j\), so

\[
 A_T\cap[0,4^{k_j})
 =\{I(x,x^3+\beta):x\in K_j,\ \beta\in T\cap K_j\}.\tag{25}
\]
The graphs in (25) are disjoint. Their number can be chosen of order
\(\sqrt{k_j}\), even with the leading constant needed for (1), by admitting
new \(\beta\)'s only at later stages. Nevertheless each complete graph has
exactly half its points in the lower half of the interval, since the top bit
is a coordinate of the freely varying \(x\). Hence for every nonempty prefix

\[
 \frac{|A_T\cap[0,4^{k_j}/2)|}{|A_T\cap[0,4^{k_j})|}=\frac12,
\]
whereas (1) forces the limit \(1/\sqrt2\). Therefore **no choice of \(T\)**
solves Erdős 66 in this model. The same obstruction applies to disjoint
complete graphs of any subfield-preserving polynomial, and to bounded-degree
distinct graph families whose total overlaps are negligible.

If the other coordinate is placed in the top interleaved bit, the free
coordinate's top bit instead selects the two intervals
\([M/4,M/2)\cup[3M/4,M)\); the forced proportion is
\((1+\sqrt2-\sqrt3)/2\ne1/2\), so swapping the order does not help.

Finally, characteristic-two field addition is XOR, not ordinary addition:

\[
 a+b=(a\mathbin{\mathrm{xor}}b)+2(a\mathbin{\mathrm{and}}b).\tag{26}
\]
Uniform control of the XOR sum alone gives no control of the joint carry
term. In fact in any exponent-two group, \(r_B^{\oplus}(0)=|B|\), while its
mean is \(|B|^2/|G|\), so a sparse set at Erdős-66 density cannot have a flat
XOR self-convolution. This does not by itself exclude ordinary sums: the
integer doubling map spreads the diagonal over many outputs. As a small
example, \(\{0,1,2\}\) and its XOR translate \(\{0,1,3\}\) in four binary
states have the same XOR convolution, but their cyclic sum convolutions are
respectively \((2,2,3,2)\) and \((3,2,2,2)\).

## 8. Singer sets and m-sequences: compatibility is by decimation

For \(q=2^k\), the Singer group
\(G_q=\mathbb F_{q^3}^*/\mathbb F_q^*\) has order
\(v=q^2+q+1\). Its trace-zero set \(D_q\) has size \(q+1\) and

\[
 r_{D_q-D_q}(0)=q+1,\qquad r_{D_q-D_q}(g)=1\quad(g\ne0).\tag{27}
\]
This is a **difference** identity, not uniformity of \(D_q+D_q\).

For \(Q=q^r\), the field inclusion induces \(G_q\to G_Q\). Its kernel is
\(\mathbb F_{q^{\gcd(3,r)}}^*/\mathbb F_q^*\). Thus the map is injective
only when \(3\nmid r\); if \(3\mid r\), it is trivial. When \(3\nmid r\),
restriction of relative trace gives a genuine algebraic nesting,
\(D_Q\cap\iota(G_q)=\iota(D_q)\). But, writing \(V=Q^2+Q+1\) and choosing
cyclic generators, the subgroup is represented by multiples of \(V/v\):
old exponents map as

\[
 n\longmapsto (V/v)u n\pmod V,\qquad (u,v)=1,\tag{28}
\]
not as the initial integer prefix \(0,1,\ldots,v-1\). Relabeling those
subgroup elements into an initial interval destroys the cyclic-addition
interpretation unless carries are handled separately.

Similarly, for \(\beta\in\mathbb F_{2^k}\subset\mathbb F_{2^{rk}}\),

\[
 \operatorname{Tr}_{2^{rk}/2}(\beta^n)
 =(r\bmod2)\operatorname{Tr}_{2^k/2}(\beta^n).\tag{29}
\]
An odd extension preserves the old m-sequence only on the decimated subgroup
positions; an even extension makes this restriction zero. Neither identity
provides the required ordinary-prefix extension.

## 9. Verification and remaining challenge

* `lake env lean Submission/CarryBlocks.lean`,
  `lake env lean Submission/FiniteCompactness.lean`, and `lake build Submission`
  succeed without warnings or admitted proofs in the companion results. The
  root `Submission.lean` imports the partial results, not `Submission.Spec`.
  This formalizes the finite end identities, the cyclic prefix identities (5),
  the conditional implication (12) with the explicit coefficient \(c/5\),
  the frozen-prefix injection behind (24b)--(24c), and the compactness
  criterion (30). The Tauberian, Fourier fluctuation, character-sum,
  probabilistic, and field arguments in these notes are mathematical proofs,
  not Lean proofs.
* `python Submission/check_all_scale_obstructions.py` checks 26,460 arbitrary
  block/carry cases, 8,120 cyclic Fourier cases, 36 exact fractional
  coefficients, 2,100 instances of (16), 902 union-with-overlap cases,
  8,448 varying-curvature parent cases, and 4,232 shifted-kernel cases; it
  also checks a varying-curvature prefix, exact nested binary prefixes, a
  small Singer tower, and the reflection spike \(p=101\), \(|G|=294\),
  \(r_A(51005)=588\). It exhibits \(p=10007\), \(k=10\), \(y=5\) with an
  exact representation hole at \(n=1001450525\). These computations are
  sanity checks, not proofs of the limiting statements.

For a precise all-scale target, a solution with a given \(c>0\) exists if
and only if there are a fixed onset \(n_0\ge2\) and one nonnegative envelope
\(\varepsilon(n)\to0\) such that, for every horizon \(N\), some Boolean
prefix \((x_0,\ldots,x_N)\) satisfies

\[
 \left|\sum_{j=0}^n x_jx_{n-j}-c\log n\right|
 \le\varepsilon(n)\log n\quad(n_0\le n\le N).\tag{30}
\]
The converse direction is Kőnig's lemma on the finitely branching tree of
compatible Boolean prefixes. The finite window (W1) has an onset depending
on \(p\) and tending to infinity, so it does not establish (30).

A remaining route would have to assemble the non-flat prefix mass (2)--(4)
using templates whose cross-convolution phases can cancel, while preserving
old digits exactly and controlling the carry errors in (10) for *all*
scales. Varying curvature, non-uniform graph domains, or more general
correlated encodings evade the specific no-go results above; no uniform
all-scale estimate or compatible extension lemma for them is established here.
