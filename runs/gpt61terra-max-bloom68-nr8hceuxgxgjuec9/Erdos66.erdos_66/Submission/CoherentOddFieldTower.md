# Coherent odd-characteristic graph towers and ordinary carries

## Conclusion and scope

The proposed finite-field compatibility can be made rigorous, even with an
explicit consistent sign pattern and a power saving over the requested
\(s^{3/2}\) autoconvolution bound.  However, with base-\(p\) interleaving,
**no mask of this tower can satisfy Erdős 66**.  In fact every such mask
has long intervals on which its ordered ordinary representation counts are
\(O_{p,k_0}(\sqrt{\log n})\), not \(\asymp\log n\).  This remains true
under *any* compatible \(\mathbb F_p\)-linear digit change, even one mixing
the two field coordinates, and for a substantial range of extra graph labels.

The character realization and its Weil estimate below are mathematical
proofs, not Lean formalizations.  `QuadraticCoset.lean` kernel-checks the
coset-intersection lemma and finite union bound; `CoherentGap.lean`
kernel-checks their ordinary-integer counting consequence.  The explicit
finite checks at the end are sanity checks, not asymptotic proofs.
`Spec.lean` is unchanged.  No general solution or disproof of Erdős 66 is
claimed; nonlinear encodings or much larger graph dictionaries are not
ruled out by the slice theorem.

Throughout, representations are ordered and \(\chi(0)=0\).  The target is
\(r_A(n)=(c+o(1))\log n\) for one \(c\ne0\); since \(r_A(n)\ge0\), this
would require \(c>0\).

## 1. Explicit compatible signs and their realization

Fix an odd prime \(p\) and any \(k_0\ge1\).  Work in a fixed algebraic
closure of \(\mathbb F_p\) and put
\[
 k_j=k_0p^{2j},\qquad K_j=\mathbb F_{p^{k_j}},\qquad
 q_j=|K_j|,\qquad s_j=p^j.
\]
Thus \(K_{j-1}\subset K_j\) has odd degree \(p^2\).  In particular,
quadratic characters agree on \(K_{j-1}\): for \(z\ne0\),
\[
 \chi_{K_j}(z)=\chi_{K_{j-1}}(z),\tag{1}
\]
because \(1+q_{j-1}+\cdots+q_{j-1}^{p^2-1}\) is odd.

There are elements \(\beta_j\in K_j\setminus K_{j-1}\) such that, setting
\(E_0=\{0\}\) and
\[
 E_j=\operatorname{span}_{\mathbb F_p}(\beta_1,\ldots,\beta_j),
\]
one has \(1\notin E_j\), \(|E_j|=s_j\), and
\[
 \boxed{\chi_{K_j}\!\left(1+\sum_{i=1}^j a_i\beta_i\right)
        =\prod_{i=1}^j g(a_i)\qquad(a_i\in\mathbb F_p),}\tag{2}
\]
where the *same* sign function \(g:\mathbb F_p\to\{\pm1\}\) is used at
every stage:
\[
 g(0)=1,\qquad
 g(a)=\begin{cases}
 -1,&p=3\text{ or }5,\ a\ne0,\\
 \chi_{\mathbb F_p}(a),&p\ge7,\ a\ne0.
 \end{cases}\tag{3}
\]
The right side of (2) restricts to the previous stage because \(g(0)=1\).
This is a single compatible sign pattern, not a different independent
choice at each level.

To prove the realization, suppose the assertion holds through \(j-1\).
For a candidate \(z\in K_j\), the new character conditions are
\[
 \chi_{K_j}(1+t+r z)=g(r)f_{j-1}(t),\qquad
 t\in E_{j-1},\ r\in\mathbb F_p^*,\tag{4}
\]
where \(f_{j-1}(t)=\chi_{K_{j-1}}(1+t)\).  These are
\(R=(p-1)s_{j-1}\) affine linear polynomials in \(z\).  Their roots
\(-(1+t)/r\) are all distinct: equality with the root for \((t',r')\)
would put \((r'-r)\cdot1\) in \(E_{j-1}\), forcing \(r'=r\) and then
\(t'=t\).

For any prescribed signs, expand
\(2^{-R}\prod_{t,r}(1+\epsilon_{t,r}\chi(1+t+r z))\).
Each nonempty product of its linear factors is squarefree, so the Weil
quadratic-character bound is at most \((d-1)\sqrt{q_j}\) for a product
of \(d\) factors.  The number of solutions outside \(K_{j-1}\) is at least
\[
 \frac{q_j}{2^R}-R\sqrt{q_j}-R-q_{j-1}.\tag{5}
\]
The \(R\) term harmlessly accounts for roots, all of which in fact lie in
\(K_{j-1}\).  The lower bound is positive for every \(j\ge1\), without
increasing \(k_0\): writing \(T=p^j\ge3\), we have \(R<T\),
\(q_j\ge3^{T^2}\), \(q_{j-1}\le\sqrt{q_j}\), \(R\le\sqrt{q_j}\), and
\(3^{T^2/2}>2^T(T+2)\).  Choose such a \(z\) as \(\beta_j\).
It is outside \(K_{j-1}\), so the new span is direct over \(\mathbb F_p\)
and still omits 1.  Equation (1) preserves all old signs.  This proves
(2) inductively.

The outside-field condition also supplies a compatibility detail that mere
nesting does not: for every \(\ell\ge j\),
\[
 E_\ell\cap K_j=E_j.\tag{6}
\]
Peel off the coefficient of \(\beta_\ell\), then of \(\beta_{\ell-1}\),
and so on.  In particular, \(1+t\) and \(2+t\) never vanish for
\(t\in E_j\), since \(p\) is odd and \(1\notin E_j\).

## 2. Power-saving autoconvolution and exact graph formula

For \(f_j(t)=\chi_{K_j}(1+t)\), let
\[
 C_j(h)=(f_j*f_j)(h)=\sum_{t+t'=h}f_j(t)f_j(t')\qquad(h\in E_j).
\]
Put \(L_p=\sum_{h\in\mathbb F_p}|(g*g)(h)|\).  Direct calculation gives
\[
 L_p=\begin{cases}
 5,&p=3,\\
 9,&p=5,\\
 3p-2,&p\ge7,\ p\equiv1\pmod4,\\
 3p-4,&p\ge7,\ p\equiv3\pmod4.
 \end{cases}\tag{7}
\]
For \(p\ge7\), this uses \(g=\chi+\delta_0\) and
\(\sum_x\chi(x)\chi(h-x)=-\chi(-1)\) for \(h\ne0\).  In every case
\(L_p<p^{3/2}\).  Tensor factorization in (2) yields the **exact** bound
\[
 \boxed{\|C_j\|_1=L_p^j=s_j^{\log_p L_p}
       =s_j^{3/2-\eta_p},\qquad
       \eta_p=\tfrac32-\log_pL_p>0.}\tag{8}
\]
For example, \(\eta_3\approx0.0350\).  This proves the desired
\(O(s_j^{3/2}\operatorname{polylog}s_j)\) bound with a power saving,
simultaneously at every stage.

Now define the proposed graphs, with the fixed choice \(\alpha=1\):
\[
 B_j=\bigcup_{t\in E_j}\{(x,x^2/(1+t)):x\in K_j^*\}\subset K_j^2.
\tag{9}
\]
They are nested, and the graphs within \(B_j\) are disjoint because
\(x\ne0\).  Thus \(|B_j|=s_j(q_j-1)\).

For \((u,v)\ne(0,0)\), the **exact** ordered field-addition count is
\[
 \boxed{\begin{aligned}
 r^{\mathrm{field}}_{B_j}(u,v)
 &=s_j^2+\sum_{h\in E_j}C_j(h)\,
       \chi_{K_j}((2+h)v-u^2)\\
 &\quad-2s_j\,\mathbf1_{\{u\ne0,\ v\ne0,\ u^2/v\in1+E_j\}}.
 \end{aligned}}\tag{10}
\]
At \((0,0)\) the count is zero.  Indeed, for denominators
\(a=1+t,b=1+t'\), the equation
\(v=x^2/a+(u-x)^2/b\) has leading coefficient \(a+b=2+t+t'\ne0\)
and discriminant
\(4ab((a+b)v-u^2)\).  Summing its \(1+\chi\) root counts gives the
first line of (10).  If \((u,v)\ne0\), deleting the roots \(x=0\) or
\(u-x=0\) costs exactly the displayed correction: each zero-abscissa
case fixes one denominator and leaves \(s_j\) choices for the other.
At the origin the only root for every denominator pair is \(x=0\), which
is deleted.  Consequently
\[
 \sup_{(u,v)\ne0}\bigl|r^{\mathrm{field}}_{B_j}(u,v)-s_j^2\bigr|
 \le L_p^j+2s_j=o(s_j^2).\tag{11}
\]
The zero-abscissa correction is essential; treating it as \(O(1)\)
would be wrong.  There is also no finite global representation function
on the direct-limit field group: for every fixed nonzero field vector,
the nested counts in (11) tend to infinity, so \(B_\infty\) has infinitely
many field-addition representations of that vector.  Coherence here means
compatible finite stages, not a finite limiting convolution.

## 3. Integer prefixes and the mass-profile mismatch

Choose any ordered \(\mathbb F_p\)-basis \(w_0,w_1,\ldots\) of the union
of the vector spaces \(K_j^2\) such that its first \(2k_j\) vectors span
\(K_j^2\) for every \(j\).  Write a vector as \(z=\sum_i a_iw_i\), with
\(a_i\in\{0,\ldots,p-1\}\), and encode
\[
 I(z)=\sum_i a_i p^i.\tag{12}
\]
This allows arbitrary invertible linear mixing of the two field coordinates,
subject only to compatibility with the field prefixes.  Ordinary interleaving
is the special case \(w_{2i}=(e_i,0)\), \(w_{2i+1}=(0,f_i)\), where
\(e_i,f_i\) are compatible field bases.  Set \(N_j=p^{2k_j}=q_j^2\),
\(S_j=I(B_j)\), and \(S_\infty=\bigcup_j S_j\).  The encoding is consistent.
Moreover (6) ensures the stronger exact prefix property
\[
 \boxed{S_\infty\cap[0,N_j)=S_j.}\tag{13}
\]
For the nontrivial direction, if \((x,y)\in B_\ell\cap K_j^2\), then
\(x,y\ne0\) and its unique label
\(t=x^2/y-1\) belongs to \(E_\ell\cap K_j=E_j\).  Without (6), merely
having \(B_j\subset B_\ell\) would *not* justify (13).

The plain graphs are equidistributed as integer prefixes at these scales.
For any nontrivial additive character of \(K_j^2\), a single complete
graph has Fourier magnitude at most \(\sqrt{q_j}+1\), by the quadratic
Gauss-sum bound (the extra 1 removes \(x=0\)).  An affine digit cylinder
is the average of its characters, and an interval \([0,X)\subset[0,N_j)\)
is a disjoint union of at most \(2k_j(p-1)\) such cylinders.  Hence
uniformly in \(0\le X\le N_j\),
\[
 \left||S_j\cap[0,X)|-
   \frac{s_j(q_j-1)}{q_j^2}X\right|
 \le 2k_j(p-1)s_j(\sqrt{q_j}+1).\tag{14}
\]
In particular, for every fixed \(0<\theta<1\),
\[
 |S_j\cap[0,\theta N_j)|=(\theta+o(1))s_jq_j.\tag{15}
\]
By contrast, if \(r_A(n)\sim c\log n\), the standard Laplace-transform
Tauberian theorem forces
\[
 |A\cap[0,X)|\sim2\sqrt{c/\pi}\,\sqrt{X\log X},\tag{16}
\]
so the lower-half fraction must tend to \(1/\sqrt2\), not \(1/2\).

There is also an elementary obstruction to **all masks**, even without
using the Tauberian theorem.  Suppose along these scales
\(|(A\cap[0,N_j))\setminus S_j|=o(s_jq_j)\), allowing arbitrary deletions
and even a negligible number of additions.  If \(r_A(n)\sim c\log n\),
then, for fixed \(\theta>0\), pair counting and (15) give
\[
 \sqrt{2c k_0\log p\,\theta}
 \le\liminf_j\frac{|A\cap[0,\theta N_j)|}{s_jq_j}
 \le\limsup_j\frac{|A\cap[0,\theta N_j)|}{s_jq_j}
 \le\theta.\tag{17}
\]
The first inequality follows from
\(\sum_{n<X}r_A(n)\sim cX\log X\le |A\cap[0,X)|^2\).
Choosing \(0<\theta<\min(1,2c k_0\log p)\) contradicts (17).
Thus a mask of only \(\asymp\sqrt{k_j}\) equidistributed quadratic
graphs cannot repair the prefix profile.  More generally, even for
independently chosen finite graph dictionaries, masks giving (16) at all
fixed \(\theta\) require the number of complete graphs to be
\(\omega(\sqrt{k_j})\).  The next theorem is stronger for the coherent
subfield encoding.

## 4. A quadratic coset-intersection lemma

Let \(F\subset K\) be *any* finite-field extension of odd characteristic,
let \(d\in K^*\), and suppose at least one of \(d,e,f\) lies outside
\(F\).  Then
\[
 \boxed{\#\{(x,y)\in(e,f)+F^2:x^2=dy\}\le2.}\tag{18}
\]
Thus each quadratic graph meets every non-old affine \(F^2\)-coset in at
most two points, independent of \(|F|\); if \(d\notin F\), the same bound
holds for *every* coset.  This is stronger than a bound for separate
coordinate bases: the direction \((e,f)\) can mix them arbitrarily.  The
lemma uses neither character flatness nor a carry heuristic.

Proof.  Suppose there are three distinct points \((x_i,y_i)\), all in
one coset \((e,f)+F^2\).  Their abscissas are distinct because the graph
is a function.  Every difference \(x_i-x_j\) and \(y_i-y_j\) lies in
\(F\), so both secant slopes below lie in \(F\):
\[
 \frac{y_1-y_2}{x_1-x_2}=\frac{x_1+x_2}{d},\qquad
 \frac{y_1-y_3}{x_1-x_3}=\frac{x_1+x_3}{d}.\tag{19}
\]
Subtracting gives \((x_2-x_3)/d\in F\).  As
\(x_2-x_3\in F^*\), this implies \(d\in F\).  The first equation now
gives \(x_1+x_2\in F\), and \(x_1-x_2\in F\); odd characteristic gives
\(x_1\in F\).  Thus \(y_1=x_1^2/d\in F\), forcing \(e,f\in F\), a
contradiction.  This proves (18).

Consequently, if \(T\subset K^*\) and \(W\subset K^2\) is the union of
\(D\) affine \(F^2\)-cosets other than \(F^2\), then
\[
 \boxed{\#\left(W\cap\bigcup_{d\in T}
       \{(x,x^2/d):x\in K^*\}\right)\le2D|T|.}\tag{20}
\]
For example, the two-coordinate slice of the original interleaving has
\(D=p^2-1\); the next theorem already needs only \(D=p-1\).

## 5. Every compatible mask has a whole low-convolution band

Let \(A\subseteq S_\infty\) be any mask, with no restrictions on how its
points are selected.  At the \(j\)th old scale set
\(F=K_j\), \(K=K_{j+1}\), \(M=N_j\), and \(w=w_{2k_j}\).  The first
new basis vector is allowed to mix the two field coordinates arbitrarily.
The two prefixes are
\[
 [0,M)\longleftrightarrow F^2,\qquad
 [0,pM)\longleftrightarrow F^2+\mathbb F_p w.
\]
The latter is a union of exactly \(p\) affine \(F^2\)-cosets.  By (13)
at level \(j+1\), no later field contributes additional points below
\(pM\).  Applying (20) to the \(p-1\) new cosets and \(s_{j+1}\)
denominators yields
\[
 \boxed{|A\cap[M,pM)|\le2(p-1)s_{j+1}.}\tag{21}
\]
For every \(2M\le n<pM\), both summands in a representation are below
\(pM\), and at least one is at least \(M\).  Charging the ordered pair
to such a summand therefore gives
\[
 \boxed{r_A(n)\le4(p-1)s_{j+1}
        =O_p(p^j)=O_{p,k_0}(\sqrt{\log n})=o(\log n)}\tag{22}
\]
**uniformly over the entire band**.  Thus no such \(A\) can satisfy the
nonzero logarithmic limit.  In `QuadraticCoset.lean`,
`quadraticCosetPoints_card_le_two` and `quadraticCosetFamily_card_le` prove
(18) and (20).  In `CoherentGap.lean`,
`sumRep_le_four_coset_graph_family` combines the finite coset bound with
the ordinary charging inequality, and
`no_nonzero_limit_of_sparse_activeSlices` proves its subsequence
consequence.  These Lean theorems contain no `sorry`; the particular tower,
sign construction, and basis encoding are not formalized there.

The same argument for any fixed number \(r\) of new base-\(p\) digits
bounds \(|A\cap[M,p^rM)|\) by \(2(p^r-1)s_{j+1}\), provided these digits
lie in the next field.  It also survives moderate oversampling: for an
arbitrary coherent graph dictionary with \(T_\ell\cap K_j=T_j\), (22)
becomes \(r_A(n)\le4(p-1)|T_{j+1}|\).  If \(|T_{j+1}|=o(k_j)\) along an
unbounded sequence, even masks of that larger dictionary cannot work.
Conversely, a positive logarithmic lower bound at \(n=2N_j\) forces
\(|T_{j+1}|=\Omega(k_j)\).  Merely multiplying the original
\(\sqrt{k_j}\) labels by polylogarithmic factors does not overcome this
one-digit gap.

### Affine graph translations do not evade the gap

The conclusion is not limited to the common-vertex graphs in (9).  Choose
\(\lambda,\mu,\nu,\rho\in K_0\) with \(\lambda^2+\nu\ne0\), and define
nested translated graph families
\[
 \widetilde B_j=\bigcup_{t\in E_j}
 \left\{(\lambda t+\mu+z,\ \nu t+\rho+z^2/(1+t)):z\in K_j^*\right\}.
\tag{22a}
\]
Their label-weighted field convolution is flat: if each occurrence is
counted with its label, then for *all* \((u,v)\in K_j^2\),
\[
 \widetilde r_j^{\rm lab}(u,v)=s_j^2+O(L_p^j+3s_j).\tag{22b}
\]
Indeed, putting \(h=t+t'\),
\(U_h=u-\lambda h-2\mu\), and \(V_h=v-\nu h-2\rho\), the complete-root
count is
\[
 s_j^2+\sum_{h\in E_j}C_j(h)
   \chi((2+h)V_h-U_h^2).
\]
The character error is at most \(L_p^j\).  For each \(h\), deleting a
single zero parameter costs at most two roots, except when
\(U_h=V_h=0\), which costs \(s_j\).  Since
\((\lambda,\nu)\ne(0,0)\), that exception occurs for at most one \(h\);
the total deletion cost is at most \(3s_j\).  Graphs can overlap, so
(22b) is a **labeled** statement, not an assertion that the set union has
relative error \(o(s_j^2)\).  A point has at most two labels, as follows
from the quadratic in \(t\) below; consequently the union's field count is
between \((1/4-o(1))s_j^2\) and \((1+o(1))s_j^2\) at every target, but
this weaker bound does not imply uniform relative flatness.

Nevertheless every mask of the encoded union
\(\widetilde B_\infty\) still satisfies the low ordinary-sum bound (22).
First, prefixes stabilize: if \((x,y)\in K_j^2\) has a label
\(t\in E_\ell\), then
\[
 (x-\lambda t-\mu)^2-(1+t)(y-\nu t-\rho)=0.\tag{22c}
\]
This is a nonzero quadratic over \(K_j\), with leading coefficient
\(\lambda^2+\nu\).  Since \([K_\ell:K_j]\) is odd, any root in
\(K_\ell\) has degree 1 over \(K_j\); hence \(t\in E_j\) by (6), and
its graph parameter \(z\) is also in \(K_j^*\).  Thus
\(\widetilde B_\ell\cap K_j^2=\widetilde B_j\).

For a non-old \(K_j^2\)-coset, an old label has its vertex
\((\lambda t+\mu,\nu t+\rho)\) in \(K_j^2\), while a new label has
\(1+t\notin K_j\).  After translating by the vertex, the strengthened
lemma (18) gives at most two points per label in either case.  Therefore
(21)--(22) apply unchanged.  This example preserves the discriminant
grouping at the labeled level and the exact prefix consistency, yet it
still cannot produce the required ordinary integer sums.

## 6. What the carry calculation does and does not transfer

Addition of encoded integers is not addition in \(K_j^2\).  For instance,
\(I(w_0)+I((p-1)w_0)=p=I(w_1)\), while the two field vectors sum to
\((0,0)\).  More generally, writing the integer target digits as
\(\nu_h\), an ordinary sum has digit carries \(c_0=0\),
\(c_h\in\{0,1\}\), and equations
\[
 d_h+d'_h+c_h=\nu_h+p c_{h+1}.\tag{23}
\]
For each path the field-sum digits are \(\nu_h-c_h\pmod p\), but the
corresponding field representations must also satisfy the path's digit
inequalities.  The flat total (11) does not estimate those restricted
counts, and summing unrestricted bounds over all carry paths is invalid.
The concrete band (22) shows actual failure, not just a lack of a proof.

There is one useful exact no-carry endpoint.  Put
\(\kappa_j=(p-1)\sum_{i<2k_j}w_i\ne(0,0)\).  Two encoded numbers below
\(N_j\) sum to \(N_j-1\) if and only if their field-vector sum is
\(\kappa_j\): each digit sum must equal \(p-1\), with no carry.  Thus the
**unmasked** compatible tower satisfies
\[
 r_{S_\infty}(N_j-1)
 =s_j^2+O(L_p^j+s_j)
 \sim \frac{\log N_j}{2k_0\log p},\tag{24}
\]
yet (22) gives \(r_{S_\infty}(2N_j)=O(\sqrt{\log N_j})\).  The former
uses (13); a mask need not retain the endpoint count.

Even more directly, at \(n=2N_j\), the digitwise field-vector target in
the next field is \(2w_{2k_j}\ne0\).  Its full field-addition count is
\(s_{j+1}^2+o(s_{j+1}^2)\) by (11), while its ordinary integer count is
\(O(s_{j+1})\) by (22).  Thus field flatness and ordinary flatness are
provably different for this very construction.

One can try to evade (22) by abandoning subfield-aligned prefix bases,
using genuinely nonlinear rearrangements, or adding \(\Omega(k_j)\) new
labels at the next tower stage.  Those changes are not excluded here, but
neither the sign realization nor (11) controls their ordinary carry paths
or their old/new cross-convolutions.  No compatible mask or digit
manipulation achieving \(c\log n+o(\log n)\) for every ordinary integer
is established.

## 7. A positive compatible nonlinear mass repair, and its limitation

Arbitrary nonlinear, prefix-preserving digit permutations can repair the
mass profile, so the preceding theorem should not be read as excluding
*all* possible encodings.  In fact there is a single compatible such
permutation and a mask with the exact Tauberian profile (16), although its
ordinary representation function has infinitely many zeros.

For every \(0<c<\pi/(8k_0\log p)\), set \(D=2\sqrt{c/\pi}\).  Choose
\(A_0\subset2\mathbb N\) with
\[
 |A_0\cap[0,X)|=D\sqrt{X\log X}+O(1).\tag{25}
\]
One explicit construction is to include \(2m\), for all sufficiently
large \(m\), when
\(\lfloor D\sqrt{2(m+1)\log(2m+2)}\rfloor\) exceeds
\(\lfloor D\sqrt{2m\log(2m)}\rfloor\).  The differences are 0 or 1
for large \(m\), and they telescope, giving (25).

Put \(H_0=[0,N_0)\), \(H_j=[N_{j-1},N_j)\) for \(j\ge1\), and let
\(a_j=|A_0\cap H_j|\), \(b_j=|S_\infty\cap H_j|\).  By (13),
\[
 b_j=s_j(q_j-1)-s_{j-1}(q_{j-1}-1)\sim s_jq_j,\qquad
 \frac{a_j}{s_jq_j}\longrightarrow
 D\sqrt{2k_0\log p}<1.\tag{26}
\]
Thus \(a_j\le b_j\) for all sufficiently large \(j\).  Remove the
finitely many points of \(A_0\) lying in exceptional shells to obtain
\(A\).  For every shell choose a permutation \(\pi_j:H_j\to H_j\) whose
image of \(S_\infty\cap H_j\) contains \(A\cap H_j\); this is possible
because of the cardinality inequality.  Their union is one permutation
\(\pi\) of \(\mathbb N\), preserves every \([0,N_j)\), and satisfies
\(A\subseteq\pi(S_\infty)\).  The mask \(A\) still has (16) and is
entirely even, so \(r_A(n)=0\) for every odd \(n\).

The original field flatness can be carried along as a *pulled-back field
operation* under \(\pi\), but it says nothing about ordinary addition
unless the permutation's carry correlations are controlled.  This simple
matching lemma demonstrates both a genuinely compatible nonlinear mass
repair and why mass repair alone does not answer the requested
all-integer convolution problem.

## 8. Checks

`python3 Submission/check_coherent_odd_tower.py` verifies the prime-field
sign formulas and tensor restrictions; checks 872 non-old coset
representatives and 586 two-coordinate slices over small odd fields,
including mixed directions and an \(\mathbb F_9\) subfield; and checks
(10) at all 729 targets over \(\mathbb F_{27}\), including 78 nonzero-root
corrections.  It also verifies the translated labeled formula on 2,187
targets for three choices of affine shifts.  The first actual tower stage
for \(p=3,k_0=1\) is constructed in \(\mathbb F_{3^9}\): the unshifted
new early integers are exactly \(\{40,50,68,76\}\), the ordinary count at
\(18\) is zero, and the full field count at the digitwise target
\((2\beta_1,0)\) is eight.  The translated example with vertex \((t,0)\)
has the same old prefix and no new point below 27.  The script also checks
(10) on 17 larger-field targets and checks the no-carry endpoint.  These
finite computations illustrate but do not prove the general theorem.
