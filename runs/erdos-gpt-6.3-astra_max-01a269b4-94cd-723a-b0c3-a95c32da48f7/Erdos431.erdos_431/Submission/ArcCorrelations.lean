import Submission.Compression

/-!
# The remaining signed denominator problem

The quantitative requirements here involve only scalars. The cube argument
in `Submission.PrimeCube` addresses the simultaneous-frequency part of the
construction, not the entire `DistinctArcs` condition.
-/
namespace Erdos431
open Finset Real Chaos
open scoped Pointwise
noncomputable section

def shifted (r N L t : ℕ) (D : ℕ → ℝ) (a : ℕ) (j : Fin t) : ℝ :=
  (arcs (r^2) N L D (a + N/t*j)).re

private theorem arcs_real (R N L : ℕ) (D : ℕ → ℝ) (i : ℕ) :
    ((arcs R N L D i).re:ℂ) = arcs R N L D i := by
  have h (q : ℕ) : (arc N L q i).im = 0 := by simp [arc,Complex.im_sum]
  apply Complex.ext
  · simp
  · simp [arcs,Complex.im_sum,h]

/-- Sufficient scalar bounds on the Möbius pairing and products at distinct shifts. -/
def DistinctArcs : Prop :=
  ∀ m n M : ℕ, ∃ r z : ℕ, M ≤ r ∧ M ≤ z ∧ 0 < r ∧
    ∀ T, Packet z T → ∀ b : ℕ, 0 < b →
    let t := ∏ p ∈ T, p
    let ρ := 2 * (2/3:ℝ)^(z^2)
    ∃ (D : ℕ → ℝ) (N L d : ℕ) (ε δ : ℝ),
      0 < L ∧ N = 100*r^4*L ∧ (∀ q ∈ Icc 1 (r^2), q ∣ N) ∧ b ∣ N ∧ t ∣ N ∧
      0 < bias (r^2) D ∧ 0 < d ∧ 0 < δ ∧ ρ ≤ 1 ∧
      Correlations (shifted r N L t D) N (2^d) ε ∧
      ((4*(↑(2^d:ℕ):ℝ)*ρ)^(2^d) + ε * (t:ℝ)^(2*2^d)) * (2*t) ≤ δ^(2*2^d) ∧
      (2*N*δ^3*momentCost r N m*momentCost r N n)^2 * (log r)^3 <
        (log 2/16 * (strength r D * N)^2)^3

theorem DistinctArcs.estimate (h : DistinctArcs) : ArcEstimate := by
  intro m n M
  obtain ⟨r,z,hr,hz,hr',ht⟩ := h m n M
  refine ⟨r,z,hr,hz,hr',fun T hT b hb U V hu hv ↦ ?_⟩
  obtain ⟨D,N,L,d,ε,δ,hL,hN,hq,hb',hd,hbias,h₀,hδ,hρ,hc,h₁,h₂⟩ := ht T hT b hb
  obtain ⟨e,he,he',hh⟩ := compression hT.pos h₀ hδ hu hv rfl hρ hc h₁
  refine ⟨D,N,L,e,hL,hN,hq,hb',hd,hbias,?_,he,?_⟩
  · unfold Strong
    refine lt_of_le_of_lt ?_ h₂
    have hn : 0 ≤ log r := log_nonneg (by exact_mod_cast hr')
    have hm (a : ℕ) : 0 ≤ momentCost r N a := by unfold momentCost; positivity
    have hi : 0 ≤ ∑ i ∈ range N, (e i)^3 := sum_nonneg fun i _ ↦ pow_nonneg (he i) _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (mul_nonneg (mul_nonneg hi (hm m)) (hm n))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he' (hm m)) (hm n)) 2)
      (pow_nonneg hn _)
  · intro a ha F G hF hG
    have ht := hh a ha F G hF hG
    rw [sum_range]
    simpa only [shifted,arcs_real] using ht

theorem DistinctArcs.no_decomposition (h : DistinctArcs) :
    ¬ ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
      (A+B : Set ℕ) =ᶠ[Filter.cofinite] {n | n.Prime} := h.estimate.cancellation.disproof

end
end Erdos431

/-
Mathematical notes on DistinctArcs. The proof in these notes is informal;
only the reduction above and the individually stated auxiliary results
have been checked in Lean. Sections 4 and 5, concerning the consequences of
a decomposition, are omitted here because they are formalized above.

# On the inverse Goldbach problem — a proposed argument

This is a mathematical proof draft, not a Lean certificate. Throughout, the constants in O, ≪, ≫ are absolute unless explicitly allowed to depend on the putative summands. Averages on finite groups and the circle use probability measure. Write e(t)=exp(2πit). The Möbius function is μ.

**Claim.** The primes, even after finitely many changes, are not the sum of two infinite subsets of the nonnegative integers.

The plan is to test the cross sums with a signed function supported on very short arcs about reduced fractions. At every sufficiently large prime the test has a prescribed Fourier coefficient, by the formula for Ramanujan sums. The signs are *not* the Möbius function. We construct a test sequence with positive Möbius correlation by iterating a convolution on dilates. A key point is to get a good quantitative dependence on the number of forms in the uniformity estimate for this sequence. We give details of that step first.

## 1. A dilation lemma

On G=ℤ/N, N prime, put e_N(a)=e(a/N), and use normalized Fourier transform with negative sign. For b:G→ℂ let ∆_t b(x)=b(x)overline{b(x+t)}; for a vector of increments use iterated ∆. Use the Gowers norms defined by U^j(b)^{2^j}=E_{x,t}∆_t b(x), with j increments. Use D for the ordinary alternating difference of an additive function, i.e. sign (−1)^{|ω|} at corner ω. For functions of l variables D_k denotes a **box** difference, with one step k_i in each of the l separate variables. Write ω*k for componentwise multiplication. We will use elementary Gowers identities, finite Fourier analysis, the polynomial Balog–Szemerédi–Gowers theorem and the Plünnecke–Ruzsa inequality.

**Lemma.** There is an absolute C such that, for s≥3, writing A_s=exp(C s²), the following holds. Let 0<δ<1, log P≥A_s(1+log(1/δ)), log N≥A_s log P. Suppose M is integral with N/(500P)≤M≤N/(10P), and f is 1-bounded supported in [1,M] in G. Define, using ordinary integers,

    F(n) = −(1/log N) ∑_{P≤p≤2P prime, p|n} f(n/p),  1≤n≤2PM,

and zero off this interval (with f extended by zero outside its support). If U^s(F)≥δ then U^{s−1}(f)≥P^{−A_s}.

Here and below log is natural. F is 1-bounded by counting the distinct prime divisors. All the constants in the proof below are independent of s. Write l=s−2. Prior to the elimination argument, call a positive fraction **large** if its negative log is at most 2^{O(l)}(1+log(1/δ)). The absolute constant in this convention may increase a bounded number of times.

### Selecting a graph

By the Fourier identity for U²,

    E_{h∈G^l} ∑_ξ |widehat(∆_h F)(ξ)|^4 ≥ δ^{2^s}.

By Parseval we may select a large fraction H of h and one frequency α(h) per h in H with |widehat(∆_h F)(α(h))| large. We may thin H, retaining a large fraction, so that for each of the l coordinate directions, each slice of the graph (vary the coordinate, fix all others) is contained in a graph Γ in G² with |Γ+Γ|≤K|Γ| where log K≤2^{O(l)}(1+log(1/δ)).

In fact, when we vary the coordinate u the squared Fourier magnitude is Ω(u,ξ)=|widehat(∆_u g)(ξ)|² for a 1-bounded g. This is positive definite on G²: time-frequency shifts form a projective unitary representation, and its tensor product with the conjugate representation is unitary with the multipliers canceled. Equivalently Ω(a−b) is the squared absolute inner product of the two time-frequency shifts a and b of g, so its matrices are Gram matrices. We have Ω(0)≤1 and ∑Ω≤N by Parseval. On a slice S of size ≥ρN on which Ω≥ρ, positivity gives

    ∑_{a,b∈S} Ω(a−b) ≥ ρ² |S|².

Cauchy–Schwarz gives additive energy at least ρ⁴|S|⁴/N≥ρ⁵|S|³. BSG gives a subset of size ≥ρ^{O(1)}|S| and doubling ≤ρ^{−O(1)} (absorbing absolute constants by using ρ≤1/2). At each of l stages discard slices of density below half the current global density, then apply this on all surviving slices with ρ the smaller of that threshold and the original squared Fourier bound. Density thus remains large after l stages. Retain the graphs as containers through subsequent restrictions.


For completeness, the precise polynomial extraction used here has a short proof. If a set S of n points in an abelian group has additive energy ≥α n³, join two copies of S where the difference has at least αn/2 representations. There are at least αn²/2 edges, since unpopular differences contribute at most αn³/2 to the energy, and the set L of edge differences has size ≤2n/α. Write λ=α/2. Call an ordered pair of left vertices bad if it has fewer than τn common neighbors, τ=λ²/1000. The neighborhood A of a uniform right vertex has E|A|≥λn and the expected number b(A) of bad pairs in it is ≤τn². Maximizing |A|²−100b(A) gives |A|≥λn/2 and b(A)≤|A|²/100. Keep in A only vertices with at most |A|/4 bad partners there, retaining at least half of A. For any two retained vertices x,y, at least |A|/2 vertices z in A make both pairs x,z and z,y good. Thus there are at least (|A|/2)(τn)² walks x,u,z,v,y. The four successive edge labels in L, taken as left minus right, recover the walk given x. For each difference x−y of retained points fix one representation, and count these walks. Label quadruples for different differences are disjoint, by alternating addition. The difference set therefore has size ≤2|L|⁴/(|A|(τn)²), a polynomial multiple of the retained size in 1/α. This difference-set version is the one used in the vertical bound (and small sum doubling follows also by Plünnecke–Ruzsa).

We use the following property repeatedly. In a graph Γ of doubling K, a fiber over a fixed horizontal sum of any signed B-fold sum has at most K^{O(B+1)} vertical values. Indeed adding Γ to this fiber multiplies its size by |Γ| (horizontal projection is injective on Γ), and Plünnecke–Ruzsa bounds the resulting sumset. For a pointwise signed combination of r graph functions restricted to a common domain the bound is K^{O(r(B+1))}: the horizontal sum is fixed for each graph separately. This does not assert small doubling of a sum of unrelated graphs.

### The simultaneous frequency equations

Choose complex phases b(h) supported in H and of modulus 1 there to align the large Fourier coefficients. The following average is large in absolute value:

    E_{x,h} b(h) ∆_h F(x) e_N(−x α(h)).

Expand **only** the unshifted vertex F(x). Put ν=M/N. We get for a large fraction of integers p in [P,2P] that they are prime and

    |E_{y,h} f(y)b(h) e_N(−p y α(h)) ∏_{ω≠0} C^{|ω|} F(p y+ω·h)| ≥ ν η,

where η is large, y is averaged on all G, ω ranges over l-bit vectors and C here denotes conjugation. Indeed the sum over p has absolute value at least a large quantity times log N, each summand is bounded by ν, and Pν is bounded above and below. If the required fraction is impossible this already contradicts the hypothesis of the lemma.

For i=1,...,l apply Cauchy–Schwarz using the shift (y,h_i)↦(y+t,h_i−pt). This kills all remaining factors from corners with bit i set. To specify the normalization, write the current integrand U V with |U|≤1 invariant under this shift, containing the factors to be killed. In V the unshifted f(y) is still present. Average translates of V over t∈[1,M]. They are supported in y∈[1,M]−[1,M]. Thus the square of the current absolute average is at most

    2ν E_{t,t'∈[1,M]} E V overline{V∘S_{t'−t}},

where S is the shift, and all previous increments are among the averaging variables. The cost at the end is just one factor ν, not ν^{2^l}. Take absolute values after the y average. The difference laws are dominated by constant multiples of uniform on I=[−M,M]. The phase coefficient is pD_{−pk}α(h), which, rebasing the box at h−pk and changing a global sign, becomes pD_{pk}α(h). The remaining phases are independent of y. We conclude that for a large fraction of (p,h,k)∈[P,2P]×G^l×I^l, all the corners h+pω*k belong to H and

    |widehat(∆_k f)(p D_{pk}α(h))| ≥ ν η'

for some large η'. A global sign of α can be changed throughout, without affecting the slice bounds.

For each k, Parseval bounds the squared sum of these Fourier coefficients over frequencies by ν. Their variation per unit frequency is ≤2πν² because ∆_k f is supported in [1,M]. Thus only O((η')^{−3}) bins of length P can contain a coefficient this large: take separated representatives and neighborhoods of radius cη'/ν. For each k choose an actual large frequency β(k) from the most popular such bin in the above incidences. (For empty fibers define β arbitrarily.) On a large fraction of triples we now have all the corner conditions and

    p D_{pk} α(h) = β(k)+O(P)  in G,      |widehat(∆_k f)(β(k))| ≥ ν η'.    (1)

Here the error is a residue with an integer representative of the indicated size.

Let m=l+1. There exists an additive cube of primes

    p_σ=p_0+∑_{i=1}^m σ_i d_i,    σ∈{0,1}^m,    all d_i≠0,

in [P,2P] for which (1) and the domain conditions hold **simultaneously** on a large fraction of (h,k). Indeed for each (h,k) embed its good primes into the cyclic group of order ⌈10P⌉ and use the bound of the U^m norm from below by the mean (iterated Cauchy–Schwarz). Average and use Jensen. The density loss is a power 2^m, so cubes having a zero step, costing O(m/P), may be removed. The cubes lift to integer affine cubes because their two-face identities lift. In fact we may exclude all coincidences between distinct vertices at cost O(4^m/P), since some step has coefficient ±1 in each coincidence equation. Fix such a proper cube.

### Elimination without losses from large dilates

This is the part that allows s to grow. Eliminating the terms at the 2^l corners individually by Cauchy–Schwarz could lose a further exponent 2^{2^l}. We use the one-coordinate graph bounds instead.

Eliminate coordinates of k from the end, replacing each eliminated coordinate by a pair in I². Keep all h as variables. After j steps we have a set of data of density d_j in this product space. Every one of the 2^j resulting choices of k, at the same h, satisfies the original simultaneous conditions. For fixed eliminated data define functions on the remaining variables x by

    A_σ(x) = ∑_{τ∈{0,1}^j} (−1)^{|τ|} α(x, h_elim+p_σ k_elim^τ)

where defined. The additional invariant is that the vector of A_σ at the **remaining base** h_rem is, as a function of σ, a multilinear polynomial of degree at most j over G. This is true initially because the vector is constant. No degree property is imposed elsewhere. Each coordinate slice of each A_σ on its full natural domain is a pointwise sum of 2^j original graph slices.

Write h_rem=(h',z), k_rem=(k',y). Fix the eliminated data and h'. Let W be the set of z for which all A_σ(h',z) are defined and satisfy the degree property. Discard contexts with |W|/N<d_j/2, costing at most d_j/2 in total density. Suppress h' in notation. On W write

    A_σ(z) = ∑_{|T|≤j} σ^T F_T(z),    σ^T=∏_{i∈T}σ_i.

The F_T are pointwise signed sums of at most 2^j of the A_σ by Boolean Möbius inversion. Take as tests c=(c_σ) the alternating sums extracting coefficients of degree ≥j+2; there are at most 2^m tests, with entries 0,1,−1. Each kills all polynomials of degree ≤j+1.

For fixed z, as y varies among admissible choices, we bound the size of the joint list

    (∑_σ c_σ A_σ(z+p_σ y))_c.

For X_σ=z+p_σ y, write X_σ=t_σ+u_σ−v_σ with u_σ,v_σ∈W and t_σ from a fixed set of size ≤2/d_j, using a maximal disjoint family of translates of W. For fixed t_σ the correction A_σ(X_σ)−A_σ(u_σ)+A_σ(v_σ) has ≤K^{O(2^j)} values by the vertical bound. After accounting for these corrections, expand on W. For each c,T the horizontal sum of the arguments in the remaining signed sum of F_T values is fixed:

    ∑_σ c_σ σ^T (u_σ−v_σ) = −∑_σ c_σ σ^T t_σ.

This holds because σ^T X_σ has degree ≤j+1. Hence the vertical bound gives at most K^{O(4^j(2^{m+1}+1))} possibilities for that sum. Multiplying over shifts, corrections, tests and monomials bounds the joint list size by

    R_j = (2K/d_j)^{2^{O(l)}}.

No sumset with a number of summands comparable to P was needed.

Also fix k'. Pair admissible y,y' with identical list outputs. In a fiber of density b the pair density is at least b²/R_j. The new A_σ functions are the differences at z+p_σ y and z+p_σ y', so the tests give degree ≤j+1 at the new base. All original mixed choices still work. Keeping **all** these pairs and averaging over the fixed data gives d_{j+1}≥d_j²/(4R_j). In particular

    log(1/d_l) ≤ 2^{O(l²)} (1+log(1/δ)).

At the end the full alternating sum over σ of A_σ is zero. Alternating over the 2^l paired choices in (1) cancels every proper face in the mixed differences, leaving (−1)^l A_σ on that side, with its scalar p_σ. Clear denominators by D=∏_σ p_σ. The coefficient of the box difference of β at k,k' is, up to sign,

    B=∑_σ (−1)^{|σ|} D/p_σ.

This is nonzero even modulo p_0: only the p_0 term survives, and all the primes are distinct. Alternatively B/D is the integral over [0,1]^m of m! (∏ d_i)/(p_0+∑ t_i d_i)^{m+1} by repeated finite differences, and the denominator stays positive. Also |B|≤2^m(2P)^{2^m−1}<N. Hence B is a unit in G. The aggregate error has an integer representative of size O(2^{m+l}P(2P)^{2^m−1}). Project away h, fix one error value by pigeonhole, and fix k' by averaging. Thus on a subset of I^l with negative log density ≤2^{O(l²)}(1+log(1/δ)+log P), β(k) equals a sum φ(k) of functions each missing a k-coordinate, by solving the box identity for the all-unprimed corner. A constant can be absorbed because l≥1. Extend these functions to the full groups.

Use phases b(k) of modulus ≤1 supported on this subset to align the large Fourier coefficients in (1). With full group averages

    Q=E_{y,k} b(k) ∆_k f(y) e_N(−y φ(k))

has magnitude at least the last density times ν η' (|I|/N)^l. By Cauchy–Schwarz,

    |Q|² ≤ E_{t,k,y} ∆_k ∆_t f(y) e_N(t φ(k)) ≤ E_t U^l(∆_t f) ≤ U^{l+1}(f)².

For the middle estimate, fix t,y. Apart from the all-ones corner (∆_t f)(y+∑ k_i) or its conjugate, all factors miss at least one coordinate. Box Cauchy–Schwarz gives the box norm of this corner as a function of the independent k_i, exactly U^l(∆_t f). This also works for l=1. The estimates prove the lemma.

## 2. Signed weights at arbitrarily large scales

Here we use a standard elementary consequence of the analytic theory of Dirichlet L-functions. Details are included to specify the quantifiers, in particular how to avoid a possible exceptional zero. There are arbitrarily large integers Y, with L=log Y and B=L^{1/1000}, such that for all q≤exp(B/100) and all Dirichlet characters χ modulo q,

    max_{1≤x≤2Y} |∑_{n≤x} μ(n)χ(n)| ≪ Y exp(−B/2).                        (2)

One way to see this is to take Y=⌈exp(exp m)⌉ along an unbounded subsequence of integers m. For arbitrarily large such m all nonprincipal real primitive characters of conductor ≤exp B satisfy L(1,χ)>B^{-5}. Indeed if two distinct such characters χ,ψ at two successive scales violated this, apply

    1 ≤ ζ(σ)L(σ,χ)L(σ,ψ)L(σ,χψ)

at σ=1+B^{-7} with the smaller scale B. The inequality follows from the nonnegative local log coefficients. The product character is nonprincipal. Partial summation using character periods gives |L(σ,χψ)|≪B and |L'(u,χ)|+|L'(u,ψ)|≪B² for 1≤u≤σ (split at exp(5B)). This makes the right side O(B^{-2}). Thus if there were exceptions at every sufficiently large scale, a single fixed character would remain exceptional forever, contrary to Dirichlet nonvanishing at 1. Imprimitive real nonprincipal characters at a good scale then have L(1,χ)≥B^{-7}, since deleting the Euler factors costs at most O(B), by ∏_{p|q}(1−1/p)≥1/(1+ω(q)).

For clarity, on this subsequence 1/L(s,χ) is analytic and O(B^{200}) for |Im s|≤exp B, |Re s−1|≤B^{-200}, including at a principal pole by continuation. Here are direct estimates. In the slightly larger strip |Re s−1|≤1/B and up to twice the height, the L-function after subtracting the principal pole with residue φ(q)/q (only in the principal case) is O(B) with derivative O(B²). This follows by cutting the Dirichlet series at exp(5B), subtracting the period mean, and using partial summation for the tail. If χ² is principal and |Im s|<B^{-12}, use the lower bound at 1 for real nonprincipal χ or dominance of the pole for principal χ. Otherwise at σ=1+B^{-200} use

    1 ≤ ζ(σ)^3 |L(σ+it,χ)|^4 |L(σ+2it,χ²)|,

from 3+4cos θ+cos 2θ≥0. The last factor is O(B^{12}), so |L(σ+it,χ)|≫B^{-153}. The derivative throughout the narrow strip at this height is O(B^{25}), which transfers the lower bound across it. This proves the assertion. Truncated Perron inversion of 1/L(s,χ) at height exp B, starting at 1+1/L and shifting to 1−B^{-200}, proves (2). More explicitly take x a half integer to test the same partial sum; at the starting line the truncation error is O(Y(1+L)e^{−B}) by the bound 1 on the coefficients and summing min(1,1/(e^B|log(x/n)|)) times (x/n)^{1+1/L}. The horizontal integrals are O(Y B^{200} e^{−B}) and the new vertical integral is O((2Y)^{1−B^{-200}} B^{201}).

It follows that whenever 1≤q≤exp(B/100), a is an integer and |θ−a/q|≤exp(B/100)/Y,

    |∑_{Y≤n≤2Y} μ(n)e(nθ)| ≪ Y exp(−B/3).                                (3)

For the rational phase, split n by g=gcd(n,q). Only squarefree g with n=g b and (b,q)=1 can contribute. Expand the phase on the units b modulo q into multiplicative characters, with each coefficient bounded by 1. There are at most q² resulting sums to which (2) applies. Use partial summation for the small remaining phase.

Write w=log L. We construct, for each such Y sufficiently large, numbers R=Y^{1+o(1)} and real 1-bounded weights D supported on integers in [R/2^s,R], with s=⌈1000 log w⌉, such that

* for any product t of ≤2w² distinct primes ≥w³,

      ∑_{(r,t)=1} μ(r)D(r) ≥ R exp(−O(w log w));                            (4)

* on any prime cyclic group of size N≥100R, using zero extension, U^s(D)≤exp(−w^{20}).

The norm comparison used here is elementary: the unnormalized cube sum of a function supported in [1,M] is independent of the prime cyclic ambient group as soon as its order is >4M. Indeed nonzero contributions are exactly integer cubes, since all two-face identities lift. The normalized norm therefore only decreases when enlarging the group.

Here is explicit parameter bookkeeping. Set b_s=w^{20}. For j=s,s−1,...,2 in turn choose an integer P_j with log P_j between E b_j and 2E b_j, and put b_{j−1}=E log P_j, where E=exp(C' s²) with C' sufficiently large. All b_j and log P_j are bounded by exp(O((log w)^3))=L^{o(1)}=o(B). Set R_1=2Y, R_j=2P_j R_{j−1}. Take N_j any prime in [100R_j,200R_j] (Bertrand). Take f_1=μ on [Y,2Y] and zero elsewhere. For j≥2 define f_j from f_{j−1} as in the lemma with P=P_j, N=N_j. To fit the constants on M take M=R_{j−1}; then N_j/(500P_j)≤M≤N_j/(10P_j). Note log N_j∼L. Use R=R_s.

At j=2, if U²(f_2)≥exp(−b_2) there is a Fourier coefficient of modulus ≥exp(−2b_2). Expanding gives, for ≫P_2 exp(−2b_2) distinct p∈[P_2,2P_2], a sum in (3) of size ≫Y exp(−2b_2) at θ=p a/N_2 for the same a (up to sign). By Parseval and the bin argument of the lemma, at most O(exp(6 b_2)) bins of width 1/Y on the unit circle can contain such values: equivalently take the bins of width P_2 on ℤ/N_2 and use N_2≍Y P_2. Hence two of the primes give frequencies within 1/Y. Taking their difference gives a rational approximation to a/N_2 of denominator ≤2P_2 with error ≤1/Y. Thus p a/N_2 has a rational approximation of the same denominator with error ≤2P_2/Y, contradicting (3). Now the dilation lemma proves inductively U^j(f_j)<exp(−b_j) on N_j by norm comparison. It is enough in the second bullet to take N≥N_s, or one can choose N_s as the first prime ≥100R_s, giving the assertion as written.

Take D=f_s. In the expansion of μ(r)D(r) all terms are nonnegative. Count just products r=n∏_{j=2}^s p_j with n squarefree in [Y,2Y], prime to t and to all the p_j. The prime intervals are disjoint and above the primes of t if those primes are ≤w^4; more generally deleting the ≤2w² primes of t costs a negligible fraction in each interval. The number of eligible n is ≫Y uniformly, by subtracting multiples of squares (∑_{i≥2}1/i²<1) and using the bound 2/w+∑_j 1/P_j on the reciprocal sum of the excluded primes. There are ≫P_j/log P_j choices for each p_j by Chebyshev estimates or the prime number theorem. Multiplicities here are counted exactly as in the convolution. This proves (4), since R=2^sY∏P_j and the normalizing product is ∏_{j≥2}log N_j.

## 3. Signed arcs have small matrix moments

Put η=1/100, and define a real function h on the unit circle to be D(r) on the arcs

    [a/r, a/r+η/R²),   1≤r≤R, (a,r)=1, (r,t)=1,

and zero elsewhere. Arcs are taken modulo one; they are disjoint by rational spacing. Suppose t is a product of ⌊w²⌋ primes in [w³,w⁴]. Denote the normalized t-point Fourier matrix by F, with entries t^{−1/2} e(ij/t). For any subset S of ℤ/t with |S|/t=ρ≤2(3/4)^{⌊w²⌋}, let

    M_θ = 1_S F* diag(h(θ+j/t): j∈ℤ/t) F 1_S.

We claim

    (∫ ‖M_θ‖_op^{2k} dθ)^{1/(2k)} ≤ exp(−c w²),   k=⌈100 log w⌉,           (5)

for some absolute c>0.

### Products on distinct arcs

For distinct j_i modulo t, 2≤b≤2k, we first prove

    |∫ ∏_{i=1}^b h(θ+j_i/t) dθ| ≤ exp(−w^5).                               (6)

Use the integral over θ∈[0,1). Each hit corresponds to a primitive integer vector v_i=(r_i,l_i), with 1≤r_i≤R, (r_i,t)=1, l_i≡−j_i r_i mod t, and

    θ∈[l_i/(t r_i), l_i/(t r_i)+η/R²).

Indeed l_i=t a_i−j_i r_i. The slopes l_i/r_i must be distinct by primitivity and the residue conditions. For any overlap all pair determinants have absolute value at most ηt. Choose the two extreme slopes, relabelling them 1 (least) and 2 (greatest); write m=det(v_1,v_2)>0. Put v_1=(x,l) and choose the unique completion (z,l') of determinant 1 such that v_2=A v_1+m(z,l') with 0≤A<m. Every v_i is then a row (A_i,B_i) in this basis, primitive and pairwise nonproportional, with |A_i|,|B_i|≤2t: B_i=det(v_1,v_i), mA_i=det(v_i,v_2)+AB_i. In particular r_i=A_i x+B_i z, and |z|≤2R follows from r_2=A x+m z. We may sum over all these rows and parameters meeting the stated determinant bounds and slope order (determined just by the rows once all first coordinates are positive), at cost exp(O(b log(2t)+b log b)).

Conversely take such rows and x,z with gcd(x,z)=1. Impose all domain conditions 1≤r_i≤R and (r_i,t)=1. The first congruence and xl'−zl=1 determine the completion (l,l') up to adding a common multiple of t(x,z): indeed l is prescribed modulo t and modulo x and (x,t)=1. All remaining congruences are determined by x,z modulo t, since modulo t we know l and can solve for l'. The common translations shift all intervals by integers; summing their intersections with [0,1) gives exactly the weight

    (η/R²−m/(t x(Ax+m z)))_+.

Thus after splitting x,z modulo t, the integrals in (6) are sums of the products ∏ D(A_i x+B_i z) with that weight and the coprimality restriction. No estimates for phases involving inverses are required.

Here are details of the needed uniformity estimate. Put H=⌈exp(w^6)⌉. Removing the terms d>H from the Möbius expansion of 1_{(x,z)=1} costs O(1/H) per pattern, by counting pairs divisible by d≤R in |x|,|z|≤2R. The weight times R² on the support is a bounded function of x/R and r_2/R in [2^{−s},1], of Lipschitz constant O(2^{3s}), so we can approximate it by rectangles of mesh H^{-1}, at cost O(2^{3s}/H) before expanding the gcd. Equivalently first approximate it on the primitive pairs and then truncate the gcd separately, using the bound on the approximating weight. This reduces to O(H³) sums per pattern of products of D at the stated forms, with x,z in the box, x,r_2 in intervals and x,z in prescribed progressions. All sums here are normalized by 1/R².

Take the ambient cyclic group of prime order Q in [100(t+1)R,200(t+1)R]. On the box none of the forms wraps into the wrong representative of the support. Each interval or arithmetic progression cutoff in a linear form has Fourier ℓ¹ norm O(log Q) by a geometric series, since its step is a unit. Expand the at most six cutoffs. For b≥3, a resulting linear phase in x,z can be absorbed into two independent rows other than the first. Iterated Cauchy–Schwarz in the kernel of each of the b−1 other forms gives the bound U^{b−1}(D)≤U^s(D) for the normalized group average. Indeed each kernel shift annihilates that factor and gives a uniform independent increment in the first form; determinants are nonzero modulo Q. When b=2 the forms give independent coordinates and each modulated mean is bounded by U²(D). Multiplying by (Q/R)², by O((1+log Q)^6), and by the numbers of patterns, residue pairs and cutoffs still leaves the contribution from these averages ≪exp(−w^{20}/2). Here log t≤4w² log w. The truncation and mesh errors after summing over the patterns and residues are <exp(−w^5)/2. This proves (6).

### Matrix estimate

Let B_j be the rank-one positive semidefinite summands so that M_θ=∑ h(θ+j/t)B_j. Then ∑ B_j=1_S and B_j²=ρ B_j. Independently round each scalar to a random sign of that mean. By convexity, the operator norm to power 2k is bounded by the expected trace of the 2k-th power of the rounded matrix. In the expansion of this trace the words in which each index occurs evenly give exactly the moment for independent fair signs; every other word, on integrating θ, is bounded by (6) times t, since its odd-multiplicity set has even size at least two, and all matrices have norm ≤1. This costs ≤t^{2k+1} exp(−w^5).

For fair signs let Z=∑ ε_j B_j. Then

    E tr Z^{2k} ≤ (2k−1) ρ E tr Z^{2k−2}.

Indeed write the first factor of the power as a sum and use symmetry of each sign to difference the remaining power with that sign flipped. Telescoping the difference of powers gives 2k−1 terms for each j, of the form E tr(B_j Z^a B_j (Z')^b), a+b=2k−2, with Z' obtained by flipping the sign. Writing B_j=u u*, the absolute value before averaging is bounded by

    ρ [a/(a+b) u* Z^{a+b}u + b/(a+b) u* (Z')^{a+b}u]

by the spectral theorem and weighted AM–GM. For k=1 use B_j²=ρB_j directly. Sum over j and use the identical laws. Iteration gives at most t(2kρ)^k. Since k=⌈100 log w⌉ the bounds prove (5).

## 6. Exact interface to the formalized reduction

This section explains how the mathematical estimates above give precisely `Erdos431.DistinctArcs`, not just an asymptotic continuous version of it. **This is not a Lean proof of that proposition.** The implications *from* the proposition to nonexistence are formalized. The arithmetic of signed denominator weights and their correlations is the outstanding Lean step.

### Parameters and discretization

Fix the integers `m,n,M` of `DistinctArcs`. Use Section 2 and let R denote the upper support limit there, **before** rounding to a square. Take

    r=ceil(sqrt R),  R'=r²,  z=ceil(w),  d=ceil(log₂(100 log w)),  k=2^d.

We take Y sufficiently large on the subsequence. In particular r,z≥M, and d>0. Then R≤R'≤2R, z²≤2w², 100 log w≤k≤200 log w and 2k≤s. The fixed coefficient 1000 in s was chosen with slack. For each permitted packet T of z² primes in (z³,z⁴] let t be its product, so log t≤4z² log z. Use the Section 2 weight, setting it to zero for q not coprime to t or greater than R. In the product estimates we always use the *original* uniform weight with these restrictions imposed separately. This zeroed version is `D` of `DistinctArcs`. Its `bias` equals the sum in (4). As a result

    strength r D = bias(R',D)/(200R') ≥ exp(−O(w log w)).

In Section 3 use arc widths 1/(100(R')²) and extend the denominator cutoff to R' with the weights zero for the added denominators. All the estimates there hold unchanged: relative to R the width constant is between 1/400 and 1/100, and the nonzero denominators are still in [R/2^s,R]. The determinant bounds still hold, and the positive-part function in the intersection weight has the same Lipschitz bound. The largest product tested has size 2k≤400 log w. In every case the numbers of patterns and residue classes have logarithm O(w²(log w)²); the logarithm of the number of boxes and divisor cutoffs is O(w⁶). These are negligible compared to w²⁰. For the gcd truncation and mesh errors it is only the first of these two losses which multiplies the O(exp(−w⁶) 2^{3s}) error, as explained in Section 3.

For the given b>0 one may take, for example,

    N=100 r⁴ b t (R'!),    L_grid=N/(100 r⁴).

This is the `N,L` in `DistinctArcs`, unrelated to the earlier finite field order and the real parameter log Y. The definition `centers N q` selects i in [0,N) whose reduced denominator in i/N is exactly q. Because q divides N, these are precisely the residues aN/q for (a,q)=1, 0≤a<q. For each such center, `arc` is its translate of the grid interval [0,L_grid). No arc extends past the grid end: except for q=1 the distance to the end is at least 1/q, and for q=1 the center is zero. Distinct reduced fractions with denominators ≤R' have circular distance at least 1/(R')². Consequently the arcs have no common points and |`arcs`|≤1. They are the restrictions of the half-open arcs of Section 3 to these grid points. **No Riemann-sum approximation is needed**: every endpoint, even after any of the translations j/t, is on this grid. Each distinct-shift product is constant throughout each consecutive mesh interval, including its left endpoint. Its integral equals the normalized grid sum exactly.

### The additional one-point test

The Lean `Correlations` asks also for the singletons. Their mean is

    (100(R')²)^{-1} ∑_{q≤R, (q,t)=1} φ(q) D_original(q).

It is bounded in modulus by exp(−w⁵) too. Indeed write φ(q)=q∑_{d|q}μ(d)/d and truncate at H=ceil(exp(w⁶)). The omitted part, divided by R², costs at most ∑_{d>H}1/d² ≪ 1/H by counting multiples. For d≤H split into residue classes mod t and use partial summation for the factor q. Each needed partial sum of D_original on a progression has modulus O(Q log Q) U²(D_original), with Q the prime from Section 3. This follows from the ℓ¹ bound for the normalized Fourier transform of the progression indicator and the bound on each Fourier coefficient by U². The common difference may be taken as lcm(d,t)<Q, so is invertible modulo Q. The total normalized cost is O((Q/R)t log(2H) log Q) exp(−w²⁰), which more than suffices. Thus use ε=exp(−w⁵) for all nonempty subsets of size at most 2k.

### Comparison of the explicit inequalities

Put ρ=2(2/3)^{z²} and δ=exp(−w²/100). In particular ρ≤1. We have

    log(2t (4kρ)^k)
        ≤ 4z² log z + O(1) + k (log(8k) − z² log(3/2))
        ≤ −2k w²/100 − log 2,

since k≥100 log w and log z∼log w. Also

    log(2t ε t^{2k}) ≤ −w⁵ + O(w²(log w)²) ≤ −2k w²/100 − log 2.

This gives the penultimate estimate of `DistinctArcs`. Finally `shortScale X` is the ceiling of (1+2 log X/log 2)²+1, so `momentCost r N m` is at most N exp(O_m(w)), and similarly for n. In the last inequality divide both sides by N⁶. The left side is at most exp(−.06 w²+O_{m,n}(w)), while the right side is at least exp(−O(w log w)). This proves the strict inequality uniformly in T,b for all sufficiently large Y on the subsequence. It completes the proposed mathematical argument for `DistinctArcs`.

### Lean proof architecture

* `Reduction` through `Rectangles` give the elementary sieve theory and section bounds. `Periods` through `Restriction` give the energy and third moment on a common grid, using the finite difference multiplier estimate in place of continuous differentiation. `Masks` gives the two fixed masks via the uniform reciprocal-prime penalty bound from `Penalty`.
* `Walsh` through `PrimeCube` prove the quantitative low-degree elimination from the simultaneous frequency incidences of Section 1. `Cube.frequency_descent` selects a cube with *distinct* prime vertices, so the nonzero cleared coefficient can be seen just by reduction modulo one of those primes. The result uses a finite error alphabet, without requiring estimates on the aggregate error. Its last conclusion is a constant mixed difference on a dense subset; solving for the unprimed vertex gives the missing-coordinate representation of β.
* `Chaos` through `Compression` contain an alternative proof of the matrix estimate. On the sign cube, multiplication by Z=∑σ_i B_i in Walsh coordinates sends an array A to the array Y with Y(S)=∑_i B_i A(S△{i}). For A supported on levels ≤j, Y is supported on levels ≤j+1. In the inner product of Y with this formula, split edges into i∈S and i∉S. On the first part, by Cauchy–Schwarz the sum is at most √((j+1)ρ) ‖Y‖₂‖A‖₂ since S contributes at most j+1 times, and ∑‖B_i v‖²≤ρ‖v‖². On the other part use self-adjointness, interchange the endpoints and get the same bound with j. This proves a factor 4(j+1)ρ for the squared norm. Iterating gives the bound (4kρ)^k on the fair-sign moment per unit vector. Sign rounding and the distinct-shift bounds cost ε t^{2k} per unit vector. Realifying the complex Hilbert space and bounding by a trace costs at most 2t. This is why the exact scalar condition uses those constants. The envelope is for **each fixed pair** of masks, not one envelope required to work simultaneously for every mask.
* `Symbol`, `Criterion`, `Arcs` and `ArcCorrelations` include the Hölder bound, the exact Ramanujan sum calculation on the grid and the combination of the estimates. In particular `Erdos431.DistinctArcs.no_decomposition` has just the one analytic hypothesis `Erdos431.DistinctArcs`, and concludes precisely the negation asked for in `Spec.lean`.

-/
