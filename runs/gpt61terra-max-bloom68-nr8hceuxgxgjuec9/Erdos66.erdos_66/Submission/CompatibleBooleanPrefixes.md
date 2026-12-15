# Compatible Boolean prefixes: exact search and discrepancy barriers

## 1. Scope and conclusion

Write
\[
 r_A(n)=\sum_{i=0}^n x_i x_{n-i},\qquad x_i=1_A(i),
\]
so representations are **ordered**.  No solution or disproof of Erdős 66 is
claimed.  `Spec.lean` has not been modified.

For specified \(c>0\), \(n_0\ge2\), and a single nonnegative
\(E(n)=o(\log n)\), compactness gives the exact equivalence
\[
 \exists A\ \forall n\ge n_0:\ |r_A(n)-c\log n|\le E(n)
 \quad\Longleftrightarrow\quad
 \forall N\ge n_0\ \exists (x_0,\ldots,x_N)\in\{0,1\}^{N+1}
 \text{ satisfying all these inequalities through }N. \tag{1}
\]
Unboundedly many feasible horizons suffice, by restriction.  The prefixes
need not initially be nested, but the **same** \(c,n_0,E\) must work for all
horizons.  A set with the desired limit exists for a fixed \(c\) iff (1)
holds for *some* such envelope and onset; see `FiniteCompactness.lean`.

The finite results below show both compatible extensions and unexpectedly
fragile frozen prefixes.  They do not establish feasibility at arbitrary
horizons.  They are too small to distinguish the putative asymptotic law:
even at \(n=1023\), the allowed relative error with \(E=1.5\sqrt{\log n}\)
is approximately 57%.  On the other hand, the exact finite infeasibility
result below is a proof for its **specified** \(n_0\) and envelope, not a
numerical asymptotic extrapolation.

The existing `UniversalFluctuations.md` proves for any Boolean set and
\(c>0\) that
\[
 \limsup_{n\to\infty}\frac{|r_A(n)-c\log n|}{\sqrt{\log n}}\ge\sqrt c.
\]
Consequently \(E(n)=K\sqrt{\log n}\) with \(K<\sqrt c\) is impossible for
any onset, and by (1) some finite horizon must be infeasible.  This says
nothing about the borderline \(K=\sqrt c\), or larger constants, or more
slowly decaying relative envelopes.

## 2. Exact finite instances

In all rows, \(c=1\), \(E(n)=K\sqrt{\log n}\), logarithms are natural, and
**every integer** in the indicated range is constrained.  All explicitly
selected indices are saved in `compatible_prefix_witnesses.json` and are
verified independently by `compatible_boolean_prefixes.py verify`.

| onset \(n_0\) | \(K\) | horizon \(N\) | result | exact instance / remarks |
|---:|---:|---:|---|---|
| 16 | 1 | 113 | feasible | `sharp_feasible_113`, 26 ones; no bit is forced by the model |
| 16 | 1 | 114 | **infeasible** | unrestricted \(x_0,\ldots,x_{114}\); CP-SAT and independently checked DRAT proof |
| 64 | 3/2 | 1023 | feasible extension | freeze `tight_511_prefix` (62 ones below 512), extend to `tight_1023_extension` (93 ones) |
| 64 | 7/4 | 1279 | feasible extension | freeze `lookahead_1023_prefix` (84 ones below 1024), extend to `lookahead_1279` (99 ones) |
| 64 | 2 | 2047 | feasible extension | freeze `chain_1023_prefix` (92 ones below 1024), extend to `chain_2047` (133 ones) |

The 1023-prefix in the final row even satisfies the tighter \(K=3/2\)
envelope, but the complete 2047 witness is asserted only for the **single**
common envelope \(K=2\).  The other rows are different prefixes, not a
single nested infinite sequence.  The worst values of
\(|r_A(n)-\log n|/\sqrt{\log n}\) in the saved feasible witnesses are
0.995864268, 1.499791816, 1.749849501, and 1.999562156, respectively.
The onset of 64 matters: the larger examples contain every integer from 0
through 35, so \(r_A(35)=36\), but 35 is deliberately unconstrained.

Scales were chosen to cross integer/parity transitions.  For \(c=1\), the
first **odd** \(n\) for which the lower bound forces \(r_A(n)\ge4\) is 253
for \(K=3/2\), 629 for \(K=7/4\), and 1745 for \(K=2\).  These follow by
solving \(\log n-K\sqrt{\log n}>2\), and the interval endpoints were also
checked exactly.  Thus the reported 1023, 1279, and 2047 witnesses all pass
beyond the relevant transition, rather than only below it.

The 1023-prefix `lookahead_1023_prefix` was also tested for extension through
2047 at the same \(K=7/4\).  CP-SAT, using eight workers and an early-window
hint, returned **UNKNOWN** after 180 seconds; SCIP returned `timelimit` with
no solution after 180 seconds.  Neither result is a proof of infeasibility.
The 1279 witness does prove this particular prefix can be extended through
1279, and `scip-extend` reproduces this shorter extension.

### Independently proof-checked infeasibility at 114

For this instance the exact integer intervals are
\[
 2\le r(n)\le4\quad(16\le n\le24),\qquad
 2\le r(n)\le5\quad(25\le n\le54),\qquad
 3\le r(n)\le6\quad(55\le n\le114). \tag{2}
\]
All \(x_0,\ldots,x_{114}\) are free.  For every \(i<j\), introduce
\(z_{ij}\leftrightarrow x_i\land x_j\), using its three defining CNF clauses.
For odd \(n\), set \(s_n=\sum_{i<j,\ i+j=n}z_{ij}\) and encode
\(\lceil L_n/2\rceil\le s_n\le\lfloor U_n/2\rfloor\).  For even \(n\),
\(r(n)=2s_n+x_{n/2}\): a parity-reduced cardinality constraint includes
\(x_{n/2}\) in the lower row exactly when \(L_n\) is odd, and in the upper
row exactly when \(U_n\) is even.  Sequential-counter cardinality encodings
produce a CNF with 16,715 variables and 36,902 clauses.  The CNF SHA-256 is
`aa3b7b56734763ecffad3175b382a313f7e008270744c344a2e0951a762a83a9`.

Kissat 4.0.4 returned `UNSATISFIABLE` and a 65,141,218-byte binary DRAT proof
(SHA-256
`c5d997246c6084ae3c5fe30b017b9ccd546511aa3ecde71fabeaa3ffd12e06b8`).
`drat-trim` returned `s VERIFIED`, checking 50,056,774 resolution steps.
A second, different encoding in OR-Tools CP-SAT 9.15.6755 also returned
`INFEASIBLE`.  The saved 113-prefix is checked directly and also satisfies an
independent PySAT CNF encoding; 2,880 small assignments were exhaustively
checked against the parity/cardinality row encoding.  Thus 113 is the last feasible horizon for
this particular onset and error bound.  The finite proof does **not** rule
out \(n_0>16\), \(K>1\), or a different \(o(\log n)\) envelope.

The numerical endpoints are not trusted to floating-point rounding.  For
\(n=2^k(1+u)/(1-u)\), where \(u=(n-2^k)/(n+2^k)\in[0,1/3)\), the script
bounds \(\log n\) between exact rational partial sums of
\[
 k\log2+2\sum_{j\ge0}\frac{u^{2j+1}}{2j+1},
\]
with a geometric rational tail bound.  It bounds square roots by integer
square root at scale \(10^{35}\), and requires both rational endpoint
roundings to agree.  All feasibility claims are checked using these exact
integer intervals and a separately calculated ordered convolution.

## 3. A frozen-prefix system and two parity-cut dead ends

Fix \(B=A\cap[0,M)\) and write \(y_j=1_A(M+j)\), \(0\le j<M\).  For
\(0\le t<M\), no new/new pair has sum \(M+t\), and exactly
\[
 r_A(M+t)=r_B(M+t)+2\sum_{\substack{b\in B\\b\le t}}y_{t-b}.\tag{3}
\]
Let \(L_n=\lceil c\log n-E(n)\rceil\),
\(U_n=\lfloor c\log n+E(n)\rfloor\), and
\(S_t=\{t-b:b\in B,\ b\le t\}\).  Boolean extension requires the **same**
\(y\in\{0,1\}^M\) to satisfy all
\[
 \left\lceil\frac{L_{M+t}-r_B(M+t)}2\right\rceil
 \le\sum_{j\in S_t}y_j\le
 \left\lfloor\frac{U_{M+t}-r_B(M+t)}2\right\rfloor.\tag{4}
\]
The row rounding is valid because the sum is an integer.  In particular,
old-only overfill \(r_B(M+t)>U_{M+t}\) makes any continuation impossible,
but absence of overfill is not enough.

### A 64-prefix with no rowwise obstruction

For \(n_0=16,K=5/4,M=64\), let
\[
 B=\{0,3,4,5,6,7,9,10,15,23,28,36,38,47,49,60,62\}.
\]
Its old counts meet the envelope through 63.  Throughout 64--127 there is
no old-only overfill, and **each** constraint (4), taken by itself, is
feasible.  Nevertheless the following six exact rows contradict each other.
The upper rows at 64, 72, 85 force to zero, respectively,
\[
 \{y_0\},\quad \{y_1,y_2,y_3,y_4,y_5,y_8\},\quad
 \{y_6,y_{11},y_{12},y_{14},y_{15},y_{16},y_{17},y_{18},y_{21}\}.
\]
The lower row at 73 then forces \(y_9\ge1\), and the lower row at 81 forces
\(y_7+y_{10}+y_{13}\ge1\).  The upper row at 77 requires the sum of
\(y_7,y_9,y_{10},y_{13}\), and some other nonnegative variables, to be at
most 1.  Thus no extension exists even through 85.

This is a linear certificate **after the valid integer row-rounding cuts**,
not a claim that the naive continuous relaxation is infeasible.  Indeed,
through 85 that unrounded relaxation, even using the integer \(L_n,U_n\),
is satisfied by
\[
 y_5=y_9=\tfrac12,\quad
 y_7=y_{12}=y_{13}=y_{17}=\tfrac14,\quad y_j=0\text{ otherwise}.
\]
The checker verifies this distinction exactly.

### A 1024-prefix with a two-row contradiction

For \(n_0=64,K=7/4,M=1024\), `dead_large_1023` contains 88 indices, including
all 0 through 35.  It meets the old envelope through 1023.  For **every**
1024--2047 it has no old-only overfill, and each parity-tightened row is
individually feasible.  Yet the exact old counts and bounds are
\[
 r_B(1034)=2,\quad r_B(1040)=10,\quad
 3\le r(1034),r(1040)\le11.
\]
Because \(S_{10}=\{0,\ldots,10\}\) and
\(S_{16}=\{0,\ldots,16\}\), the integer cuts give
\[
 \sum_{j=0}^{10}y_j\ge1,\qquad
 \sum_{j=0}^{16}y_j\le0.
\]
No nonnegative vector satisfies these *cut-strengthened* inequalities.
The unrounded fractional relaxation through 1040 is feasible with
\(y_9=1/2\), so this is specifically an integrality/parity obstruction.

The successful \(K=3/2\) witness through 1023 in Section 2 is a different
prefix, and it is also dead at the next scale: at \(n=1040\), its old count
is 13 and the upper bound is 10.  The saved \(K=2\) witness through 2047 has
old count 14 at 2059, whose upper bound is 13.  These are statements about
those frozen witnesses only; altering earlier bits or selecting a different
prefix may help.

## 4. An exact rounding theorem, and why its generic hypothesis fails

For the triangular Toeplitz matrix
\(T_{tj}=1_B(t-j)\) for \(j\le t\) and 0 otherwise, define
\[
 H(T)=\max_{J\subseteq\{0,\ldots,M-1\}}
       \min_{\sigma_j\in\{-1,1\}\ (j\in J)}
       \max_{t<M}\left|\sum_{j\in J}T_{tj}\sigma_j\right|.
\]

**Finite extension lemma.**  If \(q\in[0,1]^M\) is any fractional next block,
there is a Boolean \(y\in\{0,1\}^M\), preserving every coordinate where
\(q_j\in\{0,1\}\), such that
\[
 \|T(y-q)\|_\infty\le H(T).\tag{5}
\]
Consequently, if the fractional right side of (3) is within \(D\) of the
target at every new row, a Boolean continuation is within \(D+2H(T)\).
In particular, it meets the **same** prescribed envelope if the fractional
row has \(2H(T)\) of slack everywhere.

For dyadic \(q\), round from denominator \(2^k\) down to denominator 1.
At level \(\ell\), the coordinates with odd numerator form a set \(J\);
choose signs with discrepancy at most \(H(T)\), and change them by
\(\pm2^{-\ell}\).  This preserves the unit interval and makes the next
denominator \(2^{\ell-1}\).  The total row error is at most
\(H(T)\sum_{\ell=1}^k2^{-\ell}<H(T)\).  Approximation and finiteness of
the Boolean cube give (5) for all \(q\), while preserving integral
coordinates.  For example, if \(B\) is a union of \(s\) ordinary integer
intervals, each row is a union of at most \(s\) column intervals; alternate
signs on any restricted set of columns to get \(H(T)\le s\).  This is a
real conditional analytic extension theorem, but it assumes a suitable
fractional block exists and does not supply one.

The following lower bound shows that *generic hereditary rounding* cannot
prove the desired error for a genuine all-scale prefix.  Let \(k=|B|\),
\(R=\max_n r_B(n)\), and assume
\(|B\cap[0,M/2)|\ge\delta k\), for a fixed \(\delta>0\).  If
\(M\gg_\delta R\), then
\[
 H(T)\ \ge\ C_\delta\frac{\sqrt k}{R}.\tag{6}
\]
To prove this, set \(\alpha=\delta/2\) and let \(\lambda_i\) be the
eigenvalues of \(T^\mathsf T T\).  The number of ones in \(T\) is
\(\sum_{b\in B}(M-b)\ge\alpha Mk\).  Moreover, the Gram entries are bounded
by the difference correlations of \(B\), so
\[
 \sum_i\lambda_i^2\le
 M\sum_d |B\cap(B+d)|^2
 =M\sum_n r_B(n)^2\le MRk^2.\tag{7}
\]
At least \(h=\lfloor\alpha^2M/(4R)\rfloor\) eigenvalues are at least
\(\alpha k/2\): otherwise Cauchy--Schwarz contradicts (7) and the trace
lower bound.  Cauchy--Binet now yields an \(h\times h\) minor \(D\) with
\[
 |\det D|^{1/h}\ge
 \frac{\sqrt{\alpha k/2}}{\binom Mh^{1/h}}
 \ge \frac{h}{eM}\sqrt{\alpha k/2}.\tag{8}
\]
For any square minor, (5) and a volume covering of \(D[0,1]^h\) by
\(2^h\) cubes of radius \(H(T)\) imply
\(H(T)\ge |\det D|^{1/h}/4\).  Combining this with (8) proves (6).

If an Erdős-66 set existed, elementary pair counting and the assumed
representation law give
\(k\asymp\sqrt{M\log M}\),
\(|B\cap[0,M/2)|\gg k\), and \(R=O(\log M)\).  In particular, applying
(6) to its actual first-block prefix gives
\[
 H(T)\gg \frac{M^{1/4}}{(\log M)^{3/4}}\gg\log M.\tag{9}
\]
So an all-purpose \(H(T)=o(\log M)\) extension proof cannot work here.  More
strongly, take a column restriction attaining \(H(T)\) and put \(q_j=1/2\)
on those columns and 0 elsewhere.  Every Boolean rounding that preserves the
zero coordinates has error at least \(H(T)/2\) in some row.  This artificial
\(q\) need not satisfy the fractional target (3), or have row means of order
\(\log M\).  The interval special case also cannot apply with
\(s=o(\log M)\): each interval contained in \(B\) has length at most
\(R\), whereas \(|B|\gg\sqrt{M\log M}\).  None of this says that the
particular fractional vector needed in (3) cannot have much smaller
discrepancy, or that no Boolean extension exists.

## 5. A general dead-prefix phenomenon

The finite obstruction is not just an artefact of solver choices.  For any
\(B\subset[0,M)\) and \(h\le M/2\), put
\(B'=B\cup[M-h,M)\).  For every \(n<M-h\), the old representation count is
unchanged.  For \(M-h\le n<M\),
\[
 0\le r_{B'}(n)-r_B(n)\le2|B\cap[0,h)|,\tag{10}
\]
since no two new tail points sum below \(M\), and the other summand of a
new pair must be below \(h\).  But at \(n_*=2M-h-1\), the filled tail alone
gives \(r_{B'}(n_*)\ge h\).  If \(h>c\log n_*+E(n_*)\), no continuation
can meet the upper envelope at \(n_*\).

As a conditional consequence, suppose any set \(A\) did satisfy one common
\(o(\log n)\) envelope \(E\).  Choose
\(h=\lceil(c+1)\log(2M)\rceil\) and apply (10) to its prefix.  Pair counting
gives \(|A\cap[0,h)|=O(\sqrt{h\log(h+2)})\).  Hence, for one fixed larger
but still vanishing-relative envelope
\[
 E'(n)=E(n)+C\sqrt{\log(n+2)\,\log\log(n+3)},
\]
with \(C\) sufficiently large, the modified prefixes satisfy \(E'\) through
\(M-1\) but cannot satisfy \(E'\) at \(n_*\), for every large \(M\).
Therefore even if a good path exists, a theorem claiming that **every**
finite prefix meeting such a common envelope extends indefinitely is false.
This is a conditional obstruction, not an existence or nonexistence proof.

## 6. Sparse random incidence versus cyclic structure

The independently random sparse-matrix obstruction is fundamentally different
from the Toeplitz system (3).  For example, let \(Q\) be an \(M\times M\)
i.i.d. Bernoulli matrix with probability \(p=\sqrt{\log M/M}\), fix
\(c,C>0\), and let \(E_M=o(\log M)\).  With probability tending to 1 there
is no column set \(J\) of size at most \(C\sqrt{M\log M}\) for which every
row sum lies in \([c\log M-E_M,c\log M+E_M]\).  Indeed, for any fixed \(J\)
each row is an independent \(\operatorname{Bin}(|J|,p)\).  Uniformly in
\(J\), its probability of missing that narrow interval is at least
\(M^{-o(1)}\): if the mean is outside, a binomial median/tail bound gives a
constant; if it is inside, a single just-outside count has probability
\(M^{-o(1)}\) by Stirling.  Thus all rows succeed with probability at most
\(\exp(-M^{1-o(1)})\), while the number of possible \(J\)'s is at most
\(\exp(O(\sqrt M(\log M)^{3/2}))\).  A union bound proves the claim.
This argument does not apply to the highly dependent translates of one
actual frozen set \(B\).

There are, conversely, exactly flat **cyclic** sparse matchings.  Let
\(M=k^2q\), \(L=kq\),
\[
 B=\{0,\ldots,L-1\},\quad
 Y=\{0\le j<M:j\bmod L<q\}.
\]
Then \(|B|=|Y|=kq\), and for every \(t\in\mathbb Z/M\mathbb Z\),
\[
 \sum_{b\in B}1_Y(t-b)=q.\tag{11}
\]
Taking \(q\asymp\log M\) gives the correct square-root-logarithmic size
scale.  The exact example \((M,L,q)=(4096,128,4)\) has 128 points in each
set and exactly four matches at every cyclic row.  But \(r_B(127)=128\), far
outside the prefix bounds with \(n_0=64,K=7/4\), and its causal start has
\(r_A(4096)\le2\) while the lower bound is 4.  Cyclic wrap and the correct
frozen-prefix mass are indispensable, so (11) is not an all-n extension.

## 7. Reproduction

All witness checking, exact real-to-integer bounds, and the dead-prefix
certificates require only Python's standard library.  The verifier also
exhaustively checks 126 small Gram/energy examples and 10,000 dyadic-rounding
examples; those checks are not proofs of the general statements:

```sh
python3 Submission/compatible_boolean_prefixes.py verify
python3 Submission/compatible_boolean_prefixes.py encoding-check
python3 Submission/compatible_boolean_prefixes.py cnf114 /tmp/prefix114.cnf
kissat /tmp/prefix114.cnf /tmp/prefix114.drat  # UNSAT exits with code 20
drat-trim /tmp/prefix114.cnf /tmp/prefix114.drat
```

The CNF commands require python-sat (PySAT); proof checking uses Kissat and
DRAT-trim.  Typical CP-SAT and SCIP commands, requiring OR-Tools and
PySCIPOpt respectively, are:

```sh
python3 Submission/compatible_boolean_prefixes.py solve --n0 16 --N 114 --K 1 --seconds 150 --workers 6
python3 Submission/compatible_boolean_prefixes.py extend --n0 64 --N 1023 --K 3/2 --witness tight_511_prefix
python3 Submission/compatible_boolean_prefixes.py extend --n0 64 --N 2047 --K 2 --witness chain_1023_prefix
python3 Submission/compatible_boolean_prefixes.py scip-extend --n0 64 --N 1279 --K 7/4 --witness lookahead_1023_prefix
# The following two searches were unresolved after 180 seconds:
python3 Submission/compatible_boolean_prefixes.py extend --n0 64 --N 2047 --K 7/4 --witness lookahead_1023_prefix --hint-witness lookahead_1279 --hint-through 1270 --seconds 180 --workers 8
python3 Submission/compatible_boolean_prefixes.py scip-extend --n0 64 --N 2047 --K 7/4 --witness lookahead_1023_prefix --seconds 180
```

The Boolean solver has one variable for each bit and one auxiliary product
variable per off-diagonal pair; the frozen-block solvers use only the linear
system (3).  SAT witnesses are always checked again by direct ordered
convolution and rational bounds.  `UNKNOWN` and `timelimit` are not treated
as infeasibility.

For the deterministic local-search provenance of two saved prefixes, the
following commands reproduce the exact saved selected indices with the
included C++ sources and standard `mt19937_64` implementation.  The first
input file is a *near-witness*, not itself claimed to satisfy the envelope.
The heuristic scores squared violations; the lookahead variant scores the
frozen old range, future old-only upper bounds, and a specified initial
portion of the actual next block.  These are search devices only.

```sh
g++ -O3 -std=c++17 Submission/compatible_prefix_local.cpp -o /tmp/prefix-local
g++ -O3 -std=c++17 Submission/compatible_prefix_lookahead.cpp -o /tmp/prefix-lookahead
python3 Submission/compatible_boolean_prefixes.py bounds --n0 64 --N 1023 --K 3/2 /tmp/bounds1023
/tmp/prefix-local 64 1023 1.5 61 6000000 3 /tmp/bounds1023 Submission/compatible_prefix_local_start.txt 35 0.0 > /tmp/local-result
python3 Submission/compatible_boolean_prefixes.py bounds --n0 64 --N 2047 --K 7/4 /tmp/bounds2047
python3 Submission/compatible_boolean_prefixes.py export --witness dead_large_1023 /tmp/old-prefix
/tmp/prefix-lookahead 64 1024 212 4000000 2 256 /tmp/bounds2047 /tmp/old-prefix 35 > /tmp/lookahead-result
```

The first result is `chain_1023_prefix`; the second is `lookahead_1279`.
A successful finite run, however long, is not an analytic extension lemma or
an infinite compatible prefix.
