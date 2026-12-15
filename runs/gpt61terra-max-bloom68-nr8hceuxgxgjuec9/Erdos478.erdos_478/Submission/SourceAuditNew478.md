# Independent source and Lean audit: Erdős 478

## Conclusion and scope

**No admissible proof or disproof of the stated limit was found.** In particular, no accessible local result found below establishes or contradicts the exact density \(1-1/e\) for *every sufficiently large prime*. The local preprint behind the 2024 paper cited in the task explicitly calls this very formula a conjecture. This is a finding about the sources searched, **not a proof that no such theorem exists** or a claim about literature unavailable here.

`Submission/Spec.lean` was not edited: both stated propositions and the import are unchanged. Its SHA-256 before and after the audit was
`8475fd99e882f469c466c8967e3ef5e3110d64d4b2652efb2c3dde3c05db0fcc`.
A separate, independently checked Lean file, `Submission/SourceAuditNew478Check.lean`, establishes the semantic facts below. It imports only `FormalConjecturesUtil`, **not** the admitted specification, and does not purport to prove either target. Its checked theorems depend only on subsets of `propext`, `Classical.choice`, and `Quot.sound`.

There is a stronger-than-square-root *mathematical consequence* of a standard incidence theorem, given in §4: \(|A_p|\gg p^{8/15}\). This is still sublinear and does not resolve the target. I did not find it stated as a specialized factorial theorem in the published sources and do not claim it is new; the derivation is recorded in the existing local note `Submission/IndependentIncidenceResultants.md` and is independently checked below. It is not an unconditional Lean proof of the target and is not asserted to be formalized in the import.

## 1. Exact formal meaning and the axiom restriction

For a natural number \(p\), set

\[
 A_p=\{k!\bmod p:1\le k<p\},\qquad
 R(p)=\frac{|A_p|}{p},\qquad c=1-\frac1{\exp(1)}.
\]

The finite set is a `Finset.image`, so repeated factorial residues are counted once. The remainder is the natural-number remainder, then the cardinal and the denominator are coerced to \(\mathbb R\); the division is real division. The source filter is

```lean
Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
```

and the target is `nhds (1 - 1 / Real.exp 1)`. Thus the first statement is **exactly**

\[
 \forall\varepsilon>0\;\exists N\;\forall p\ge N,\quad
 p\text{ prime}\Longrightarrow |R(p)-c|<\varepsilon. \tag{1}
\]

The negation in the second statement is exactly

\[
 \exists\varepsilon>0\;\forall N\;\exists p\ge N,\quad
 p\text{ prime}\ \text{and}\ |R(p)-c|\ge\varepsilon. \tag{2}
\]

The quantifier in (1) is **all primes beyond a threshold**, not almost all primes, an average over primes, or random moduli. Equation (2) requires unboundedly many offending primes separated by one fixed positive amount; a finite calculation, even one with a large error, cannot establish it.

The filter is not bottom: `Nat.exists_infinite_primes` supplies a prime at or above every \(N\). The independent theorem `Audit478Checks.prime_filter_nebot` proves `NeBot`; `precise_limit_iff` and `precise_nonlimit_iff` prove (1) and (2). The supporting imported lemmas are `Filter.eventually_inf_principal` (`Mathlib/Order/Filter/Basic.lean:749–750`), `Filter.eventually_atTop` and `Filter.frequently_atTop` (`Mathlib/Order/Filter/AtTopBot/Basic.lean:79–83`), `Metric.tendsto_nhds` (`Mathlib/Topology/MetricSpace/Pseudo/Defs.lean:891–893`), and Euclid's theorem `Nat.exists_infinite_primes` (`Mathlib/Data/Nat/Prime/Infinite.lean:31–42`). `limit_is_unique` checks the ordinary uniqueness of a limit on this nonbottom filter. The target satisfies \(0<c<1\) and numerically \(c\approx0.6321205588\).

For primes, every \(k!\) with \(k<p\) is nonzero modulo \(p\), by `Nat.Prime.dvd_factorial`, and `prime_image_subset` checks \(A_p\subseteq\{1,\ldots,p-1\}\). Also \(|A_p|\le p-1\). Including \(0!\) changes nothing because \(0!=1!\); including \(p!\) adds exactly residue zero. Both facts, including the latter exact cardinal increment, are independently proved in the Lean check file. Consequently the common convention of including \(p!\) changes the normalized count by exactly \(1/p\). For \(p\ge5\), the convention using \(2!,\ldots,(p-1)!\) has the same image as ours: Wilson gives \((p-2)!\equiv1!\). The finitely many exceptional small primes do not affect either limit.

Lean's totalized values at \(p=0\) or \(1\), including division by zero, are immaterial to this prime-filtered limit. Nor can a composite-modulus argument be used as a disproof. Indeed, for \(p=2^n\), all \(k\ge2n\) have \(2^n\mid k!\): the factors \(2,4,\ldots,2n\) supply \(n\) factors of 2. Hence \(|A_{2^n}|\le2n\) and \(R(2^n)\to0\). This shows the analogous unrestricted-atTop assertion is false, but the moduli \(2^n\), \(n\ge2\), are composite and do **not** establish (2).

For the actual file, `type_of% @Erdos478.erdos_478` elaborates to the first proposition's type; it does not make the second proposition an independent mathematical counterexample. Compiling a **copy** of `Spec.lean` and using `#print` confirms that the second proposition is the negation of the displayed `Tendsto` expression. Both original declarations currently have `sorryAx` among their `#print axioms`. That admitted axiom is forbidden by the task, so neither admitted declaration is evidence for the other. No proof below, including the independently stated negation equivalence, uses the admitted original.

## 2. Search coverage

The search was local and reproducible, not an unrestricted internet or mathematical-literature survey.

* `/corpus/metadata.jsonl` contains 476,636 records; `/corpus/src` contains 594,847 extracted `.tex` files. The latest recorded source version is 2022-07-14 and latest metadata update is 2022-07-15. I streamed titles, abstracts, authors, versions and categories for `factorial`, `n!`, `k!`, `socialist`, `Stauduhar`, relevant authors, and modular/distribution terminology. I also searched the source files themselves, including hidden/unignored files, for factorial/residue and factorial/modulus co-occurrences, variants of \(1-1/e\), and references/names; promising hits were read in context, not accepted based on a search snippet.
* `/opt/tauceti` and `/opt/lean-pool` were searched for `Erdos478`, `erdos_478`, `Stauduhar`, author names, and factorial terms paired with residues, primes, `ZMod`, images, cardinalities or limits, including a multiline/co-occurrence pass over factorial-containing Lean files. No specialized 478 result was located. These directories are not imports of the stated file in any event.
* I also searched the installed Mathlib and `FormalConjecturesForMathlib`, and inspected the actual relevant files and pre-existing local reductions. `FormalConjecturesUtil` publicly imports Mathlib and `FormalConjecturesForMathlib`. The local toolchain is Lean `v4.33.1`; the manifest pins Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.
* The specification calls [GSSV24] a 2024 publication. The local match is the 2022 arXiv v2 of that same titled and authored paper, `/corpus/src/2204.01153/2204.01153.tex`; it predates the corpus cutoff. The final 2024 journal text is not independently present in the corpus, so I do not assert that I checked the final version or any post-cutoff correction. Likewise, the Guy book and the 1960 Rokowska–Schinzel article were not located as independent full texts here; secondary quotations are identified as such. External DNS resolution failed for the task's problem website and arXiv, so online/current claims were not checked.

Representative commands, with the complete candidate lists kept in `/tmp` during this audit, were:

```sh
rg -i 'factorial|socialist|Stauduhar|Grebennikov|Klurman' /corpus/metadata.jsonl
rg --threads 20 --hidden --no-ignore -l -i \
  'stauduhar|socialist prime|grebennikov|sagdeev|semchankau|vasilevskii|tatarevi|klurman|munsch|factorial.{0,60}(residue|modul|values|classes)' /corpus/src
rg --threads 20 --hidden --no-ignore -l -i \
  '(n|k|i|j|m)\s*!.{0,80}(\\(pmod|bmod|mod)|modulo|residue|prime)' /corpus/src
rg -n -i --glob '*.lean' \
  'Erdos478|erdos_478|stauduhar|factorial.{0,100}(prime|zmod|residue|tendsto|distribution)' \
  /opt/tauceti /opt/lean-pool /workspace/leanproject/.lake/packages/mathlib/Mathlib
```

The search also used variants for `1-1/e` and terms such as `distinct`, `missing`, `image`, `density`, and `occupancy`. TeX macros, line breaks, missing references, non-arXiv publications and later revisions limit any keyword-based absence claim.

## 3. Results located, with their exact logical scope

1. **Grebennikov–Sagdeev–Semchankau–Vasilevskii**, *On the sequence \(n!\bmod p\)*, arXiv:2204.01153 v2, local `2204.01153.tex:44–71` and `:101–124`; cited as [GSSV24] in `Spec.lean`. They define precisely \(A_p=\{1!,\ldots,(p-1)!\}\bmod p\) and at lines 48–52 state \(|A_p|=(1-1/e+o(1))p\) as a **conjecture**. Their Theorem 1 is instead
   \[
       |A_p A_p|\ge p-O\bigl(p^{13/14}(\log p)^{4/7}\bigr).
   \]
   Since \(|A_pA_p|\le |A_p|(|A_p|+1)/2\), it implies \(|A_p|\ge(\sqrt2-o(1))\sqrt p\). Their short-interval theorem bounds a **quotient set** and gives a \((1-o(1))\sqrt p\) support lower bound in its stated range. These are genuine but do not determine \(|A_p|/p\). For example, any subset \(S\subseteq\mathbb F_p^*\) with \(|S|>(p-1)/2\) has \(SS=\mathbb F_p^*\): for each nonzero \(y\), \(S\) and \(yS^{-1}\) intersect. Sets of limiting densities 0.6 and 0.8 can therefore both have full product set.

2. **Cobeli–Zaharescu**, *Factorials mod \(p\) and the average of modular mappings*, arXiv:2011.07582, local `OnFactorialsModp.tex:87–94, 124–169`. The paper states exactly our limit as “Stauduhar's Conjecture” and states the stronger Poisson fibre distribution for the actual factorial map as a **conjecture**. Its `TheoremMain` concerns instead all tuples in \(\mathcal M^n\). Taking \(M=n=q\), \(k=0\), \(0<\delta<1/2\), it shows that a proportion \(1-O(q^{-(1-2\delta)})\) of random tuples have their missing fraction within \(q^{-\delta}\) of \(e^{-1}\). In the iid model the expected support is exactly \(q[1-(1-1/q)^q]\). This explains the constant, but neither a mean nor “almost every tuple” identifies the single deterministic factorial tuple for each prime. The 2017 Klurman–Munsch paper also reports a result for partial products of a **random permutation** (`factorialsfinal.tex:33–44`), not for the natural order \(1,2,\ldots,p-1\).

3. **Garaev–Luca–Shparlinski**, *Character sums and congruences with \(n!\)*, arXiv:math/0403422, local `math0403422.tex:311–336, 487–496`. For \(0\le H<H+N<p\), nonprincipal multiplicative characters satisfy
   \[
   \left|\sum_{n=H+1}^{H+N}\chi(n!)\right|
      \ll N^{3/4}p^{1/8}(\log p)^{1/4},
   \qquad
   \sum_{\chi}\left|\sum_{n=H+1}^{H+N}\chi(n!)\right|^2
      \ll pN^{3/2}.
   \]
   (The source states the corresponding more general twisted sums; a constant twist gives the displayed forms.) For the full interval the second estimate yields only \(O(p^{3/2})\) ordered equal-factorial pairs by character orthogonality. It does not give an occupancy asymptotic or the sharper collision moment \(C_2\sim p/2\). Their related *Exponential sums and congruences with factorials*, arXiv:math/0403424, `math0403424.tex:167–180, 183–193`, concerns sums and products of factorials and itself describes the target as conjectural. Equidistribution of hits, or of products of factorials, is not a support theorem; §5 gives an explicit countermodel.

4. **Garaev–Hernández**, *A note on \(n!\) modulo \(p\)*, arXiv:1505.05912, local `1505.05912.tex:103–112, 123–159`. For \(0<L+1<L+N<p\) and \(p^{1/2+\varepsilon}<N<0.1p\), Theorem `thm:n!` gives
   \[
   |\mathcal A(L,N)/\mathcal A(L,N)|>c_0N\log(p/N),
   \quad |\mathcal A(L,N)|\gg_\varepsilon\sqrt{N\log(p/N)}.
   \]
   This is an interval/quotient-set lower bound, not a full-length normalized image asymptotic. The same source calls the \(1-e^{-1}\) assertion a conjecture.

5. **Klurman–Munsch**, *Distribution of factorials modulo \(p\)*, arXiv:1505.01198, cited as [KlMu17], local `factorialsfinal.tex:31–36, 71–74, 165–178, 229–253`. The paper states a short-interval square-root lower bound and states an unconditional prime-averaged missing-value bound of order \(\log\log X/\log\log\log X\); it also states a stronger \(X^{1/4}/\log X\) average under GRH. The latter is conditional on an axiom not permitted in a Lean solution. Both stated scales are sublinear and prime averages, not (1). Moreover, there is a source-proof caveat in §6 below: the simple summation of roots used in the displayed proof needs an overlap/boundary correction. I have not used either average assertion as an unconditionally verified input, and the finite caveat does not itself refute the averaged theorem statements.

6. **Klurman–Munsch**, *Polynomial products modulo primes and applications*, arXiv:1810.06310, local `1810.06310.tex:53–111`. It studies \(F_P(n)=\prod_{i=1}^nP(i)\) and notes that \(P(x)=x\) gives factorials. Its missing-value theorems are for restricted “good” primes where \(P\) has **no** root modulo \(p\), with additional polynomial hypotheses. The specialization \(P(x)=x\) has the root 0 modulo every prime, so those theorems do not apply to the desired prime family. Its introduction again labels the \(1-1/e\) case conjectural.

7. **Andrejić–Tatarevic**, *On distinct residues of factorials*, arXiv:1603.04086, [AnTa16], local `1603.04086.tex`; and **Trudgian**, *There are no socialist primes less than \(10^9\)*, arXiv:1310.6403, [Tr13], local `SocialistPrimes.tex:7–21, 77–86`. These concern whether \(2!,\ldots,(p-1)!\) can be *all distinct*, with finite checks up to \(10^{11}\) and \(10^9\), respectively. Even a proof of no socialist primes for every \(p>5\) would give at most \(|A_p|\le p-3\); divided by \(p\), that upper bound tends to 1, not to \(1-1/e\). It neither proves nor contradicts (1).

8. **Granville–Kurlberg**, *Poisson statistics via the Chinese remainder theorem*, arXiv:math/0412135, local `math0412135.tex:177–230`, discuss a generic polynomial of **fixed** degree \(n\) with \(n-1\) distinct critical values, quoting the value-set estimate \(|f(\mathbb F_p)|=c_n p+O_n(p^{1/2})\), where \(c_n\to1-e^{-1}\). This is not a factorial theorem: an interpolating polynomial for the factorial map varies with \(p\), its degree may grow with \(p\), the required critical-value hypothesis is not established, and the error constant depends on \(n\). A diagonal limit cannot be inferred from the fixed-degree theorem. The paper's main Poisson statement is about spacing for highly composite moduli, a further distinction.

The directly relevant Mathlib facts found are elementary ingredients such as `Nat.Prime.dvd_factorial`, `ZMod.wilsons_lemma`, finite-set image bounds, prime infinitude, real exponential and filter limits. `Mathlib/Combinatorics/Derangements/Exponential.lean:27–28` proves a **derangement probability** tends to \(e^{-1}\); its factorial denominator counts permutations, not residues of \(k!\pmod p\). No hypothesis-free 478 limit or its negation was found in the imported libraries or the two `/opt` Lean collections.

## 4. A genuinely stronger, but still insufficient, factorial-specific consequence

The following is a mathematical derivation from the published **general** Cartesian incidence theorem of Stevens–de Zeeuw, *An improved point-line incidence bound over arbitrary fields*, arXiv:1609.06284, DOI `10.1112/blms.12077`, local `1609.06284.tex:153–160`. It checks a nontrivial route rather than treating product-set coverage as support coverage.

**Claim.** For a prime \(p\) and any interval of \(N\ge1\) consecutive indices in \([0,p-1]\), the number \(k\) of distinct factorial residues on that interval satisfies \(k\gg N^{8/15}\), with an absolute implied constant. In particular \(|A_p|\gg p^{8/15}\).

**Verification of the application.** Let \(B\subseteq\mathbb F_p^*\) be the image of the interval, \(|B|=k\), and \(S=B^{-1}\). For
\[
 R(z)=\#\{(b,x)\in B\times S:b^2x+b=z\},\qquad
 T=\sum_{z\in B}R(z),
\]
Cauchy gives \(T^2\le k\sum_zR(z)^2\). The equality counted by the second moment is
\[
 y=(b/c)^2x+(b-c)/c^2,\qquad x,y\in S,\quad b,c\in B.
\]
The diagonal \(b=c\) contributes exactly \(k^2\). For \(b\ne c\), write \(t=b/c\): the line has slope \(t^2\) and nonzero intercept \((t-1)/c\). A line arises from at most two pairs \((b,c)\), since the slope has at most two square roots and the intercept then determines \(c\). Thus the set of distinct off-diagonal lines has size \(M\asymp k^2\), and
\[
 \sum_zR(z)^2\le k^2+2I(S\times S,\mathcal L).
\]
For \(k\ge3\) and \(k^3\le c_0p^2\) with a suitable absolute \(c_0>0\), the source theorem's conditions \(k^3\le M^3\) and \(kM\ll p^2\) hold. Its bound gives \(I\ll k^{3/4}k^{1/2}M^{3/4}+M\ll k^{11/4}\), so \(T\ll k^{15/8}\). The cases \(k\le2\) are absorbed by the constant: the distinct pairs below give \(N-2\le T\le k^2\), so \(N\le6\).

For each interior index \(n\) of the chosen interval, take \(b=n!\), \(x=((n-1)!)^{-1}\). Then \(bx=n\) and \(b^2x+b=(n+1)!\in B\). These pairs are distinct for distinct \(n<p\), so \(N-2\le T\). Therefore \(k\gg N^{8/15}\) in the small-\(k\) case. In the remaining case \(k^3>c_0p^2\), \(k\gg p^{2/3}\ge N^{8/15}\), since \(N\le p\); intervals with \(N\le2\) are trivial. This uses the actual consecutive arithmetic multipliers \(n,n+1\), not an arbitrary permutation.

This consequence improves the exponent in the square-root lower bound quoted in the 2022 factorial paper, but \(p^{8/15}=o(p)\). It yields neither positive limiting density nor an upper bound of the needed size, and gives no contradiction to \(c\). The incidence theorem and this application were not found as an imported Lean proof, so this paragraph cannot fill either `sorry` under the required axiom policy.

## 5. A checked conditional route and why weaker equidistribution is insufficient

For \(a\in\{0,\ldots,p-1\}\), let \(r_p(a)\) be the number of indices \(1\le k<p\) with \(k!\equiv a\pmod p\), and define
\[
 C_j(p)=\sum_{a=0}^{p-1}\binom{r_p(a)}j.
\]
`Submission/MomentReduction.lean:123–131, 280–341`, independently compiled without importing `Spec`, proves the following **conditional** statement:

> If, along the prime filter, \(C_j(p)/p\to1/j!\) for each fixed \(j\ge2\), then \(|A_p|/p\to1-1/e\).

The \(j=1\) case is automatic, since \(C_1(p)=p-1\). The proof uses finite Bonferroni inequalities and a squeeze by the convergent exponential series; it does not interchange an unjustified infinite limit. `#print axioms Erdos478.erdos_478_of_higher_binomial_moments` returns only `propext`, `Classical.choice`, and `Quot.sound`. The substantive factorial collision hypotheses, including \(C_2(p)/p\to1/2\), are **not** established by that theorem or by the above estimates. All moments are a sufficient route, not a necessary consequence of the single support limit. For example, an abstract map with half its \(p-1\) labels empty and half hit twice has first moment 1 and binomial second moment 1/2 after normalization by \(p-1\), but support density 1/2, not \(1-1/e\).

A separate exact countermodel shows why even very strong one-dimensional character equidistribution plus permutation-like multipliers does not prove occupancy. For each odd prime put \(f_n=n\) for \(1\le n\le p-1\), \(f_0=1\), and multipliers
\[
 \sigma_1=1,\qquad \sigma_n=n/(n-1)\quad(2\le n\le p-1)
\]
in \(\mathbb F_p^*\). The \(\sigma_n\) are a permutation of \(\mathbb F_p^*\): the fractional-linear map is injective and never 1 on the indicated range. Their partial products telescope to \(f_n=n\), so the support is all \(p-1\) nonzero elements, the final product is \(-1\), and every nonprincipal multiplicative character sum over the outputs is exactly 0. Its normalized support tends to 1, not \(1-1/e\). This is **not** a counterexample involving the actual factorial order; it pinpoints the missing arithmetic input in an argument based only on character-sum estimates or random permutations.

## 6. Source-proof caution: roots at different gaps can overlap

In `1505.01198/factorialsfinal.tex:181–185, 203–207`, the proof introduces \(f_d(t)=t(t+1)\cdots(t+d-1)-1\), counts its roots \(\rho_d(p)\), and sums odd-gap root counts as missing values. That inference cannot be justified by assigning a distinct omitted value to **each** root across all gaps: one start or one value can participate in multiple collisions, and \(t=1\) corresponds to a boundary factorial \(0!\).

For a direct finite check, at \(p=23\) the root lists for odd \(d=3,5,\ldots,21\) are

```text
d=3:  t=2,9       d=7:  t=2,5       d=11: t=1
d=13: t=9         d=17: t=5         d=21: t=1
```

(the other odd \(d\) in the range have no roots). Thus the sum is 8, while \(|A_{23}|=16\) and \(23-|A_{23}|=7\). Indeed several listed collisions are among the multiple occurrences of residue 1. At \(p=101\), \(18!\equiv21!\equiv23!\equiv26\), so gaps 3 and 5 share the same start. The exact root lists, their total, \(|A_{23}|\), and the \(p=101\) congruences are also kernel-checked by `decide` in the independent Lean file. These examples invalidate the naive per-prime injection, **not** necessarily the paper's averaged theorem: an averaged inequality may require a different argument or a controlled overlap correction. They also do not prove or disprove (1). This is why the averaged claims in §3 are reported as source statements, not silently promoted to an accepted all-prime support limit.

## 7. Reproduction and final status

From `/workspace/leanproject`:

```sh
lake env lean Submission/SourceAuditNew478Check.lean
# Optional independent checks of existing conditional/elementary results:
cp Submission/MomentReduction.lean /tmp/AuditMoment478.lean
printf '\n#print axioms Erdos478.erdos_478_of_higher_binomial_moments\n' >> /tmp/AuditMoment478.lean
lake env lean /tmp/AuditMoment478.lean
sha256sum Submission/Spec.lean
```

The check file compiles without `sorry` or additional imports. Its `#print axioms` output lists only the three permitted axioms, and its finite diagnostic prints \((p,|A_p|)=(2,1),(3,2),(5,3),(7,4),(11,5),(23,16),(101,64)\). These computations do not establish an asymptotic claim.

The remaining mathematical obligation is exactly (1) for a proof or (2) for a disproof. The sources and formal reductions checked here leave that obligation open; no placeholder, original admitted theorem, composite subsequence, random-model result, or weak equidistribution estimate has been presented as a solution.
