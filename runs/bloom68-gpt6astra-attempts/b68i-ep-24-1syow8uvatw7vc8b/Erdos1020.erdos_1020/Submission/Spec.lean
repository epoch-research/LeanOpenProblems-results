import FormalConjecturesUtil
import Submission.FiniteBounds
import Submission.Intersecting
import Submission.PerfectBoundary

/-!
# Erdős Problem 1020

*References:*
- [erdosproblems.com/1020](https://www.erdosproblems.com/1020)
- [BDE76] Bollobás, B. and Daykin, D. E. and Erdős, P., *Sets of independent edges of a hypergraph*.
  Quart. J. Math. Oxford Ser. (2) (1976), 25--32.
- [Er65d] Erdős, P., *A problem on independent {$r$}-tuples*. Ann. Univ. Sci. Budapest. Eötvös Sect.
  Math. (1965), 93--95.
- [ErGa59] Erdős, P. and Gallai, T., *On maximal paths and circuits of graphs*. Acta Math. Acad.
  Sci. Hungar. (1959), 337-356 (unbound insert).
- [FLM12] Frankl, Peter and Łuczak, Tomasz and Mieczkowska, Katarzyna, *On matchings in
  hypergraphs*. Electron. J. Combin. (2012), Paper 42, 5.
- [FRR12] Frankl, Peter and Rödl, Vojtech and Ruciński, Andrzej, *On the maximum number of edges in
  a triple system not containing a disjoint family of a given size*. Combin. Probab. Comput. (2012),
  141--148.
- [Fr17] Frankl, Peter, *Proof of the {E}rdős matching conjecture in a new range*. Israel J. Math.
  (2017), 421--430.
- [Fr87] Frankl, Peter, *The shifting technique in extremal set theory*. (1987), 81--110.
- [HLS12] Huang, Hao and Loh, Po-Shen and Sudakov, Benny, *The size of a hypergraph and its matching
  number*. Combin. Probab. Comput. (2012), 442--450.
- [Kl68] Kleitman, Daniel J., *Maximal number of subsets of a finite set no {$k$} of which are
  pairwise disjoint*. J. Combinatorial Theory (1968), 157--163.
- [KoKu23] Kolupaev, Dmitriy and Kupavskii, Andrey, *Erdős matching conjecture for almost perfect
  matchings*. Discrete Math. (2023), Paper No. 113304, 9.
- [LuMi14] Łuczak, Tomasz and Mieczkowska, Katarzyna, *On {E}rdős' extremal problem on matchings in
  hypergraphs*. J. Combin. Theory Ser. A (2014), 178--194.
-/

namespace Erdos1020

/-- The maximum number of edges in an `r`-uniform hypergraph on `n` vertices containing no
matching of size `k` (i.e. no `k` pairwise vertex-disjoint edges). -/
noncomputable def f (n r k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

/-- The extremal definition is the finite maximum studied in `FiniteBounds`. -/
theorem f_eq_maxCards (n r k : ℕ) : f n r k = maxCards n r k := rfl

/-- Both standard matching-free constructions give the proposed lower bound. -/
theorem f_lowerBound {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k :=
  maxCards_lowerBound hr hk hrk

/-- The elementary upper bound counts all uniform edges. -/
theorem f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r :=
  maxCards_le_choose n r k

/-- Averaging a maximal-size collection of disjoint uniform blocks. -/
theorem f_mul_div_le {n r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    f n r k * (n / r) ≤ (k - 1) * n.choose r :=
  maxCards_mul_div_le hr hk

/-- Forbidding a one-edge matching forces the hypergraph to be edgeless. -/
theorem f_one (n r : ℕ) : f n r 1 = 0 := maxCards_one n r

/-- If a matching cannot fit in the vertex set, the complete uniform family is admissible. -/
theorem f_eq_choose_of_lt {n r k : ℕ} (hn : n < r * k) :
    f n r k = n.choose r := maxCards_eq_choose_of_lt hn

/-- The claimed formula holds at the lower boundary of the stated range. -/
theorem f_eq_formula_of_lt {n r k : ℕ} (hrk : r * k - 1 ≤ n)
    (hn : n < r * k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) :=
  maxCards_eq_formula_of_lt hrk hn

/-- Averaging perfect matchings gives the sharp clique bound at `n = r * k`. -/
theorem f_perfect_eq_choose {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = (r * k - 1).choose r :=
  maxCards_perfect_eq_choose hr hk

/-- The proposed formula holds at the perfect-matching boundary. -/
theorem f_perfect_eq_formula {r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k) :
    f (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) :=
  maxCards_perfect_eq_formula hr hk

/-- This combines both boundary cases in the range of the conjecture. -/
theorem f_eq_formula_of_le_mul {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) (hn : n ≤ r * k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  rcases lt_or_eq_of_le hn with hlt | rfl
  · exact f_eq_formula_of_lt hrk hlt
  · exact f_perfect_eq_formula hr hk

/-- The two-edge case follows from Erdős–Ko–Rado. -/
theorem f_two_eq_formula {n r : ℕ} (hr : 0 < r) (hn : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) :=
  maxCards_two_eq_formula hr hn

/-- In particular, the formula is established for both positive matching sizes at most two. -/
theorem f_eq_formula_of_small_matching {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) (hk2 : k ≤ 2) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  have hrpos : 0 < r := by omega
  interval_cases k
  · exact maxCards_one_eq_formula n r hrpos
  · exact f_two_eq_formula hrpos hrk

/-- Any failure of the formula must lie beyond the proved boundary and small-matching cases. -/
theorem formula_failure_range {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hne : f n r k ≠ max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) :
    3 ≤ k ∧ r * k + 1 ≤ n := by
  constructor
  · by_contra h
    exact hne (f_eq_formula_of_small_matching hr hk hrk (by omega))
  · by_contra h
    exact hne (f_eq_formula_of_le_mul hr hk hrk (by omega))

/-- The unresolved direction is precisely an upper bound for every admissible edge family. -/
theorem f_eq_formula_iff_family {n r k : ℕ} (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
      ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
        (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
        E.ncard ≤ max ((r * k - 1).choose r)
          (n.choose r - (n - k + 1).choose r) :=
  maxCards_eq_formula_iff_family hr hk hrk

/--
Let $f(n;r,k)$ be the maximal number of edges in an $r$-uniform hypergraph which contains no set of $k$ many independent edges.

For all $r\geq 3$, $$f(n;r,k)=\max\left(\binom{rk-1}{r}, \binom{n}{r}-\binom{n-k+1}{r}\right).$$

Note: the source states the formula with no range on `n` or `k`, but some restriction
is needed: e.g. for `r = 3`, `k = 2`, `n = 4` no two disjoint triples fit in `4`
vertices, so the left-hand side is `4.choose 3 = 4` while the right-hand side is
`5.choose 3 = 10`. We require `k ≥ 1` and `n ≥ r*k - 1`: this is the smallest `n`
accommodating the construction counted by the first term (all `r`-subsets of a fixed
`(r*k - 1)`-set), and at `n = r*k - 1` the equality holds trivially, since the complete
`r`-uniform hypergraph has no `k`-matching. The source's commentary likewise calls the
case `n < k*r` trivial.
-/
theorem erdos_1020 (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  sorry

end Erdos1020

theorem Erdos1020.erdos_1020.disproof : ¬ (type_of% @Erdos1020.erdos_1020) := sorry
