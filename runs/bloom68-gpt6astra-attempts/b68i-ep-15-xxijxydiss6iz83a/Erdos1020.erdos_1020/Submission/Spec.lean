import FormalConjecturesUtil
import Submission.PerfectBoundary
import Submission.LargeRange
import Submission.LinearRange
import Submission.KernelExtension
import Submission.KernelPascal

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

/-- The hypergraph definition agrees with the finite set-family formulation. -/
theorem f_eq_sSup_attainableCounts (n r k : ℕ) :
    f n r k = sSup (Erdos1020Aux.attainableCounts n r k) := by
  unfold f
  apply congrArg sSup
  ext m
  exact (Erdos1020Aux.mem_attainableCounts_iff_hypergraph n r k m).symm

/-- Both standard constructions give the proposed lower bound. -/
theorem formula_lower_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_lower_bound hr hk hrk

/-- The formula holds when a one-edge matching is forbidden. -/
theorem formula_one (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hrk : r * 1 - 1 ≤ n) :
    f n r 1 = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_one_formula hr hrk

/-- The two-edge case follows from Erdős–Ko–Rado, including its boundary. -/
theorem formula_two (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hrk : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_two_formula hr hrk

/-- At the complete-family boundary, every uniform family is matching-free. -/
theorem formula_boundary (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 0 < k) :
    f (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_boundary_formula hr hk

/-- Averaging permuted partitions proves the perfect-matching boundary. -/
theorem formula_perfect_boundary (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 0 < k) :
    f (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_perfect_boundary_formula hr hk

/-- The high-degree deletion dichotomy proves the exact large-vertex range. -/
theorem formula_large_range (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hlarge : r ^ 2 * (k - 1) ^ 2 * (r - 1) + 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_large_range_formula hr hk hrk hlarge

/-- A sharper count of the meeting construction gives a threshold linear in `k`. -/
theorem formula_linear_range (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hlinear : (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_linear_range_formula hr hk hrk hlinear

/-- The general family upper bound is exactly the part still required. -/
theorem formula_iff_family_upper_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
      E.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.sSup_attainableCounts_eq_iff_family_upper_bound hr hk hrk

/-- Only the strict intermediate range is needed for the general family bound.
This is a reduction, not an assertion of the intermediate-range hypothesis. -/
theorem formula_of_transition_upper_bound
    (hupper : ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      n < (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 →
      ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
      E.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) :
    ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) := by
  intro r hr n k hk hn
  by_cases hk1 : k = 1
  · subst k
    exact formula_one r hr n hn
  by_cases hk2 : k = 2
  · subst k
    exact formula_two r hr n hn
  by_cases hb : n = r * k - 1
  · subst n
    exact formula_boundary r hr k hk
  by_cases hp : n = r * k
  · subst n
    exact formula_perfect_boundary r hr k hk
  by_cases hl : (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 ≤ n
  · exact formula_linear_range r hr n k hk hn hl
  apply (formula_iff_family_upper_bound r hr n k hk hn).mpr
  exact hupper r hr n k (by omega) (by omega) (by omega)

/-- The strict intermediate-range family bound is equivalent to the full formula.
Neither direction uses the admitted conjecture below. -/
theorem formula_all_iff_transition_upper_bound :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      n < (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 →
      ∀ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
      E.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h r hr n k hk hnk _
    have hk0 : 0 < k := by omega
    have hn : r * k - 1 ≤ n := by omega
    exact (formula_iff_family_upper_bound r hr n k hk0 hn).mp (h r hr n k hk0 hn)
  · exact formula_of_transition_upper_bound

/-- A shifted family realizes the actual supremum in the specification. -/
theorem exists_shifted_extremizer (n r k : ℕ) (hk : 0 < k) :
    ∃ G : Finset (Finset (Fin n)), G.card = f n r k ∧
      (G : Set (Finset (Fin n))).Sized r ∧
      Erdos1020Aux.FinsetNoMatching G k ∧ Erdos1020Aux.IsShifted G := by
  rw [f_eq_sSup_attainableCounts]
  exact Erdos1020Aux.exists_shifted_extremizer n r k hk

/-- It is equivalent to prove the sharp bound only for fully shifted families. -/
theorem formula_iff_shifted_upper_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ G : Finset (Finset (Fin n)), (G : Set (Finset (Fin n))).Sized r →
      Erdos1020Aux.FinsetNoMatching G k → Erdos1020Aux.IsShifted G →
      G.card ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro heq G hu hm _
    have h := (formula_iff_family_upper_bound r hr n k hk hrk).mp heq
      (Erdos1020Aux.familySet G) (Erdos1020Aux.familySet_uniform hu)
      ((Erdos1020Aux.finsetNoMatching_iff_familySet G).mp hm)
    simpa using h
  · intro hupper
    apply (formula_iff_family_upper_bound r hr n k hk hrk).mpr
    intro E hu hm
    obtain ⟨G, hc, hGu, hGm, hGs⟩ := Erdos1020Aux.exists_shifted_family_of_set E hu hm
    rw [← hc]
    exact hupper G hGu hGm hGs

/-- The remaining sharp inequality can be restricted simultaneously to shifted
families and the strict intermediate parameter range. -/
theorem formula_all_iff_shifted_transition_upper_bound :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k < n →
      n < (r ^ 2 + 1) * (k - 1) * (r - 1) + 1 →
      ∀ G : Finset (Finset (Fin n)), (G : Set (Finset (Fin n))).Sized r →
      Erdos1020Aux.FinsetNoMatching G k → Erdos1020Aux.IsShifted G →
      G.card ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h r hr n k hk hnk _
    have hk0 : 0 < k := by omega
    have hn : r * k - 1 ≤ n := by omega
    exact (formula_iff_shifted_upper_bound r hr n k hk0 hn).mp (h r hr n k hk0 hn)
  · intro h
    apply formula_of_transition_upper_bound
    intro r hr n k hk hnk hlarge E hu hm
    obtain ⟨G, hc, hGu, hGm, hGs⟩ := Erdos1020Aux.exists_shifted_family_of_set E hu hm
    rw [← hc]
    exact h r hr n k hk hnk hlarge G hGu hGm hGs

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
