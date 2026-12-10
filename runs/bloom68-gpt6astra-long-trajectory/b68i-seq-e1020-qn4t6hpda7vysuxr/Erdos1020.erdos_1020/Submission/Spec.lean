import FormalConjecturesUtil
import Submission.BasicBounds
import Submission.SpecialCases
import Submission.Shifting
import Submission.CoverBound
import Submission.ChordReduction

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

/-- The two extremal constructions give the lower half of the conjectured equality. -/
theorem f_lower_bound (r n k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k :=
  Bounds.max_lower_bound n r k hr hk hn

/-- The remaining equality is precisely the upper bound for every admissible family. -/
theorem f_formula_iff_upper_bound (r n k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
      (∀ e ∈ H.edgeSet, e.ncard = r) →
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
      H.edgeSet.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h
    exact (Bounds.extremal_le_iff n r k _).mp (le_of_eq h)
  · intro h
    exact le_antisymm ((Bounds.extremal_le_iff n r k _).mpr h)
      (f_lower_bound r n k hr hk hn)

/-- Equivalently, only shifted admissible finite families need to be bounded. -/
theorem f_formula_iff_shifted_bound (r n k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ B : Finset (Finset (Fin n)), Shifting.Shifted B →
      (B : Set (Finset (Fin n))).Sized r → Shifting.NoMatching B k →
      B.card ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h
    exact Shifting.extremal_le_iff_shifted.mp (le_of_eq h)
  · intro h
    exact le_antisymm (Shifting.extremal_le_iff_shifted.mpr h)
      (f_lower_bound r n k hr hk hn)

/-- In the nontrivial range, shifted families with a cover of size at most `k`
already satisfy the star bound; only the remaining families need to be bounded. -/
theorem f_formula_iff_shifted_large_cover_bound (r n k : ℕ)
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ B : Finset (Finset (Fin n)), Shifting.Shifted B →
      (B : Set (Finset (Fin n))).Sized r → Shifting.NoMatching B k →
      (¬ ∃ A : Finset (Fin n), A.card ≤ k ∧
        ∀ e ∈ B, (e ∩ A).Nonempty) →
      B.card ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  classical
  rw [f_formula_iff_shifted_bound r n k hr hk ((Nat.sub_le _ _).trans hn)]
  constructor
  · intro h B hs hu hm _
    exact h B hs hu hm
  · intro h B hs hu hm
    by_cases hc : ∃ A : Finset (Fin n), A.card ≤ k ∧
        ∀ e ∈ B, (e ∩ A).Nonempty
    · obtain ⟨A, hA, hcover⟩ := hc
      exact (Bounds.finset_bound_of_cover B A hr hk hn hA hu hm hcover).trans
        (le_max_right _ _)
    · exact h B hs hu hm hc

/-- The elementary, perfect-partition, and Erdős–Ko–Rado cases of the formula. -/
theorem f_formula_of_small_k_or_n (r n k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) (hsmall : k ≤ 2 ∨ n ≤ r * k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  rcases hsmall with hsmall | hsmall
  · have hk' : k = 1 ∨ k = 2 := by omega
    rcases hk' with rfl | rfl
    · exact Bounds.formula_k_one n r hr
    · exact Bounds.formula_k_two n r hr hn
  · have hn' : n = r * k - 1 ∨ n = r * k := by omega
    rcases hn' with rfl | rfl
    · exact Bounds.formula_boundary r k hr hk
    · exact Bounds.formula_at_threshold r k hr hk

/-- A counterexample in the stated range must have at least three forbidden edges
and strictly more vertices than fit in a perfect matching. -/
theorem counterexample_parameters (r n k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n)
    (hfail : f n r k ≠ max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) :
    3 ≤ k ∧ r * k < n := by
  have h : ¬ (k ≤ 2 ∨ n ≤ r * k) := fun hsmall =>
    hfail (f_formula_of_small_k_or_n r n k hr hk hn hsmall)
  omega

/-- The verified trace and shadow reductions isolate a sufficient upper-bound
statement on fully critical, right-compressed blocker families. The chord remains
an explicit hypothesis of this lemma. -/
theorem f_formula_of_critical_boundary (r n k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n)
    (hchord : 2 ≤ k → ChordReduction.CriticalBoundaryChord r k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) :=
  ChordReduction.original_formula_of_criticalBoundaryChord hr hk hn hchord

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
