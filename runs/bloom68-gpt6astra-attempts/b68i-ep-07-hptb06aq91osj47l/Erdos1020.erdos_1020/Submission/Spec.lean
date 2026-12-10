import FormalConjecturesUtil
import Submission.PerfectBoundary
import Submission.ThreeMatchingRange
import Submission.CriticalReduction
import Submission.CriticalCounterexample
import Submission.SharpCrossover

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

/-- The count set in the independently proved constructions is definitionally the one defining `f`. -/
lemma f_eq_sSup (n r k : ℕ) : f n r k = sSup (admissibleEdgeCounts n r k) := rfl

/-- Both proposed extremal constructions give unconditional lower bounds. -/
theorem f_lower_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  rw [f_eq_sSup]
  exact max_lower_bound n r k (by omega) hk hrk

/-- The unresolved direction is precisely the upper bound on every admissible hypergraph. -/
theorem f_eq_max_iff_upper_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ↔
      ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤
          max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
  rw [f_eq_sSup]
  exact max_eq_iff_upper_bound r hr n k hk hrk

theorem f_one (n r : ℕ) : f n r 1 = 0 := by
  rw [f_eq_sSup]
  exact sSup_admissibleEdgeCounts_one n r

/-- The conjectured formula when the forbidden matching has at most two edges. -/
theorem formula_for_small_k (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) (hk2 : k ≤ 2) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  rw [f_eq_sSup]
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · exact formula_one r hr n (by simpa using hrk)
  · exact formula_two r (by omega) n hrk

/-- The sharp value when all `r*k` vertices would be used by a forbidden matching. -/
theorem f_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = (r * k - 1).choose r := by
  rw [f_eq_sSup]
  exact sSup_admissibleEdgeCounts_at_mul r k hr hk

/-- Both permitted boundary values `n = r*k-1` and `n = r*k` satisfy the formula. -/
theorem formula_for_n_le_mul (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) (hn : n ≤ r * k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  rw [f_eq_sSup]
  by_cases hlt : n < r * k
  · have heq : n = r * k - 1 := by omega
    subst n
    exact formula_at_min_n r k (by omega) hk
  · have heq : n = r * k := by omega
    subst n
    exact formula_at_mul r k (by omega) hk

/-- The graph matching formula for every positive forbidden matching size. -/
theorem f_rank_two (k n : ℕ) (hk : 0 < k) (hn : 2 * k - 1 ≤ n) :
    f n 2 k = max ((2 * k - 1).choose 2)
      (n.choose 2 - (n - k + 1).choose 2) :=
  formula_rank_two k n hk hn

/-- Adding isolated vertices never decreases the extremal edge count. -/
theorem f_monotone_ambient (r k : ℕ) : Monotone (fun n ↦ f n r k) :=
  sSup_admissibleEdgeCounts_mono_ambient r k

/-- The largest-vertex deletion/link recurrence after singleton shifting. -/
theorem f_succ_le (n r k : ℕ) (hr : 2 ≤ r) (hk : 0 < k)
    (hn : r * k ≤ n + 1) :
    f (n + 1) r k ≤ f n r k + f n (r - 1) k :=
  sSup_admissibleEdgeCounts_succ_le n r k hr hk hn

/-- The formula for three forbidden matching edges, ranks two through four,
and every admissible number of vertices. -/
theorem formula_for_three_small_rank (r n : ℕ) (hr : 2 ≤ r) (hr4 : r ≤ 4)
    (hn : r * 3 - 1 ≤ n) :
    f n r 3 = max ((r * 3 - 1).choose r)
      (n.choose r - (n - 3 + 1).choose r) := by
  rw [f_eq_sSup]
  exact formula_three_small_rank r n hr hr4 hn

/-- The verified non-boundary triple-system critical value. -/
theorem f_ten_three_three : f 10 3 3 = 64 := by
  rw [f_eq_sSup]
  exact sSup_admissibleEdgeCounts_10_3_3

/-- The verified non-boundary four-uniform critical value. -/
theorem f_thirteen_four_three : f 13 4 3 = 385 := by
  rw [f_eq_sSup]
  exact sSup_admissibleEdgeCounts_13_4_3

/-- Any failure of the formula has an actual excessive-edge witness, outside the proved cases. -/
theorem failure_iff_large_counterexample :
    (¬ ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    ∃ (r n k : ℕ) (H : Hypergraph (Fin n)),
      3 ≤ r ∧ 3 ≤ k ∧ r * k < n ∧ H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) <
        H.edgeSet.ncard := by
  classical
  constructor
  · intro h
    push Not at h
    obtain ⟨r, hr, n, k, hk, hrk, hne⟩ := h
    have hk3 : 3 ≤ k := by
      by_contra hsmall
      exact hne (formula_for_small_k r hr n k hk hrk (by omega))
    have hn : r * k < n := by
      by_contra hsmall
      exact hne (formula_for_n_le_mul r hr n k hk hrk (by omega))
    have hbad : ¬ ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
        (∀ e ∈ H.edgeSet, e.ncard = r) →
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
        H.edgeSet.ncard ≤
          max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) := by
      intro hu
      exact hne ((f_eq_max_iff_upper_bound r hr n k hk hrk).mpr hu)
    push Not at hbad
    obtain ⟨H, hv, hu, hm, hc⟩ := hbad
    refine ⟨r, n, k, H, hr, hk3, hn, hv, hu, ?_, hc⟩
    rintro ⟨M, hM, hcard, hdisj⟩
    exact hm M hM hcard hdisj
  · rintro ⟨r, n, k, H, hr, hk, hn, hv, hu, hm, hc⟩ h
    have hk0 : 0 < k := by omega
    have hrk : r * k - 1 ≤ n := by omega
    have hb := (f_eq_max_iff_upper_bound r hr n k hk0 hrk).mp
      (h r hr n k hk0 hrk) H hv hu hm
    omega

/-- A failure must also avoid the now-proved three-matching cases in ranks three and four. -/
theorem failure_iff_remaining_counterexample :
    (¬ ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    ∃ (r n k : ℕ) (H : Hypergraph (Fin n)),
      3 ≤ r ∧ 3 ≤ k ∧ (4 ≤ k ∨ 5 ≤ r) ∧ r * k < n ∧
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) < H.edgeSet.ncard := by
  rw [failure_iff_large_counterexample]
  constructor
  · rintro ⟨r, n, k, H, hr, hk, hn, hv, hu, hm, hc⟩
    refine ⟨r, n, k, H, hr, hk, ?_, hn, hv, hu, hm, hc⟩
    by_contra h
    have hk3 : k = 3 := by omega
    have hr4 : r ≤ 4 := by omega
    subst k
    have heq := formula_for_three_small_rank r n (by omega) hr4 (by omega)
    have hb := (f_eq_max_iff_upper_bound r hr n 3 (by decide) (by omega)).mp
      heq H hv hu hm
    omega
  · rintro ⟨r, n, k, H, hr, hk, _, hn, hv, hu, hm, hc⟩
    exact ⟨r, n, k, H, hr, hk, hn, hv, hu, hm, hc⟩

/-- Any failure already has a genuine witness in the bounded critical interval.
This is an equivalence, not an assertion that such a witness exists. -/
theorem failure_iff_critical_counterexample :
    (¬ ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    ∃ (r n k : ℕ) (H : Hypergraph (Fin n)),
      3 ≤ r ∧ 3 ≤ k ∧ r * k < n ∧ n ≤ r * k - 1 + (k - 1) ∧
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) < H.edgeSet.ncard := by
  constructor
  · intro h
    push Not at h
    obtain ⟨R, hR, n₀, k, hk, hn₀, hfail⟩ := h
    obtain ⟨r, n, H, hr, _, hk3, _, hn, hnU, hv, hu, hm, hc⟩ :=
      CriticalCounterexample.exists_critical_hypergraph_of_original_failure
        R k n₀ hR hk hn₀ hfail
    exact ⟨r, n, k, H, hr, hk3, hn, hnU, hv, hu, hm, hc⟩
  · rintro ⟨r, n, k, H, hr, hk, hn, _, hv, hu, hm, hc⟩
    apply failure_iff_large_counterexample.mpr
    exact ⟨r, n, k, H, hr, hk, hn, hv, hu, hm, hc⟩

/-- Discrete convexity further restricts any counterexample to a half-width interval. -/
theorem failure_iff_sharp_counterexample :
    (¬ ∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    ∃ (r n k : ℕ) (H : Hypergraph (Fin n)),
      3 ≤ r ∧ 3 ≤ k ∧ r * k < n ∧ n ≤ r * k + (k - 1) / 2 ∧
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) < H.edgeSet.ncard := by
  constructor
  · intro h
    push Not at h
    obtain ⟨R, hR, n₀, k, hk, hn₀, hfail⟩ := h
    have hbad : ¬ CriticalReduction.Formula R k := fun h ↦
      hfail (h.original (by omega) hk n₀ hn₀)
    obtain ⟨r,n,H,hr,_,hk3,hn,hnU,hv,hu,hm,hc⟩ :=
      CriticalCounterexample.exists_sharp_critical_hypergraph R k hR hk hbad
    refine ⟨r,n,k,H,hr,hk3,hn,hnU,hv,hu,hm,?_⟩
    have hkn : k ≤ n := by nlinarith
    simpa only [CriticalReduction.A,
      CriticalReduction.B_eq_original n r k hk hkn] using hc
  · rintro ⟨r,n,k,H,hr,hk,hn,_,hv,hu,hm,hc⟩
    exact failure_iff_large_counterexample.mpr ⟨r,n,k,H,hr,hk,hn,hv,hu,hm,hc⟩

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
