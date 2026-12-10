import FormalConjecturesUtil
import Submission.MatchingBasics
import Submission.TwoMatching
import Submission.PerfectBoundary
import Submission.ShiftedReduction
import Submission.CoreMatching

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

/-- Every admissible edge count is bounded by the complete uniform layer. -/
theorem admissible_counts_bddAbove (n r k : ℕ) :
    BddAbove {m : ℕ | ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, _, hu, _, rfl⟩
  exact EMCBasics.uniform_hypergraph_edgeSet_ncard_le H hu

/-- A valid construction contributes its edge count to the extremal maximum. -/
theorem edgeCount_le_f {n r k : ℕ} (H : Hypergraph (Fin n))
    (hv : H.vertexSet = Set.univ) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ f n r k := by
  exact le_csSup (admissible_counts_bddAbove n r k) ⟨H, hv, hu, hm, rfl⟩

/-- The extremal count never exceeds the complete uniform layer. -/
theorem f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r := by
  apply csSup_le'
  rintro m ⟨H, _, hu, _, rfl⟩
  exact EMCBasics.uniform_hypergraph_edgeSet_ncard_le H hu

/-- With a positive forbidden matching size, the extremal value is attained. -/
theorem f_attained (n r k : ℕ) (hk : 0 < k) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = f n r k := by
  apply Nat.sSup_mem _ (admissible_counts_bddAbove n r k)
  obtain ⟨H, hv, hu, hm, hc⟩ :=
    EMCBasics.exists_meetingLayer_construction (n := n) (r := r) 0 (Nat.zero_le n) hk
  exact ⟨H.edgeSet.ncard, H, hv, hu, hm, rfl⟩

/-- The extremal count is attained by a shifted finset family, whose forbidden
matching condition can already be checked in the first `r * k` vertices. -/
theorem f_attained_shifted (n r k : ℕ) (hk : 0 < k) :
    ∃ F : Finset (Finset (Fin n)), F.card = f n r k ∧
      (∀ e ∈ F, e.card = r) ∧ EMCBasics.IsShifted F ∧
      ¬ EMCBasics.HasMatching (F.filter (fun e ↦ ∀ x ∈ e, x.val < r * k)) k := by
  obtain ⟨H, _, hu, hm, hc⟩ := f_attained n r k hk
  let F := EMCBasics.finsetFamily H.edgeSet
  have huF : ∀ e ∈ F, e.card = r := by
    apply (EMCBasics.setFamily_uniform_iff F).mp
    simpa only [F, EMCBasics.setFamily_finsetFamily] using hu
  have hmF : ¬ EMCBasics.HasMatching F k := by
    intro hmatch
    apply hm
    simpa only [F, EMCBasics.setFamily_finsetFamily] using
      (EMCBasics.hasMatching_iff_setFamily F).mp hmatch
  obtain ⟨G, hcard, huG, hmG, hsG⟩ := EMCBasics.exists_shifted_family F huF hmF
  refine ⟨G, ?_, huG, hsG, ?_⟩
  · simpa only [F, EMCBasics.card_finsetFamily, hc] using hcard
  · intro hmatch
    exact hmG ((EMCBasics.hasMatching_iff_core huG hsG).mpr hmatch)

/-- Both standard constructions always give the conjectured lower bound. -/
theorem proposed_lower_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  have hkn : k ≤ n := by
    have hprod : 3 * k ≤ r * k := Nat.mul_le_mul_right k hr
    omega
  apply max_le
  · obtain ⟨H, hv, hu, hm, hc⟩ :=
      EMCBasics.exists_clique_construction (by omega : 0 < r) hk hrk
    simpa only [hc] using edgeCount_le_f H hv hu hm
  · obtain ⟨H, hv, hu, hm, hc⟩ :=
      EMCBasics.exists_cover_construction (r := r) hk hkn
    simpa only [hc] using edgeCount_le_f H hv hu hm

/-- The conjecture is exactly its remaining uniform-family upper bound. -/
theorem proposed_equality_iff_uniform_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ)
    (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ H : Set (Set (Fin n)), (∀ e ∈ H, e.ncard = r) →
      (¬ ∃ M ⊆ H, M.ncard = k ∧ M.PairwiseDisjoint id) →
      H.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h H hu hm
    simpa only [h, EMCBasics.hypergraphOfFamily_edgeSet] using
      edgeCount_le_f (EMCBasics.hypergraphOfFamily H) rfl hu hm
  · intro h
    apply Nat.le_antisymm _ (proposed_lower_bound r hr n k hk hrk)
    apply csSup_le'
    rintro m ⟨H, _, hu, hm, rfl⟩
    exact h H.edgeSet hu hm

/-- Matching-preserving left shifting reduces the unresolved upper bound to shifted
finset families, without changing the extremal value. -/
theorem proposed_equality_iff_shifted_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ)
    (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ F : Finset (Finset (Fin n)), (∀ e ∈ F, e.card = r) →
      ¬ EMCBasics.HasMatching F k → EMCBasics.IsShifted F →
      F.card ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  exact (proposed_equality_iff_uniform_bound r hr n k hk hrk).trans
    EMCBasics.uniform_bound_iff_shifted_bound

/-- In a shifted family the matching obstruction can be checked entirely on the
first `r * k` vertices. The extremal cardinality bound is still required. -/
theorem proposed_equality_iff_core_bound (r : ℕ) (hr : 3 ≤ r) (n k : ℕ)
    (hk : 0 < k) (hrk : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ F : Finset (Finset (Fin n)), (∀ e ∈ F, e.card = r) →
      EMCBasics.IsShifted F →
      ¬ EMCBasics.HasMatching (F.filter (fun e ↦ ∀ x ∈ e, x.val < r * k)) k →
      F.card ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  rw [proposed_equality_iff_shifted_bound r hr n k hk hrk]
  constructor
  · intro h F hu hs hm
    exact h F hu (fun hmatch ↦ hm ((EMCBasics.hasMatching_iff_core hu hs).mp hmatch)) hs
  · intro h F hu hm hs
    exact h F hu hs (fun hmatch ↦ hm ((EMCBasics.hasMatching_iff_core hu hs).mpr hmatch))

/-- If a matching cannot fit in the vertex set, the complete layer is extremal. -/
theorem f_eq_choose_of_lt (n r k : ℕ) (hn : n < r * k) :
    f n r k = n.choose r := by
  apply Nat.le_antisymm (f_le_choose n r k)
  obtain ⟨H, hv, hu, hm, hc⟩ :=
    EMCBasics.exists_fullLayer_construction (r := r) n le_rfl hn
  simpa only [hc] using edgeCount_le_f H hv hu hm

/-- A forbidden singleton matching forces an empty edge family. -/
theorem f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro m ⟨H, _, _, hm, rfl⟩
  have he : H.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    apply hm
    exact ⟨{e}, Set.singleton_subset_iff.mpr he,
      Set.ncard_singleton e, Set.pairwiseDisjoint_singleton e id⟩
  simp [he]

/-- The conjectured formula holds at the lower endpoint of the stated range. -/
theorem proposed_equality_at_boundary (r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k) :
    f (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - ((r * k - 1) - k + 1).choose r) := by
  rw [f_eq_choose_of_lt _ _ _ (Nat.sub_lt (Nat.mul_pos (by omega) hk) (by decide)),
    max_eq_left (Nat.sub_le _ _)]

/-- The forbidden-two-edge case is the Erdős–Ko–Rado theorem, together with
its trivial complete-layer endpoint. -/
theorem proposed_equality_two (r : ℕ) (hr : 3 ≤ r) (n : ℕ)
    (hn : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  by_cases h : n < r * 2
  · have heq : n = r * 2 - 1 := by omega
    subst n
    exact proposed_equality_at_boundary r 2 hr (by decide)
  · apply (proposed_equality_iff_uniform_bound r hr n 2 (by decide) hn).mpr
    intro H hu hm
    have hnr : 2 * r ≤ n := by omega
    have hsub : n - 1 = n - 2 + 1 := by omega
    calc
      H.ncard ≤ n.choose r - (n - 1).choose r :=
        EMCBasics.uniform_family_ncard_le_sub_of_no_two_matching H (by omega) hnr hu hm
      _ ≤ max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
        rw [hsub]
        exact le_max_right _ _

/-- At exactly `r * k` vertices, averaging a partition into `k` uniform
blocks gives the clique value. -/
theorem f_at_perfect_boundary (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = (r * k - 1).choose r := by
  apply Nat.le_antisymm
  · apply csSup_le'
    rintro m ⟨H, _, hu, hm, rfl⟩
    exact EMCBasics.perfect_boundary_ncard_le hr hk H.edgeSet hu hm
  · obtain ⟨H, hv, hu, hm, hc⟩ :=
      EMCBasics.exists_clique_construction hr hk (Nat.sub_le (r * k) 1)
    simpa only [hc] using edgeCount_le_f H hv hu hm

/-- The stated formula also holds at the first nontrivial vertex count, `n = r * k`. -/
theorem proposed_equality_at_perfect_boundary (r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k) :
    f (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  have h := proposed_lower_bound r hr (r * k) k hk (Nat.sub_le _ _)
  rw [f_at_perfect_boundary r k (by omega) hk] at h ⊢
  exact Nat.le_antisymm (le_max_left _ _) h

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
