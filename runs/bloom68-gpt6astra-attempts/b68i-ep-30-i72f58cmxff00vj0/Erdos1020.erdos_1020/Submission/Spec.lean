import FormalConjecturesUtil
import Submission.MatchingConstructions
import Submission.MatchingAveraging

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

/-- Uniform edge families have at most the size of the complete uniform family. -/
theorem edgeSet_ncard_le_choose (n r : ℕ) (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r) : H.edgeSet.ncard ≤ n.choose r := by
  calc
    H.edgeSet.ncard ≤ {e : Set (Fin n) | e ⊆ Set.univ ∧ e.ncard = r}.ncard :=
      Set.ncard_le_ncard (fun e he => ⟨Set.subset_univ _, hu e he⟩)
    _ = n.choose r := by
      simpa using Set.ncard_powerset_ncard
        (Set.finite_univ : (Set.univ : Set (Fin n)).Finite) r

/-- The supremum defining `f` is bounded; it never takes the unbounded-set junk value. -/
theorem f_candidates_bdd (n r k : ℕ) : BddAbove
    {m : ℕ | ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, _, hu, _, hc⟩
  rw [← hc]
  exact edgeSet_ncard_le_choose n r H hu

theorem f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r := by
  unfold f
  apply csSup_le'
  rintro m ⟨H, _, hu, _, hc⟩
  rw [← hc]
  exact edgeSet_ncard_le_choose n r H hu

/-- The universal edge bound is exactly the upper bound for the extremal function. -/
theorem f_le_iff (n r k b : ℕ) : f n r k ≤ b ↔
    ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
      (∀ e ∈ H.edgeSet, e.ncard = r) →
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
      H.edgeSet.ncard ≤ b := by
  constructor
  · intro h H hv hu hm
    have hle : H.edgeSet.ncard ≤ f n r k :=
      le_csSup (f_candidates_bdd n r k) ⟨H, hv, hu, hm, rfl⟩
    exact hle.trans h
  · intro h
    unfold f
    apply csSup_le'
    rintro m ⟨H, hv, hu, hm, hc⟩
    rw [← hc]
    exact h H hv hu hm

/-- In the conjecture's range the natural subtraction in its second term is untruncated. -/
theorem k_le_n (r n k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) : k ≤ n := by
  have hmul := Nat.mul_le_mul_right k hr
  omega

/-- Both standard extremal constructions are valid throughout the specified range. -/
theorem bound_le_f (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  apply max_le
  · exact le_csSup (f_candidates_bdd n r k)
      (Constructions.exists_clique n r k (by omega) hk hrk)
  · exact le_csSup (f_candidates_bdd n r k)
      (Constructions.exists_hitting_of_le n r k hk (k_le_n r n k hr hk hrk))

/-- The only remaining direction of the conjecture is the uniform-family upper bound. -/
theorem f_eq_bound_iff (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    (f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) ↔
    (∀ E : Set (Set (Fin n)),
      (∀ e ∈ E, e.ncard = r) →
      (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) →
      E.ncard ≤ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h E hu hm
    apply (f_le_iff n r k _).mp h.le
      ⟨Set.univ, E, fun _ _ => Set.subset_univ _⟩ rfl hu hm
  · intro h
    apply le_antisymm _ (bound_le_f r hr n k hk hrk)
    exact (f_le_iff n r k _).mpr (fun H _ hu hm => h H.edgeSet hu hm)

/-- No single edge can occur when even a one-edge matching is forbidden. -/
theorem f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply (f_le_iff n r 1 0).mpr
  intro H _ _ hm
  have he : H.edgeSet = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun e he =>
    hm ⟨{e}, Set.singleton_subset_iff.mpr he, Set.ncard_singleton _,
      Set.pairwiseDisjoint_singleton _ _⟩)
  simp [he]

/-- The complete uniform family is admissible if there are too few vertices for a matching. -/
theorem f_eq_choose_of_lt (n r k : ℕ) (hn : n < r * k) :
    f n r k = n.choose r := by
  apply le_antisymm (f_le_choose n r k)
  apply le_csSup (f_candidates_bdd n r k)
  refine ⟨Constructions.cliqueOn (Set.univ : Set (Fin n)) r, rfl,
    (fun _ he => he.2), ?_, ?_⟩
  · apply Constructions.cliqueOn_no_matching
    simpa using hn
  · simpa using Constructions.cliqueOn_edgeSet_ncard (Set.univ : Set (Fin n)) r

theorem bound_case_one (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : r * 1 - 1 ≤ n) :
    f n r 1 = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  have hn1 : 1 ≤ n := by omega
  have hlt : r - 1 < r := by omega
  simp [f_one, Nat.sub_add_cancel hn1, Nat.choose_eq_zero_of_lt hlt]

theorem bound_case_boundary (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 0 < k) :
    f (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  have hpos : 0 < r * k := Nat.mul_pos (by omega) hk
  rw [f_eq_choose_of_lt (r * k - 1) r k (by omega)]
  exact (max_eq_left (Nat.sub_le _ _)).symm


/-- Translate the absence of a two-edge matching to intersectingness, then apply EKR. -/
theorem edge_count_no_two (n r : ℕ) (hr : 0 < r) (hn : 2 * r ≤ n)
    (E : Set (Set (Fin n))) (hu : ∀ e ∈ E, e.ncard = r)
    (hm : ¬ ∃ M ⊆ E, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    E.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let A : Finset (Finset (Fin n)) := Finset.univ.filter fun e => (e : Set (Fin n)) ∈ E
  have hmem (e : Finset (Fin n)) : e ∈ A ↔ (e : Set (Fin n)) ∈ E := by
    simp [A]
  have hsize : (A : Set (Finset (Fin n))).Sized r := by
    intro e he
    simpa using hu (e : Set (Fin n)) ((hmem e).mp he)
  have hinter : (A : Set (Finset (Fin n))).Intersecting := by
    intro a ha b hb hd
    have hae := (hmem a).mp ha
    have hbe := (hmem b).mp hb
    have hds : Disjoint (a : Set (Fin n)) (b : Set (Fin n)) := Finset.disjoint_coe.mpr hd
    by_cases hab : (a : Set (Fin n)) = (b : Set (Fin n))
    · have he : (a : Set (Fin n)) = ∅ := by
        simpa [hab] using hds
      have hcard := hu (a : Set (Fin n)) hae
      rw [he, Set.ncard_empty] at hcard
      omega
    · apply hm
      refine ⟨{(a : Set (Fin n)), (b : Set (Fin n))}, ?_, Set.ncard_pair hab, ?_⟩
      · intro e he
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with rfl | rfl
        · exact hae
        · exact hbe
      · rw [Set.pairwiseDisjoint_insert]
        refine ⟨Set.pairwiseDisjoint_singleton _ _, ?_⟩
        intro e he _
        have : e = (b : Set (Fin n)) := Set.mem_singleton_iff.mp he
        subst e
        exact hds
  have hc : E.ncard = A.card := by
    have heq : E = (fun e : Finset (Fin n) => (e : Set (Fin n))) '' (A : Set _) := by
      ext e
      constructor
      · intro he
        refine ⟨e.toFinite.toFinset, ?_, by simp⟩
        exact (hmem _).mpr (by simpa using he)
      · rintro ⟨e, he, rfl⟩
        exact (hmem e).mp he
    rw [heq, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  rw [hc]
  exact Finset.erdos_ko_rado hinter hsize (by omega)


/-- The conjecture for a forbidden matching of size two follows from EKR. -/
theorem bound_case_two (r : ℕ) (hr : 3 ≤ r) (n : ℕ) (hn : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  by_cases hboundary : n = r * 2 - 1
  · subst n
    exact bound_case_boundary r hr 2 (by decide)
  have hnr : 2 * r ≤ n := by omega
  have hr1 : 1 ≤ r := by omega
  have hn1 : 1 ≤ n := by omega
  have hsum : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hn1, Nat.sub_add_cancel hr1] using
      Nat.choose_succ_succ (n - 1) (r - 1)
  have hdiff : n.choose r - (n - 2 + 1).choose r = (n - 1).choose (r - 1) := by
    have heq : n - 2 + 1 = n - 1 := by omega
    rw [heq, hsum, Nat.add_sub_cancel_right]
  apply le_antisymm _ (bound_le_f r hr n 2 (by decide) hn)
  apply (f_le_iff n r 2 _).mpr
  intro H _ hu hm
  apply (edge_count_no_two n r (by omega) hnr H.edgeSet hu hm).trans
  rw [← hdiff]
  exact le_max_right _ _


/-- The exact answer at the first vertex count that can support a forbidden matching. -/
theorem f_exact_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = (r * k - 1).choose r := by
  apply le_antisymm
  · apply (f_le_iff (r * k) r k _).mpr
    intro H _ hu hm
    exact Averaging.edge_count_exact_mul r k hr hk H.edgeSet hu hm
  · exact le_csSup (f_candidates_bdd (r * k) r k)
      (Constructions.exists_clique (r * k) r k hr hk (Nat.sub_le _ _))

/-- The conjecture holds at `n = r*k` by averaging perfect partitions. -/
theorem bound_case_exact (r : ℕ) (hr : 3 ≤ r) (k : ℕ) (hk : 0 < k) :
    f (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply (f_eq_bound_iff r hr (r * k) k hk (Nat.sub_le _ _)).mpr
  intro E hu hm
  exact (Averaging.edge_count_exact_mul r k (by omega) hk E hu hm).trans
    (le_max_left _ _)

/-- Any counterexample in the specified domain must lie strictly beyond both partition
boundaries and must forbid at least three edges. This uses no instance of the conjecture. -/
theorem counterexample_parameters (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n)
    (hfail : f n r k ≠ max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r)) :
    3 ≤ k ∧ r * k + 1 ≤ n := by
  have hk1 : k ≠ 1 := by
    intro he
    subst k
    exact hfail (bound_case_one r hr n hrk)
  have hk2 : k ≠ 2 := by
    intro he
    subst k
    exact hfail (bound_case_two r hr n hrk)
  have hn0 : n ≠ r * k - 1 := by
    intro he
    subst n
    exact hfail (bound_case_boundary r hr k hk)
  have hn1 : n ≠ r * k := by
    intro he
    subst n
    exact hfail (bound_case_exact r hr k hk)
  omega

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
