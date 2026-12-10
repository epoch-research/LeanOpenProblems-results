import FormalConjecturesUtil
import Submission.Foundation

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

/-- The finite supremum defining `f` is bounded by the complete uniform hypergraph. -/
lemma admissible_bddAbove (n r k : ℕ) :
    BddAbove {m : ℕ | ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m} := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, -, hu, -, rfl⟩
  simpa using uniform_family_card_le H.edgeSet r hu

lemma ncard_le_f {n r k : ℕ} (H : Hypergraph (Fin n))
    (hv : H.vertexSet = Set.univ) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ f n r k :=
  le_csSup (admissible_bddAbove n r k) ⟨H, hv, hu, hm, rfl⟩

lemma f_le_of_bound {n r k b : ℕ}
    (h : ∀ H : Hypergraph (Fin n), H.vertexSet = Set.univ →
      (∀ e ∈ H.edgeSet, e.ncard = r) →
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) →
      H.edgeSet.ncard ≤ b) : f n r k ≤ b := by
  apply csSup_le'
  rintro m ⟨H, hv, hu, hm, rfl⟩
  exact h H hv hu hm

lemma f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r := by
  apply f_le_of_bound
  intro H _ hu _
  simpa using uniform_family_card_le H.edgeSet r hu

lemma clique_lower_bound (n r k m : ℕ) (hmn : m ≤ n) (hmrk : m < r * k) :
    m.choose r ≤ f n r k := by
  obtain ⟨U, -, hU⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (by simpa using hmn)
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := {e ⊆ U | e.ncard = r}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
  have hu : ∀ e ∈ H.edgeSet, e.ncard = r := fun _ he => he.2
  have hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id :=
    clique_matching_free U r k (by simpa [hU] using hmrk)
  have hl := ncard_le_f H rfl hu hm
  change {e ⊆ U | e.ncard = r}.ncard ≤ _ at hl
  rw [Set.ncard_powerset_ncard (Set.toFinite U) r, hU] at hl
  exact hl

lemma f_eq_choose_of_lt (n r k : ℕ) (h : n < r * k) : f n r k = n.choose r :=
  Nat.le_antisymm (f_le_choose n r k) (clique_lower_bound n r k n le_rfl h)

lemma first_term_le_f (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) : (r * k - 1).choose r ≤ f n r k :=
  clique_lower_bound n r k (r * k - 1) hrk (Nat.sub_lt (Nat.mul_pos hr hk) (by decide))

lemma f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply f_le_of_bound
  intro H _ _ hm
  suffices H.edgeSet = ∅ by simp [this]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro e he
  apply hm
  exact ⟨{e}, Set.singleton_subset_iff.mpr he, by simp, Set.pairwiseDisjoint_singleton e id⟩

lemma star_lower_bound (n r k m : ℕ) (hmn : m ≤ n) (hmk : m < k) :
    n.choose r - (n - m).choose r ≤ f n r k := by
  obtain ⟨U, -, hU⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (by simpa using hmn)
  let A : Set (Set (Fin n)) := {e | e.ncard = r}
  let B : Set (Set (Fin n)) := {e ⊆ Uᶜ | e.ncard = r}
  let H : Hypergraph (Fin n) :=
    { vertexSet := Set.univ
      edgeSet := A \ B
      subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
  have hu : ∀ e ∈ H.edgeSet, e.ncard = r := fun _ he => he.1
  have hm : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id := by
    rintro ⟨M, hM, hMk, hdisj⟩
    have hmeet : ∀ e ∈ M, (e ∩ U).Nonempty := by
      intro e he
      have hnot : ¬ e ⊆ Uᶜ := fun hs => (hM he).2 ⟨hs, (hM he).1⟩
      simpa only [Set.not_subset, Set.mem_compl_iff, not_not, Set.nonempty_def,
        Set.mem_inter_iff] using hnot
    have hle := meeting_matching_card_le U M hmeet hdisj
    rw [hMk, hU] at hle
    exact hmk.not_ge hle
  have hcA : A.ncard = n.choose r := by
    have h := Set.ncard_powerset_ncard (Set.toFinite (Set.univ : Set (Fin n))) r
    simpa [A] using h
  have hcB : B.ncard = (n - m).choose r := by
    rw [show B = {e ⊆ Uᶜ | e.ncard = r} from rfl,
      Set.ncard_powerset_ncard (Set.toFinite Uᶜ) r, Set.ncard_compl, hU]
    simp
  have hBA : B ⊆ A := fun _ he => he.2
  have hcH : H.edgeSet.ncard = n.choose r - (n - m).choose r := by
    change (A \ B).ncard = _
    rw [Set.ncard_sdiff hBA, hcA, hcB]
  rw [← hcH]
  exact ncard_le_f H rfl hu hm

lemma second_term_le_f (n r k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  have hm := star_lower_bound n r k (k - 1) (by omega) (by omega)
  have hsub : n - (k - 1) = n - k + 1 := by omega
  simpa [hsub] using hm

lemma conjectured_lower_bound (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k := by
  apply max_le
  · exact first_term_le_f n r k (by omega) hk hrk
  · have hkn : k ≤ n := by
      have hm := Nat.mul_le_mul_right k hr
      omega
    exact second_term_le_f n r k hk hkn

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
