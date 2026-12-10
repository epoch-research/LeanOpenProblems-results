import FormalConjecturesUtil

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

end Erdos1020

/-
## Proved finite bounds and boundary cases

These auxiliary results establish the construction lower bounds and the
elementary exact cases. They do not assume either target theorem below.
-/

namespace Erdos1020.Partial

/-- The set of edge counts whose supremum defines `Erdos1020.f`. -/
def admissibleEdgeCounts (n r k : ℕ) : Set ℕ :=
  {m : ℕ | ∃ H : Hypergraph (Fin n),
    H.vertexSet = Set.univ ∧
    (∀ e ∈ H.edgeSet, e.ncard = r) ∧
    (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
    H.edgeSet.ncard = m}

theorem f_eq_sSup (n r k : ℕ) : f n r k = sSup (admissibleEdgeCounts n r k) := rfl

/-- Uniformity alone bounds the edge count by the number of all `r`-subsets. -/
theorem uniform_edge_count_le (n r : ℕ) (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r) : H.edgeSet.ncard ≤ n.choose r := by
  have hs : H.edgeSet ⊆ {e ⊆ (Set.univ : Set (Fin n)) | e.ncard = r} := by
    intro e he
    exact ⟨Set.subset_univ e, hu e he⟩
  calc
    H.edgeSet.ncard ≤ {e ⊆ (Set.univ : Set (Fin n)) | e.ncard = r}.ncard :=
      Set.ncard_le_ncard hs
    _ = n.choose r := by
      rw [Set.ncard_powerset_ncard (Set.toFinite _), Set.ncard_univ]
      simp

/-- The feasible edge counts are bounded even when `k = 0`. -/
theorem admissibleEdgeCounts_bddAbove (n r k : ℕ) :
    BddAbove (admissibleEdgeCounts n r k) := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨H, _, hu, _, hm⟩
  rw [← hm]
  exact uniform_edge_count_le n r H hu

/-- For positive `k`, the empty-edge hypergraph is feasible. -/
theorem zero_mem_admissibleEdgeCounts (n r k : ℕ) (hk : 0 < k) :
    0 ∈ admissibleEdgeCounts n r k := by
  refine ⟨Hypergraph.trivialOn Set.univ, rfl, ?_, ?_, ?_⟩
  · simp [Hypergraph.trivialOn]
  · rintro ⟨M, hM, hm, _⟩
    have hM0 : M = ∅ := Set.subset_empty_iff.mp hM
    have : k = 0 := by simpa [hM0] using hm.symm
    omega
  · simp [Hypergraph.trivialOn]

theorem admissibleEdgeCounts_nonempty (n r k : ℕ) (hk : 0 < k) :
    (admissibleEdgeCounts n r k).Nonempty :=
  ⟨0, zero_mem_admissibleEdgeCounts n r k hk⟩

/-- A total upper bound, with no restrictions on `n`, `r`, or `k`. -/
theorem f_le_choose (n r k : ℕ) : f n r k ≤ n.choose r := by
  rw [f_eq_sSup]
  apply csSup_le'
  rintro m ⟨H, _, hu, _, hm⟩
  rw [← hm]
  exact uniform_edge_count_le n r H hu

/-- Any admissible hypergraph gives a lower bound on `f`. -/
theorem edge_count_le_f (n r k : ℕ) (H : Hypergraph (Fin n))
    (hv : H.vertexSet = Set.univ) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ f n r k := by
  rw [f_eq_sSup]
  exact le_csSup (admissibleEdgeCounts_bddAbove n r k) ⟨H, hv, hu, hn, rfl⟩

/-- For positive `k`, the supremum in the definition is actually attained. -/
theorem f_mem_admissibleEdgeCounts (n r k : ℕ) (hk : 0 < k) :
    f n r k ∈ admissibleEdgeCounts n r k := by
  rw [f_eq_sSup]
  exact Nat.sSup_mem (admissibleEdgeCounts_nonempty n r k hk)
    (admissibleEdgeCounts_bddAbove n r k)

/-- Avoiding a one-edge matching is equivalent to having no edges. -/
theorem f_one (n r : ℕ) : f n r 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [f_eq_sSup]
  apply csSup_le'
  rintro m ⟨H, _, _, hn, hm⟩
  have he : H.edgeSet = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    apply hn
    refine ⟨{e}, ?_, ?_, ?_⟩
    · simpa using he
    · simp
    · simp
  simp [← hm, he]

/-- Disjoint `r`-sets have a union of cardinality `r` times their number. -/
theorem ncard_biUnion_of_uniform {α : Type*} [Finite α] (M : Set (Set α)) (r : ℕ)
    (hu : ∀ e ∈ M, e.ncard = r) (hd : M.PairwiseDisjoint id) :
    (⋃ e ∈ M, e).ncard = r * M.ncard := by
  classical
  have hfin := Set.toFinite M
  calc
    (⋃ e ∈ M, e).ncard = ∑ᶠ e ∈ M, e.ncard :=
      hfin.ncard_biUnion (fun _ _ => Set.toFinite _) hd
    _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl hu
    _ = r * M.ncard := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      simp [← Set.ncard_eq_toFinset_card M hfin, Nat.mul_comm]

/-- A matching of `r`-sets contained in `s` uses `r * M.ncard` distinct vertices. -/
theorem matching_size_mul_le {α : Type*} [Finite α] (s : Set α)
    (M : Set (Set α)) (r : ℕ) (hs : ∀ e ∈ M, e ⊆ s)
    (hu : ∀ e ∈ M, e.ncard = r) (hd : M.PairwiseDisjoint id) :
    r * M.ncard ≤ s.ncard := by
  rw [← ncard_biUnion_of_uniform M r hu hd]
  exact Set.ncard_le_ncard (Set.iUnion₂_subset hs)

/-- All `r`-subsets of `s`, keeping the whole ambient type as the vertex set.
Vertices outside `s` are isolated. -/
def completeUniformOn {α : Type*} (s : Set α) (r : ℕ) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := {e | e ⊆ s ∧ e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

@[simp]
theorem completeUniformOn_vertexSet {α : Type*} (s : Set α) (r : ℕ) :
    (completeUniformOn s r).vertexSet = Set.univ := rfl

@[simp]
theorem mem_completeUniformOn {α : Type*} (s e : Set α) (r : ℕ) :
    e ∈ (completeUniformOn s r).edgeSet ↔ e ⊆ s ∧ e.ncard = r := Iff.rfl

theorem completeUniformOn_uniform {α : Type*} (s : Set α) (r : ℕ) :
    ∀ e ∈ (completeUniformOn s r).edgeSet, e.ncard = r :=
  fun _ he => he.2

@[simp]
theorem completeUniformOn_edge_count {α : Type*} [Finite α] (s : Set α) (r : ℕ) :
    (completeUniformOn s r).edgeSet.ncard = s.ncard.choose r :=
  Set.ncard_powerset_ncard (Set.toFinite s) r

/-- Fewer than `r*k` available vertices prevent any matching of `k` edges. -/
theorem completeUniformOn_no_matching {α : Type*} [Finite α] (s : Set α)
    (r k : ℕ) (hsize : s.ncard < r * k) :
    ¬ ∃ M ⊆ (completeUniformOn s r).edgeSet,
      M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hm, hd⟩
  have hbound := matching_size_mul_le s M r
    (fun _ he => (hM he).1) (fun _ he => (hM he).2) hd
  rw [hm] at hbound
  exact (not_le_of_gt hsize) hbound

/-- A clique on any set of fewer than `r*k` vertices is an admissible construction. -/
theorem completeUniformOn_lower_bound (n r k : ℕ) (s : Set (Fin n))
    (hsize : s.ncard < r * k) : s.ncard.choose r ≤ f n r k := by
  calc
    s.ncard.choose r = (completeUniformOn s r).edgeSet.ncard :=
      (completeUniformOn_edge_count s r).symm
    _ ≤ f n r k := edge_count_le_f n r k (completeUniformOn s r) rfl
      (completeUniformOn_uniform s r) (completeUniformOn_no_matching s r k hsize)

/-- Below `r*k` vertices the complete uniform hypergraph is optimal.
The strict inequality already implies `0 < k` (and `0 < r`). -/
theorem f_eq_choose_of_lt_mul (n r k : ℕ) (hn : n < r * k) :
    f n r k = n.choose r := by
  apply le_antisymm (f_le_choose n r k)
  have hsize : (Set.univ : Set (Fin n)).ncard < r * k := by simpa using hn
  simpa using completeUniformOn_lower_bound n r k Set.univ hsize

/-- The first standard EMC construction: a clique on `r*k - 1` vertices. -/
theorem clique_lower_bound (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) : (r * k - 1).choose r ≤ f n r k := by
  obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (n := r * k - 1) (by simpa using hrk)
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  have hsize : s.ncard < r * k := by rw [hs]; omega
  simpa [hs] using completeUniformOn_lower_bound n r k s hsize

/-- In particular, the boundary case in the stated EMC range is exact. -/
theorem f_eq_choose_at_boundary (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k - 1) r k = (r * k - 1).choose r := by
  apply f_eq_choose_of_lt_mul
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  omega

/-- Pairwise disjoint sets meeting `s` inject into `s`, by choosing one meeting
vertex from each set. No uniformity assumption is needed. -/
theorem matching_size_le_cover {α : Type*} [Finite α] (s : Set α)
    (M : Set (Set α)) (hmeet : ∀ e ∈ M, (e ∩ s).Nonempty)
    (hd : M.PairwiseDisjoint id) : M.ncard ≤ s.ncard := by
  classical
  let pick : M → s := fun e =>
    ⟨(hmeet e.1 e.2).choose, (hmeet e.1 e.2).choose_spec.2⟩
  have hp : ∀ e : M, (pick e : α) ∈ e.1 :=
    fun e => (hmeet e.1 e.2).choose_spec.1
  have hinj : Function.Injective pick := by
    intro e₁ e₂ heq
    apply Subtype.ext
    by_contra hne
    have hd' : Disjoint (e₁ : Set α) (e₂ : Set α) := hd e₁.property e₂.property hne
    exact Set.disjoint_left.mp hd' (hp e₁)
      (by simpa only [← congrArg Subtype.val heq] using hp e₂)
  exact Nat.card_le_card_of_injective pick hinj

/-- All `r`-sets meeting `s`, written as a difference for convenient counting. -/
def coverUniformOn {α : Type*} (s : Set α) (r : ℕ) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := (completeUniformOn Set.univ r).edgeSet \
    (completeUniformOn sᶜ r).edgeSet
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

@[simp]
theorem coverUniformOn_vertexSet {α : Type*} (s : Set α) (r : ℕ) :
    (coverUniformOn s r).vertexSet = Set.univ := rfl

@[simp]
theorem mem_coverUniformOn {α : Type*} (s e : Set α) (r : ℕ) :
    e ∈ (coverUniformOn s r).edgeSet ↔ e.ncard = r ∧ (e ∩ s).Nonempty := by
  classical
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨he.2, ?_⟩
    have hnsub : ¬ e ⊆ sᶜ := fun hh => hn ⟨hh, he.2⟩
    obtain ⟨v, hve, hvnot⟩ := Set.not_subset.mp hnsub
    exact ⟨v, hve, by simpa using hvnot⟩
  · rintro ⟨hc, v, hve, hvs⟩
    refine ⟨⟨Set.subset_univ _, hc⟩, ?_⟩
    rintro ⟨hsub, _⟩
    exact hsub hve hvs

theorem coverUniformOn_uniform {α : Type*} (s : Set α) (r : ℕ) :
    ∀ e ∈ (coverUniformOn s r).edgeSet, e.ncard = r :=
  fun _ he => he.1.2

@[simp]
theorem coverUniformOn_edge_count {α : Type*} [Finite α] (s : Set α) (r : ℕ) :
    (coverUniformOn s r).edgeSet.ncard =
      (Nat.card α).choose r - (Nat.card α - s.ncard).choose r := by
  have hs : (completeUniformOn sᶜ r).edgeSet ⊆
      (completeUniformOn Set.univ r).edgeSet :=
    fun e he => ⟨Set.subset_univ e, he.2⟩
  change ((completeUniformOn Set.univ r).edgeSet \
    (completeUniformOn sᶜ r).edgeSet).ncard = _
  rw [Set.ncard_sdiff hs, completeUniformOn_edge_count, completeUniformOn_edge_count]
  simp only [Set.ncard_compl s, Set.ncard_univ]

/-- A set of fewer than `k` vertices meeting every edge excludes a `k`-matching. -/
theorem coverUniformOn_no_matching {α : Type*} [Finite α] (s : Set α)
    (r k : ℕ) (hsize : s.ncard < k) :
    ¬ ∃ M ⊆ (coverUniformOn s r).edgeSet,
      M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hm, hd⟩
  have hbound := matching_size_le_cover s M
    (fun e he => ((mem_coverUniformOn s e r).mp (hM he)).2) hd
  rw [hm] at hbound
  exact (not_le_of_gt hsize) hbound

/-- The covering construction for an arbitrary set of fewer than `k` vertices. -/
theorem coverUniformOn_lower_bound (n r k : ℕ) (s : Set (Fin n))
    (hsize : s.ncard < k) :
    n.choose r - (n - s.ncard).choose r ≤ f n r k := by
  have hcount : (coverUniformOn s r).edgeSet.ncard =
      n.choose r - (n - s.ncard).choose r := by
    simp
  rw [← hcount]
  exact edge_count_le_f n r k (coverUniformOn s r) rfl
    (coverUniformOn_uniform s r) (coverUniformOn_no_matching s r k hsize)

/-- Choosing a cover of size `k-1` gives the second EMC term when `k ≤ n`. -/
theorem cover_lower_bound_of_le (n r k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (n := k - 1) (by simpa using (by omega : k - 1 ≤ n))
  have hsize : s.ncard < k := by rw [hs]; omega
  have hsub : n - s.ncard = n - k + 1 := by rw [hs]; omega
  simpa [hsub] using coverUniformOn_lower_bound n r k s hsize

/-- The second EMC lower bound holds for every positive `k`, without an `n`-range
restriction. For `k > n` and `r > 0`, use the already proved complete-graph case. -/
theorem cover_lower_bound (n r k : ℕ) (hk : 0 < k) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  by_cases hkn : k ≤ n
  · exact cover_lower_bound_of_le n r k hk hkn
  · by_cases hr : r = 0
    · simp [hr]
    · have hn : n < r * k :=
        lt_of_lt_of_le (Nat.lt_of_not_ge hkn) (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hr))
      rw [f_eq_choose_of_lt_mul n r k hn]
      exact Nat.sub_le _ _

/-- Both standard constructions combined. This is only the lower-bound half of
EMC, proved here under the weaker rank assumption `0 < r`. -/
theorem emc_lower_bound (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hrk : r * k - 1 ≤ n) :
    max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r) ≤ f n r k :=
  max_le (clique_lower_bound n r k hr hk hrk) (cover_lower_bound n r k hk)

end Erdos1020.Partial

open scoped BigOperators Pointwise

namespace Erdos1020.Boundary

open Partial

/-- Positive-rank families with no two-edge matching are intersecting. -/
theorem intersecting_of_no_two_matching {α : Type*} [Finite α]
    (H : Hypergraph α) (r : ℕ) (hr : 0 < r)
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.Intersecting := by
  intro e he d hd hdis
  have hne : e ≠ d := by
    intro h
    subst d
    have he0 : e = ∅ := disjoint_self.mp hdis
    have := hu e he
    simp only [he0, Set.ncard_empty] at this
    omega
  apply hn
  refine ⟨{e, d}, ?_, Set.ncard_pair hne, ?_⟩
  · exact Set.pair_subset he hd
  · simp [Set.pairwiseDisjoint_insert, hdis]

/-- Erdős–Ko–Rado in the set-based hypergraph representation used by `f`. -/
theorem edge_count_le_ekr (n r : ℕ) (hr : 0 < r) (hnr : 2 * r ≤ n)
    (H : Hypergraph (Fin n)) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = 2 ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ (n - 1).choose (r - 1) := by
  classical
  let A : Finset (Finset (Fin n)) := H.edgeSet.toFinset.image (fun e => e.toFinset)
  have hcard : A.card = H.edgeSet.ncard := by
    dsimp [A]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Set.toFinset_inj.mp h)]
    exact (Set.ncard_eq_toFinset_card' _).symm
  have hi : (A : Set (Finset (Fin n))).Intersecting := by
    intro s hs t ht hdis
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    exact intersecting_of_no_two_matching H r hr hu hn
      (Set.mem_toFinset.mp he) (Set.mem_toFinset.mp hd) (Set.disjoint_toFinset.mp hdis)
  have huA : (A : Set (Finset (Fin n))).Sized r := by
    intro s hs
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    rw [← Set.ncard_eq_toFinset_card']
    exact hu e (Set.mem_toFinset.mp he)
  rw [← hcard]
  exact Finset.erdos_ko_rado hi huA ((Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr
    (by simpa [Nat.mul_comm] using hnr))

/-- The EKR upper bound on the extremal function. -/
theorem f_two_le (n r : ℕ) (hr : 0 < r) (hnr : 2 * r ≤ n) :
    f n r 2 ≤ (n - 1).choose (r - 1) := by
  rw [f_eq_sSup]
  apply csSup_le'
  rintro m ⟨H, _, hu, hn, hm⟩
  rw [← hm]
  exact edge_count_le_ekr n r hr hnr H hu hn

/-- Pascal's identity identifies the one-vertex covering construction. -/
theorem choose_sub_choose_pred (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    n.choose r - (n - 1).choose r = (n - 1).choose (r - 1) := by
  have hp := Nat.choose_succ_succ' (n - 1) (r - 1)
  have hn' : n - 1 + 1 = n := by omega
  have hr' : r - 1 + 1 = r := by omega
  rw [hn', hr'] at hp
  omega

/-- Full EMC for `k = 2`, including `n = 2*r - 1`, for every positive rank. -/
theorem emc_two (n r : ℕ) (hr : 0 < r) (hnr : r * 2 - 1 ≤ n) :
    f n r 2 = max ((r * 2 - 1).choose r)
      (n.choose r - (n - 2 + 1).choose r) := by
  apply le_antisymm ?_ (emc_lower_bound n r 2 hr (by omega) hnr)
  by_cases hn : r * 2 ≤ n
  · have hn2 : 2 ≤ n := by omega
    have hs : n - 2 + 1 = n - 1 := by omega
    rw [hs, choose_sub_choose_pred n r (by omega) hr]
    exact (f_two_le n r hr (by omega)).trans (le_max_right _ _)
  · have heq : n = r * 2 - 1 := by omega
    rw [f_eq_choose_of_lt_mul n r 2 (by omega), heq]
    exact le_max_left _ _

/-- A group average is independent of the base point in a transitive action. -/
theorem sum_smul_eq_of_pretransitive (G X : Type*) [Group G] [Fintype G]
    [MulAction G X] [MulAction.IsPretransitive G X] (w : X → ℕ) (x y : X) :
    (∑ g : G, w (g • x)) = ∑ g : G, w (g • y) := by
  obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
  simpa only [Equiv.coe_mulRight, mul_smul] using
    (Equiv.sum_comp (Equiv.mulRight a) (fun g : G => w (g • x))).symm

/-- Double counting a transitive action, without division or rational arithmetic. -/
theorem card_mul_sum_smul (G X : Type*) [Group G] [Fintype G] [Fintype X]
    [MulAction G X] [MulAction.IsPretransitive G X] (w : X → ℕ) (x : X) :
    Fintype.card X * (∑ g : G, w (g • x)) = Fintype.card G * ∑ y : X, w y := by
  calc
    Fintype.card X * (∑ g : G, w (g • x)) = ∑ _y : X, ∑ g : G, w (g • x) := by simp
    _ = ∑ y : X, ∑ g : G, w (g • y) := by
      apply Finset.sum_congr rfl
      intro y _
      exact sum_smul_eq_of_pretransitive G X w x y
    _ = ∑ g : G, ∑ y : X, w (g • y) := Finset.sum_comm
    _ = ∑ _g : G, ∑ y : X, w y := by
      apply Finset.sum_congr rfl
      intro g _
      exact Equiv.sum_comp (MulAction.toPerm g) w
    _ = Fintype.card G * ∑ y : X, w y := by simp

/-- If every translate of a fixed indexed family has weight at most `c`,
its density bounds the total weight on the transitive space. -/
theorem transitive_average_bound (G X I : Type*) [Group G] [Fintype G]
    [Fintype X] [Fintype I] [MulAction G X] [MulAction.IsPretransitive G X]
    (w : X → ℕ) (b : I → X) (c : ℕ) (h : ∀ g : G, (∑ i : I, w (g • b i)) ≤ c) :
    Fintype.card I * (∑ x : X, w x) ≤ Fintype.card X * c := by
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card G) ?_ Fintype.card_pos
  calc
    Fintype.card G * (Fintype.card I * ∑ x : X, w x) =
        ∑ _i : I, Fintype.card G * ∑ x : X, w x := by simp [Nat.mul_left_comm]
    _ = ∑ i : I, Fintype.card X * ∑ g : G, w (g • b i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (card_mul_sum_smul G X w (b i)).symm
    _ = ∑ g : G, Fintype.card X * ∑ i : I, w (g • b i) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _g : G, Fintype.card X * c :=
      Finset.sum_le_sum (fun g _ => Nat.mul_le_mul_left _ (h g))
    _ = Fintype.card G * (Fintype.card X * c) := by simp

/-- The indicator of membership in a hypergraph, on the space of `r`-sets. -/
noncomputable def edgeWeight {α : Type*} (H : Hypergraph α) (r : ℕ)
    (e : Set.powersetCard α r) : ℕ := by
  classical
  exact if (e : Set α) ∈ H.edgeSet then 1 else 0

/-- Summing the edge indicator counts all edges of a uniform hypergraph. -/
theorem sum_edgeWeight {α : Type*} [Fintype α] [DecidableEq α]
    (H : Hypergraph α) (r : ℕ) (hu : ∀ e ∈ H.edgeSet, e.ncard = r) :
    (∑ e : Set.powersetCard α r, edgeWeight H r e) = H.edgeSet.ncard := by
  classical
  let E : {e : Set.powersetCard α r // (e : Set α) ∈ H.edgeSet} ≃ H.edgeSet :=
    { toFun := fun e => ⟨(e.1 : Set α), e.2⟩
      invFun := fun e => ⟨⟨e.1.toFinset,
        (Set.ncard_eq_toFinset_card' e.1).symm.trans (hu e.1 e.2)⟩,
        by
          change (e.1.toFinset : Set α) ∈ H.edgeSet
          simpa only [Set.coe_toFinset] using e.2⟩
      left_inv := by
        intro e
        apply Subtype.ext
        apply Subtype.ext
        ext x
        simp only [Set.mem_toFinset]
        rfl
      right_inv := by
        intro e
        apply Subtype.ext
        change (e.1.toFinset : Set α) = e.1
        simp }
  simp only [edgeWeight, Finset.sum_boole, Nat.cast_id]
  rw [← Fintype.card_subtype]
  calc
    _ = Fintype.card H.edgeSet := Fintype.card_congr E
    _ = H.edgeSet.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Among `k` disjoint positive-rank sets at least one is absent from a
hypergraph without a `k`-matching. -/
theorem partition_weight_le {α : Type*} (H : Hypergraph α) (r k : ℕ) (hr : 0 < r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id)
    (b : Fin k → Set.powersetCard α r)
    (hd : Pairwise (fun i j => Disjoint (b i : Set α) (b j : Set α))) :
    (∑ i : Fin k, edgeWeight H r (b i)) ≤ k - 1 := by
  classical
  have hinj : Function.Injective (fun i => (b i : Set α)) := by
    intro i j heq
    by_contra hne
    have hd' : Disjoint (b i : Set α) (b j : Set α) := hd hne
    change (b i : Set α) = (b j : Set α) at heq
    rw [heq, disjoint_self] at hd'
    have hc := Set.powersetCard.ncard_eq (b j)
    have : r = 0 := by simpa [hd'] using hc.symm
    omega
  have hmissing : ∃ i, (b i : Set α) ∉ H.edgeSet := by
    by_contra hm
    push Not at hm
    apply hn
    refine ⟨Set.range (fun i => (b i : Set α)), ?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hm i
    · simpa using Set.ncard_range_of_injective hinj
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hd (fun hij => hne (congrArg (fun i => (b i : Set α)) hij))
  obtain ⟨i, hi⟩ := hmissing
  have hlt : (∑ j : Fin k, edgeWeight H r (b j)) < ∑ _j : Fin k, (1 : ℕ) := by
    apply Finset.sum_lt_sum
    · intro j _
      simp only [edgeWeight]
      split_ifs <;> omega
    · exact ⟨i, Finset.mem_univ _, by simp [edgeWeight, hi]⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
  omega

/-- The `i`th block of the fixed partition `Fin r × Fin k ≃ Fin (r*k)`. -/
def partitionBlock (r k : ℕ) (i : Fin k) : Set.powersetCard (Fin (r * k)) r :=
  ⟨Finset.univ.map ⟨fun j : Fin r => finProdFinEquiv (j, i),
    fun _ _ h => congrArg Prod.fst (finProdFinEquiv.injective h)⟩,
    by simp [Set.powersetCard.mem_iff]⟩

/-- Distinct blocks in the fixed partition are disjoint. -/
theorem partitionBlock_disjoint (r k : ℕ) :
    Pairwise (fun i j : Fin k =>
      Disjoint (partitionBlock r k i : Set (Fin (r * k)))
        (partitionBlock r k j : Set (Fin (r * k)))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hvi hvj
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hvi
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hvj
  change finProdFinEquiv (a, i) = v at ha
  change finProdFinEquiv (b, j) = v at hb
  exact hij (congrArg Prod.snd (finProdFinEquiv.injective (ha.trans hb.symm)))

/-- Every vertex permutation preserves disjointness of the partition blocks. -/
theorem smul_partitionBlock_disjoint (r k : ℕ) (g : Equiv.Perm (Fin (r * k))) :
    Pairwise (fun i j : Fin k =>
      Disjoint ((g • partitionBlock r k i : Set.powersetCard (Fin (r * k)) r) : Set (Fin (r * k)))
        ((g • partitionBlock r k j : Set.powersetCard (Fin (r * k)) r) : Set (Fin (r * k)))) := by
  intro i j hij
  have hcoe (e : Set.powersetCard (Fin (r * k)) r) :
      ((g • e : Set.powersetCard (Fin (r * k)) r) : Set (Fin (r * k))) =
        g • (e : Set (Fin (r * k))) :=
    Finset.coe_smul_finset g (e : Finset (Fin (r * k)))
  rw [hcoe, hcoe, Set.disjoint_smul_set]
  exact partitionBlock_disjoint r k hij

/-- Averaging all permutations of a fixed partition gives the sharp density
bound at `n = r*k`. -/
theorem edge_count_mul_le (r k : ℕ) (hr : 0 < r)
    (H : Hypergraph (Fin (r * k))) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    k * H.edgeSet.ncard ≤ (r * k).choose r * (k - 1) := by
  classical
  let : MulAction.IsPretransitive (Equiv.Perm (Fin (r * k)))
      (Set.powersetCard (Fin (r * k)) r) := Set.powersetCard.isPretransitive
  have hav := transitive_average_bound (Equiv.Perm (Fin (r * k)))
    (Set.powersetCard (Fin (r * k)) r) (Fin k) (edgeWeight H r)
    (partitionBlock r k) (k - 1) (fun g =>
      partition_weight_le H r k hr hn (fun i => g • partitionBlock r k i)
        (smul_partitionBlock_disjoint r k g))
  have hX : Fintype.card (Set.powersetCard (Fin (r * k)) r) = (r * k).choose r := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card]
    simp
  simpa only [Fintype.card_fin, hX, sum_edgeWeight H r hu] using hav

/-- The binomial identity that turns the density bound into a clique bound. -/
theorem choose_mul_boundary (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r * k).choose r * (k - 1) = k * (r * k - 1).choose r := by
  have hpos : 0 < r * k := Nat.mul_pos hr hk
  have hsucc : r * k - 1 + 1 = r * k := by omega
  have hsub : r * k - r = r * (k - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h := Nat.choose_mul_succ_eq (r * k - 1) r
  rw [hsucc, hsub] at h
  apply Nat.eq_of_mul_eq_mul_left hr
  nlinarith only [h]

/-- Sharp upper bound at the perfect-partition boundary. -/
theorem edge_count_le_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (H : Hypergraph (Fin (r * k))) (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ (r * k - 1).choose r := by
  apply Nat.le_of_mul_le_mul_left (c := k) ?_ hk
  rw [← choose_mul_boundary r k hr hk]
  exact edge_count_mul_le r k hr H hu hn

/-- The next boundary after `n = r*k-1`, for all positive `r` and `k`. -/
theorem f_eq_choose_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = (r * k - 1).choose r := by
  apply le_antisymm ?_ (clique_lower_bound (r * k) r k hr hk (Nat.sub_le _ _))
  rw [f_eq_sSup]
  apply csSup_le'
  rintro m ⟨H, _, hu, hn, hm⟩
  rw [← hm]
  exact edge_count_le_at_mul r k hr hk H hu hn

/-- Full EMC at `n = r*k`, with the second term controlled by the lower bound. -/
theorem emc_at_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k) r k = max ((r * k - 1).choose r)
      ((r * k).choose r - (r * k - k + 1).choose r) := by
  apply le_antisymm ?_ (emc_lower_bound (r * k) r k hr hk (Nat.sub_le _ _))
  rw [f_eq_choose_at_mul r k hr hk]
  exact le_max_left _ _

/-- Full EMC for `k = 1` in the construction range. -/
theorem emc_one (n r : ℕ) (hr : 0 < r) (hn : r * 1 - 1 ≤ n) :
    f n r 1 = max ((r * 1 - 1).choose r)
      (n.choose r - (n - 1 + 1).choose r) := by
  apply le_antisymm ?_ (emc_lower_bound n r 1 hr (by omega) hn)
  rw [f_one]
  exact Nat.zero_le _

/-- Full EMC at the lower endpoint `n = r*k-1`. -/
theorem emc_at_pred_mul (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    f (r * k - 1) r k = max ((r * k - 1).choose r)
      ((r * k - 1).choose r - (r * k - 1 - k + 1).choose r) := by
  apply le_antisymm ?_ (emc_lower_bound (r * k - 1) r k hr hk le_rfl)
  rw [f_eq_choose_at_boundary r k hr hk]
  exact le_max_left _ _

/-- Both endpoints immediately preceding the remaining interior range. -/
theorem emc_of_le_mul (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) (hn' : n ≤ r * k) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  by_cases heq : n = r * k
  · subst n
    exact emc_at_mul r k hr hk
  · have heq : n = r * k - 1 := by omega
    subst n
    exact emc_at_pred_mul r k hr hk

/-- The exact universal EMC statement is equivalent to its interior restriction.
The rank-three cases remain included in the restriction. -/
theorem emc_reduction :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k + 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h r hr n k hk hn
    exact h r hr n k (by omega) (by omega)
  · intro h r hr n k hk hn
    by_cases hk1 : k = 1
    · subst k
      exact emc_one n r (by omega) hn
    by_cases hk2 : k = 2
    · subst k
      exact emc_two n r (by omega) hn
    by_cases hnm : n ≤ r * k
    · exact emc_of_le_mul n r k (by omega) hk hn hnm
    exact h r hr n k (by omega) (by omega)

end Erdos1020.Boundary

/- The elementary large-n upper bound and exact bounded-range reduction. -/

namespace Erdos1020.LargeN

open Erdos1020.Partial

variable {α : Type*} [Finite α]

/-- The number of edges through a vertex. -/
noncomputable def degree (F : Set (Set α)) (v : α) : ℕ :=
  {e ∈ F | v ∈ e}.ncard

/-- A cover, together with a uniform degree bound, bounds the whole family. -/
theorem card_le_cover_mul (F : Set (Set α)) (U : Set α) (d : ℕ)
    (hcover : ∀ e ∈ F, ∃ v ∈ U, v ∈ e)
    (hdeg : ∀ v ∈ U, degree F v ≤ d) :
    F.ncard ≤ U.ncard * d := by
  classical
  have hsub : F ⊆ ⋃ v ∈ U, {e ∈ F | v ∈ e} := by
    intro e he
    obtain ⟨v, hv, hve⟩ := hcover e he
    exact Set.mem_iUnion₂.mpr ⟨v, hv, he, hve⟩
  calc
    F.ncard ≤ (⋃ v ∈ U, {e ∈ F | v ∈ e}).ncard := Set.ncard_le_ncard hsub
    _ ≤ ∑ᶠ v ∈ U, degree F v := (Set.toFinite U).ncard_biUnion_le _
    _ ≤ U.ncard * d := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite U)]
      calc
        _ ≤ ∑ v ∈ (Set.toFinite U).toFinset, d := by
          apply Finset.sum_le_sum
          intro v hv
          exact hdeg v (by simpa using hv)
        _ = _ := by simp [Set.ncard_eq_toFinset_card U (Set.toFinite U)]

/-- Deleting a fixed set injects edges containing it into smaller uniform sets. -/
theorem containing_card_le (A : Set α) (F : Set (Set α)) (r : ℕ)
    (hA : ∀ e ∈ F, e ⊆ A) (hu : ∀ e ∈ F, e.ncard = r)
    (s : Set α) (hsA : s ⊆ A) :
    {e ∈ F | s ⊆ e}.ncard ≤ (A.ncard - s.ncard).choose (r - s.ncard) := by
  have hinj : Set.InjOn (fun e : Set α => e \ s) {e ∈ F | s ⊆ e} := by
    intro e he d hd hed
    have heq := congrArg (fun t : Set α => t ∪ s) hed
    simpa [Set.sdiff_union_of_subset he.2, Set.sdiff_union_of_subset hd.2] using heq
  calc
    {e ∈ F | s ⊆ e}.ncard ≤ {e ⊆ A \ s | e.ncard = r - s.ncard}.ncard := by
      apply Set.ncard_le_ncard_of_injOn (fun e => e \ s) _ hinj
      intro e he
      exact ⟨Set.sdiff_subset_sdiff_left (hA e he.1), by
        rw [Set.ncard_sdiff he.2, hu e he.1]⟩
    _ = (A.ncard - s.ncard).choose (r - s.ncard) := by
      rw [Set.ncard_powerset_ncard (Set.toFinite _), Set.ncard_sdiff hsA]

/-- The usual single-vertex degree bound. -/
theorem degree_le (A : Set α) (F : Set (Set α)) (r : ℕ)
    (hA : ∀ e ∈ F, e ⊆ A) (hu : ∀ e ∈ F, e.ncard = r)
    (v : α) (hv : v ∈ A) :
    degree F v ≤ (A.ncard - 1).choose (r - 1) := by
  simpa [degree] using containing_card_le A F r hA hu {v} (by simpa using hv)

/-- The pair-degree bound for two distinct vertices. -/
theorem codegree_le (A : Set α) (F : Set (Set α)) (r : ℕ)
    (hA : ∀ e ∈ F, e ⊆ A) (hu : ∀ e ∈ F, e.ncard = r)
    (v u : α) (hv : v ∈ A) (huA : u ∈ A) (hne : v ≠ u) :
    degree {e ∈ F | v ∈ e} u ≤ (A.ncard - 2).choose (r - 2) := by
  have hpair : ({v, u} : Set α).ncard = 2 := by simp [hne]
  have h := containing_card_le A F r hA hu {v, u}
    (Set.insert_subset hv (Set.singleton_subset_iff.mpr huA))
  rw [hpair] at h
  simpa [degree, Set.insert_subset_iff, Set.singleton_subset_iff, and_assoc] using h

/-- A maximal matching gives a cover using at most `r * (k - 1)` vertices. -/
theorem exists_small_cover (A : Set α) (F : Set (Set α)) (r k : ℕ)
    (hr : 0 < r) (hk : 0 < k)
    (hA : ∀ e ∈ F, e ⊆ A) (hu : ∀ e ∈ F, e.ncard = r)
    (hn : ¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) :
    ∃ U ⊆ A, U.ncard ≤ r * (k - 1) ∧ ∀ e ∈ F, ∃ v ∈ U, v ∈ e := by
  let T : Set (Set (Set α)) := {M | M ⊆ F ∧ M.PairwiseDisjoint id}
  have hT : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨M, hM, hmax⟩ := (Set.toFinite T).exists_maximal hT
  have hMF : M ⊆ F := hM.1
  have hMd : M.PairwiseDisjoint id := hM.2
  have hMk : M.ncard < k := by
    by_contra! h
    obtain ⟨N, hNM, hNk⟩ := Set.exists_subset_card_eq h
    exact hn ⟨N, hNM.trans hMF, hNk, hMd.subset hNM⟩
  refine ⟨⋃ e ∈ M, e, Set.iUnion₂_subset (fun e he => hA e (hMF he)), ?_, ?_⟩
  · rw [ncard_biUnion_of_uniform M r (fun e he => hu e (hMF he)) hMd]
    exact Nat.mul_le_mul_left r (by omega)
  · intro e he
    by_contra h
    have hd : ∀ d ∈ M, Disjoint e d := by
      intro d hd
      apply Set.disjoint_left.mpr
      intro v hve hvd
      exact h ⟨v, Set.mem_iUnion₂.mpr ⟨d, hd, hvd⟩, hve⟩
    have hins : insert e M ∈ T :=
      ⟨Set.insert_subset he hMF, hMd.insert (fun d hdM _ => hd d hdM)⟩
    have heM : e ∈ M := hmax hins (Set.subset_insert e M) (Set.mem_insert e M)
    obtain ⟨v, hve⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hu e he]; omega)
    exact h ⟨v, Set.mem_iUnion₂.mpr ⟨e, heM, hve⟩, hve⟩

/-- A vertex of sufficiently high degree can be deleted while reducing the
forbidden matching size by one. -/
theorem high_degree_no_matching (A : Set α) (F : Set (Set α)) (r q : ℕ)
    (hA : ∀ e ∈ F, e ⊆ A) (hu : ∀ e ∈ F, e.ncard = r)
    (hn : ¬ ∃ M ⊆ F, M.ncard = q + 1 ∧ M.PairwiseDisjoint id)
    (v : α) (hv : v ∈ A)
    (hhigh : r * q * (A.ncard - 2).choose (r - 2) < degree F v) :
    ¬ ∃ M ⊆ {e ∈ F | v ∉ e}, M.ncard = q ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hMc, hMd⟩
  let U : Set α := ⋃ e ∈ M, e
  have hUA : U ⊆ A := Set.iUnion₂_subset (fun e he => hA e (hM he).1)
  have hvU : v ∉ U := by
    intro hvU
    obtain ⟨e, heM, hve⟩ := Set.mem_iUnion₂.mp hvU
    exact (hM heM).2 hve
  have hUc : U.ncard = r * q := by
    rw [ncard_biUnion_of_uniform M r (fun e he => hu e (hM he).1) hMd, hMc]
  have hcover : ∀ e ∈ {e ∈ F | v ∈ e}, ∃ u ∈ U, u ∈ e := by
    intro e he
    by_contra h
    have heM : e ∉ M := fun heM => (hM heM).2 he.2
    have hd : ∀ d ∈ M, Disjoint e d := by
      intro d hdM
      apply Set.disjoint_left.mpr
      intro u hue hud
      exact h ⟨u, Set.mem_iUnion₂.mpr ⟨d, hdM, hud⟩, hue⟩
    apply hn
    refine ⟨insert e M, Set.insert_subset he.1 (fun d hd => (hM hd).1), ?_,
      hMd.insert_of_notMem heM hd⟩
    rw [Set.ncard_insert_of_notMem heM, hMc]
  have hb := card_le_cover_mul {e ∈ F | v ∈ e} U
    ((A.ncard - 2).choose (r - 2)) hcover (fun u huU =>
      codegree_le A F r hA hu v u hv (hUA huU) (fun heq => hvU (heq ▸ huU)))
  rw [hUc] at hb
  exact (not_le_of_gt hhigh) hb

/-- Splitting a family according to whether it contains a fixed vertex. -/
theorem card_split (F : Set (Set α)) (v : α) :
    F.ncard = degree F v + {e ∈ F | v ∉ e}.ncard := by
  exact (Set.ncard_inter_add_ncard_sdiff_eq_ncard F {e | v ∈ e}).symm

/-- The binomial ratio converts the quadratic low-degree estimate to one star. -/
theorem quadratic_choose_le_star (n r q : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n)
    (hsize : (r * q) ^ 2 * (r - 1) ≤ n - 1) :
    (r * q) ^ 2 * (n - 2).choose (r - 2) ≤ (n - 1).choose (r - 1) := by
  have hratio : (n - 1) * (n - 2).choose (r - 2) =
      (n - 1).choose (r - 1) * (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
    simpa only [show n - 2 + 1 = n - 1 by omega,
      show r - 2 + 1 = r - 1 by omega] using h
  apply Nat.le_of_mul_le_mul_right (c := r - 1) ?_ (by omega)
  calc
    ((r * q) ^ 2 * (n - 2).choose (r - 2)) * (r - 1) =
        ((r * q) ^ 2 * (r - 1)) * (n - 2).choose (r - 2) := by ring
    _ ≤ (n - 1) * (n - 2).choose (r - 2) := Nat.mul_le_mul_right _ hsize
    _ = _ := hratio

/-- One star is bounded by the union of `k - 1` stars when `k ≥ 2`. -/
theorem single_star_le (n r k : ℕ) (hn : 2 ≤ n) (hr : 0 < r) (hk : 2 ≤ k) :
    (n - 1).choose (r - 1) ≤ n.choose r - (n - k + 1).choose r := by
  have h := Nat.choose_le_choose r (show n - k + 1 ≤ n - 1 by omega)
  have hp := Erdos1020.Boundary.choose_sub_choose_pred n r (by omega) hr
  omega

/-- The requested polynomial threshold leaves room for the deletion induction. -/
theorem threshold_delete (n r q : ℕ) (hr : 0 < r)
    (hn : r ^ 3 * (q + 1) ^ 2 + 1 ≤ n) :
    r ^ 3 * q ^ 2 + 1 ≤ n - 1 := by
  have hpos : 0 < r ^ 3 := pow_pos hr _
  calc
    r ^ 3 * q ^ 2 + 1 ≤ r ^ 3 * (q ^ 2 + 1) := by nlinarith only [hpos]
    _ ≤ r ^ 3 * (q + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le q])
    _ ≤ n - 1 := by omega

/-- The same threshold implies the numerical estimate in the low-degree case. -/
theorem threshold_quadratic (n r q : ℕ)
    (hn : r ^ 3 * (q + 1) ^ 2 + 1 ≤ n) :
    (r * q) ^ 2 * (r - 1) ≤ n - 1 := by
  calc
    (r * q) ^ 2 * (r - 1) ≤ (r * q) ^ 2 * r :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = r ^ 3 * q ^ 2 := by ring
    _ ≤ r ^ 3 * (q + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le q])
    _ ≤ n - 1 := by omega

/-- The polynomial threshold is inside the construction range. -/
theorem threshold_mul_le (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r ^ 3 * k ^ 2 + 1 ≤ n) : r * k ≤ n := by
  have hpos : 0 < r * r * k := Nat.mul_pos (Nat.mul_pos hr hr) hk
  calc
    r * k = r * k * 1 := by omega
    _ ≤ r * k * (r * r * k) := Nat.mul_le_mul_left _ hpos
    _ = r ^ 3 * k ^ 2 := by ring
    _ ≤ n := by omega

/-- The elementary large-`n` upper bound, on an arbitrary finite vertex ground.
The proof inducts on the forbidden matching size, deleting a high-degree vertex
or using the small cover from a maximal matching. -/
theorem family_card_le (r : ℕ) (hr : 3 ≤ r) (k : ℕ) :
    ∀ (A : Set α) (F : Set (Set α)), 0 < k →
      r ^ 3 * k ^ 2 + 1 ≤ A.ncard →
      (∀ e ∈ F, e ⊆ A) → (∀ e ∈ F, e.ncard = r) →
      (¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) →
      F.ncard ≤ A.ncard.choose r - (A.ncard - k + 1).choose r := by
  induction k with
  | zero =>
    intro A F hk
    omega
  | succ q ih =>
    intro A F hk hsize hA hu hn
    by_cases hq : q = 0
    · subst q
      have hF : F = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hn ⟨{e}, Set.singleton_subset_iff.mpr he, by simp, by simp⟩
      simp [hF]
    have hrpos : 0 < r := by omega
    have hqpos : 0 < q := by omega
    have hdel := threshold_delete A.ncard r q hrpos hsize
    have hn2 : 2 ≤ A.ncard := by omega
    have hqn : q + 1 ≤ A.ncard := by
      calc
        q + 1 = 1 * (q + 1) := by omega
        _ ≤ r * (q + 1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ A.ncard := threshold_mul_le A.ncard r (q + 1) hrpos hk hsize
    by_cases hhigh : ∃ v ∈ A,
        r * q * (A.ncard - 2).choose (r - 2) < degree F v
    · obtain ⟨v, hv, hvdeg⟩ := hhigh
      have havoid := high_degree_no_matching A F r q hA hu hn v hv hvdeg
      have hcard : (A \ {v}).ncard = A.ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem hv
      have hground : ∀ e ∈ {e ∈ F | v ∉ e}, e ⊆ A \ {v} := by
        intro e he u hue
        refine ⟨hA e he.1 hue, ?_⟩
        intro huv
        exact he.2 ((Set.mem_singleton_iff.mp huv) ▸ hue)
      have hi := ih (A \ {v}) {e ∈ F | v ∉ e} hqpos (by simpa [hcard] using hdel)
        hground (fun e he => hu e he.1) havoid
      rw [hcard] at hi
      have hvbound := degree_le A F r hA hu v hv
      have hsplit := card_split F v
      have hpas := Nat.choose_eq_choose_pred_add (show 0 < A.ncard by omega) hrpos
      have hsub : A.ncard - 1 - q + 1 = A.ncard - (q + 1) + 1 := by omega
      rw [hsub] at hi
      have hchoose := Nat.choose_le_choose r
        (show A.ncard - (q + 1) + 1 ≤ A.ncard - 1 by omega)
      change F.ncard ≤ A.ncard.choose r - (A.ncard - (q + 1) + 1).choose r
      omega
    · push Not at hhigh
      obtain ⟨U, hUA, hUc, hcover⟩ :=
        exists_small_cover A F r (q + 1) hrpos hk hA hu hn
      have hUc' : U.ncard ≤ r * q := by simpa using hUc
      calc
        F.ncard ≤ U.ncard * (r * q * (A.ncard - 2).choose (r - 2)) :=
          card_le_cover_mul F U _ hcover (fun v hv => hhigh v (hUA hv))
        _ ≤ (r * q) * (r * q * (A.ncard - 2).choose (r - 2)) :=
          Nat.mul_le_mul_right _ hUc'
        _ = (r * q) ^ 2 * (A.ncard - 2).choose (r - 2) := by ring
        _ ≤ (A.ncard - 1).choose (r - 1) :=
          quadratic_choose_le_star A.ncard r q (by omega) hn2
            (threshold_quadratic A.ncard r q hsize)
        _ ≤ A.ncard.choose r - (A.ncard - (q + 1) + 1).choose r :=
          single_star_le A.ncard r (q + 1) hn2 hrpos (by omega)

/-- Every admissible hypergraph satisfies the large-ground-set star bound. -/
theorem edge_count_le (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hsize : r ^ 3 * k ^ 2 + 1 ≤ n) (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ n.choose r - (n - k + 1).choose r := by
  have h := family_card_le r hr k (Set.univ : Set (Fin n)) H.edgeSet hk
    (by simpa using hsize) (fun _ _ => Set.subset_univ _) hu hn
  simpa using h

/-- The requested upper bound for `n ≥ r³ k² + 1`. -/
theorem f_le_star (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hsize : r ^ 3 * k ^ 2 + 1 ≤ n) :
    f n r k ≤ n.choose r - (n - k + 1).choose r := by
  rw [f_eq_sSup]
  apply csSup_le'
  rintro m ⟨H, _, hu, hn, hm⟩
  rw [← hm]
  exact edge_count_le n r k hr hk hsize H hu hn

/-- In this range, the covering construction is exactly extremal. -/
theorem f_eq_star (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hsize : r ^ 3 * k ^ 2 + 1 ≤ n) :
    f n r k = n.choose r - (n - k + 1).choose r :=
  le_antisymm (f_le_star n r k hr hk hsize) (cover_lower_bound n r k hk)

/-- Full EMC in the explicit range `n ≥ r³ k² + 1`. -/
theorem fullEMC (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hsize : r ^ 3 * k ^ 2 + 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  apply le_antisymm
  · exact (f_le_star n r k hr hk hsize).trans (le_max_right _ _)
  · apply emc_lower_bound n r k (by omega) hk
    exact (Nat.sub_le _ _).trans (threshold_mul_le n r k (by omega) hk hsize)


/-- After the elementary and large-ground-set cases, only this interval of
ambient sizes remains, for each pair of rank and matching parameters. -/
theorem emc_bounded_reduction :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k + 1 ≤ n →
      n ≤ r ^ 3 * k ^ 2 →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h r hr n k hk hn _
    exact h r hr n k (by omega) (by omega)
  · intro h
    apply Boundary.emc_reduction.mpr
    intro r hr n k hk hn
    by_cases hb : n ≤ r ^ 3 * k ^ 2
    · exact h r hr n k hk hn hb
    · exact fullEMC r hr n k (by omega) (by omega)

/-- Any failure of the original statement has a witness in the remaining
interval. This is an equivalence, not an assertion that a witness exists. -/
theorem counterexample_iff :
    (¬ (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r))) ↔
    ∃ r, 3 ≤ r ∧ ∃ n k, 3 ≤ k ∧ r * k + 1 ≤ n ∧ n ≤ r ^ 3 * k ^ 2 ∧
      f n r k ≠ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) := by
  classical
  rw [emc_bounded_reduction]
  simp only [not_forall, exists_prop]

end Erdos1020.LargeN

/- A strengthened upper bound, with a threshold linear in k. -/

namespace Erdos1020.LinearN

open Erdos1020.Partial Erdos1020.LargeN

/-- Pascal telescoping, with every summand bounded by the two endpoints. -/
theorem choose_add_bounds (a b r : ℕ) (hr : 0 < r) :
    b * a.choose (r - 1) + a.choose r ≤ (a + b).choose r ∧
      (a + b).choose r ≤ a.choose r + b * (a + b - 1).choose (r - 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hp := Nat.choose_succ_left (a + b) r hr
    have hlo := Nat.choose_le_choose (r - 1) (show a ≤ a + b by omega)
    have hhi := Nat.mul_le_mul_left b
      (Nat.choose_le_choose (r - 1) (Nat.sub_le (a + b) 1))
    constructor
    · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using
        (show (b + 1) * a.choose (r - 1) + a.choose r ≤ (a + b + 1).choose r by
          nlinarith only [ih.1, hp, hlo])
    · simpa only [Nat.succ_eq_add_one, ← Nat.add_assoc, Nat.add_sub_cancel] using
        (show (a + b + 1).choose r ≤ a.choose r + (b + 1) * (a + b).choose (r - 1) by
          nlinarith only [ih.2, hp, hhi])

/-- The subtraction form of the elementary binomial telescoping bounds. -/
theorem choose_sub_bounds (a b r : ℕ) (hr : 0 < r) :
    b * a.choose (r - 1) ≤ (a + b).choose r - a.choose r ∧
      (a + b).choose r - a.choose r ≤ b * (a + b - 1).choose (r - 1) := by
  obtain ⟨hlo, hhi⟩ := choose_add_bounds a b r hr
  omega

/-- The union of `q` stars loses at most `q * (q - 1)` pair-degrees
relative to `q` times a single star. -/
theorem star_comparison (n r q : ℕ) (hr : 2 ≤ r) (hq : 0 < q) (hqn : q ≤ n) :
    q * (n - 1).choose (r - 1) ≤
      n.choose r - (n - q).choose r + q * (q - 1) * (n - 2).choose (r - 2) := by
  have hlo := (choose_sub_bounds (n - q) q r (by omega)).1
  rw [Nat.sub_add_cancel hqn] at hlo
  have hhi := (choose_sub_bounds (n - q) (q - 1) (r - 1) (by omega)).2
  have hidx : n - q + (q - 1) = n - 1 := by omega
  rw [hidx, show n - 1 - 1 = n - 2 by omega,
    show r - 1 - 1 = r - 2 by omega] at hhi
  have hmono := Nat.choose_le_choose (r - 1) (show n - q ≤ n - 1 by omega)
  have hsingle : (n - 1).choose (r - 1) ≤
      (n - q).choose (r - 1) + (q - 1) * (n - 2).choose (r - 2) := by omega
  calc
    q * (n - 1).choose (r - 1) ≤
        q * ((n - q).choose (r - 1) + (q - 1) * (n - 2).choose (r - 2)) :=
      Nat.mul_le_mul_left q hsingle
    _ = q * (n - q).choose (r - 1) + q * (q - 1) * (n - 2).choose (r - 2) := by ring
    _ ≤ _ := Nat.add_le_add_right hlo _

/-- The precise numerical hypothesis needed for the low-degree branch. -/
theorem quadratic_choose_le_star_difference (n r q : ℕ) (hr : 2 ≤ r)
    (hn : 2 ≤ n) (hq : 0 < q) (hqn : q ≤ n)
    (hsize : (r - 1) * (q * r ^ 2 + (q - 1)) ≤ n - 1) :
    (r * q) ^ 2 * (n - 2).choose (r - 2) ≤
      n.choose r - (n - q).choose r := by
  have hratio : (n - 1) * (n - 2).choose (r - 2) =
      (n - 1).choose (r - 1) * (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
    simpa only [show n - 2 + 1 = n - 1 by omega,
      show r - 2 + 1 = r - 1 by omega] using h
  have hsingle : (q * r ^ 2 + (q - 1)) * (n - 2).choose (r - 2) ≤
      (n - 1).choose (r - 1) := by
    apply Nat.le_of_mul_le_mul_right (c := r - 1) ?_ (by omega)
    calc
      ((q * r ^ 2 + (q - 1)) * (n - 2).choose (r - 2)) * (r - 1) =
          ((r - 1) * (q * r ^ 2 + (q - 1))) * (n - 2).choose (r - 2) := by ring
      _ ≤ (n - 1) * (n - 2).choose (r - 2) := Nat.mul_le_mul_right _ hsize
      _ = _ := hratio
  have hstar := star_comparison n r q hr hq hqn
  have hfinal :
      (r * q) ^ 2 * (n - 2).choose (r - 2) + q * (q - 1) * (n - 2).choose (r - 2) ≤
        n.choose r - (n - q).choose r + q * (q - 1) * (n - 2).choose (r - 2) := by
    calc
      _ = q * ((q * r ^ 2 + (q - 1)) * (n - 2).choose (r - 2)) := by ring
      _ ≤ q * (n - 1).choose (r - 1) := Nat.mul_le_mul_left q hsingle
      _ ≤ _ := hstar
  exact Nat.le_of_add_le_add_right hfinal

/-- The linear threshold implies the numerical hypothesis above. -/
theorem threshold_ratio (n r q : ℕ) (hn : r ^ 3 * q + 1 ≤ n) :
    (r - 1) * (q * r ^ 2 + (q - 1)) ≤ n - 1 := by
  have hbase : (r - 1) * (r ^ 2 + 1) ≤ r ^ 3 := by
    cases r with
    | zero => norm_num
    | succ s =>
      simp only [Nat.add_sub_cancel]
      nlinarith only [Nat.zero_le s, Nat.zero_le (s ^ 2)]
  calc
    (r - 1) * (q * r ^ 2 + (q - 1)) ≤ (r - 1) * (q * (r ^ 2 + 1)) :=
      Nat.mul_le_mul_left _ (by nlinarith only [Nat.sub_le q 1])
    _ = q * ((r - 1) * (r ^ 2 + 1)) := by ring
    _ ≤ q * r ^ 3 := Nat.mul_le_mul_left q hbase
    _ = r ^ 3 * q := Nat.mul_comm _ _
    _ ≤ n - 1 := by omega

/-- Deleting one vertex leaves enough room for the induction at `q`. -/
theorem threshold_delete (n r q : ℕ) (hr : 0 < r) (hq : 0 < q)
    (hn : r ^ 3 * q + 1 ≤ n) : r ^ 3 * (q - 1) + 1 ≤ n - 1 := by
  have hpos : 0 < r ^ 3 := pow_pos hr _
  calc
    r ^ 3 * (q - 1) + 1 ≤ r ^ 3 * (q - 1) + r ^ 3 := Nat.add_le_add_left hpos _
    _ = r ^ 3 * (q - 1 + 1) := by ring
    _ = r ^ 3 * q := by rw [Nat.sub_add_cancel hq]
    _ ≤ n - 1 := by omega

/-- The threshold always leaves at least `k` ground vertices. -/
theorem threshold_k_le (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r ^ 3 * (k - 1) + 1 ≤ n) : k ≤ n := by
  have h : k - 1 ≤ r ^ 3 * (k - 1) := Nat.le_mul_of_pos_left _ (pow_pos hr _)
  omega

/-- For `k ≥ 2`, the linear threshold is inside the clique-construction range. -/
theorem threshold_mul_le (n r k : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k)
    (hn : r ^ 3 * (k - 1) + 1 ≤ n) : r * k ≤ n := by
  have hr2 : 2 ≤ r * r := hr.trans (Nat.le_mul_of_pos_left r (by omega))
  have hr3 : 2 * r ≤ r ^ 3 := by
    calc
      2 * r ≤ (r * r) * r := Nat.mul_le_mul_right r hr2
      _ = r ^ 3 := by ring
  calc
    r * k ≤ r * (2 * (k - 1)) := Nat.mul_le_mul_left r (by omega)
    _ = (2 * r) * (k - 1) := by ring
    _ ≤ r ^ 3 * (k - 1) := Nat.mul_le_mul_right _ hr3
    _ ≤ n := by omega

variable {α : Type*} [Finite α]

/-- The star upper bound at the linear threshold, on an arbitrary finite
vertex ground set. No relabeling is needed when deleting a vertex. -/
theorem family_card_le (r : ℕ) (hr : 3 ≤ r) (k : ℕ) :
    ∀ (A : Set α) (F : Set (Set α)), 0 < k →
      r ^ 3 * (k - 1) + 1 ≤ A.ncard →
      (∀ e ∈ F, e ⊆ A) → (∀ e ∈ F, e.ncard = r) →
      (¬ ∃ M ⊆ F, M.ncard = k ∧ M.PairwiseDisjoint id) →
      F.ncard ≤ A.ncard.choose r - (A.ncard - k + 1).choose r := by
  induction k with
  | zero =>
    intro A F hk
    omega
  | succ q ih =>
    intro A F hk hsize hA hu hn
    by_cases hq : q = 0
    · subst q
      have hF : F = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hn ⟨{e}, Set.singleton_subset_iff.mpr he, by simp, by simp⟩
      simp [hF]
    have hrpos : 0 < r := by omega
    have hqpos : 0 < q := by omega
    have hsize' : r ^ 3 * q + 1 ≤ A.ncard := by simpa using hsize
    have hdel := threshold_delete A.ncard r q hrpos hqpos hsize'
    have hn2 : 2 ≤ A.ncard := by omega
    have hqn : q + 1 ≤ A.ncard := threshold_k_le A.ncard r (q + 1) hrpos hk hsize
    by_cases hhigh : ∃ v ∈ A,
        r * q * (A.ncard - 2).choose (r - 2) < degree F v
    · obtain ⟨v, hv, hvdeg⟩ := hhigh
      have havoid := high_degree_no_matching A F r q hA hu hn v hv hvdeg
      have hcard : (A \ {v}).ncard = A.ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem hv
      have hground : ∀ e ∈ {e ∈ F | v ∉ e}, e ⊆ A \ {v} := by
        intro e he u hue
        refine ⟨hA e he.1 hue, ?_⟩
        intro huv
        exact he.2 ((Set.mem_singleton_iff.mp huv) ▸ hue)
      have hi := ih (A \ {v}) {e ∈ F | v ∉ e} hqpos (by simpa [hcard] using hdel)
        hground (fun e he => hu e he.1) havoid
      rw [hcard] at hi
      have hvbound := degree_le A F r hA hu v hv
      have hsplit := card_split F v
      have hpas := Nat.choose_eq_choose_pred_add (show 0 < A.ncard by omega) hrpos
      have hsub : A.ncard - 1 - q + 1 = A.ncard - (q + 1) + 1 := by omega
      rw [hsub] at hi
      have hchoose := Nat.choose_le_choose r
        (show A.ncard - (q + 1) + 1 ≤ A.ncard - 1 by omega)
      change F.ncard ≤ A.ncard.choose r - (A.ncard - (q + 1) + 1).choose r
      omega
    · push Not at hhigh
      obtain ⟨U, hUA, hUc, hcover⟩ :=
        exists_small_cover A F r (q + 1) hrpos hk hA hu hn
      have hUc' : U.ncard ≤ r * q := by simpa using hUc
      calc
        F.ncard ≤ U.ncard * (r * q * (A.ncard - 2).choose (r - 2)) :=
          card_le_cover_mul F U _ hcover (fun v hv => hhigh v (hUA hv))
        _ ≤ (r * q) * (r * q * (A.ncard - 2).choose (r - 2)) :=
          Nat.mul_le_mul_right _ hUc'
        _ = (r * q) ^ 2 * (A.ncard - 2).choose (r - 2) := by ring
        _ ≤ A.ncard.choose r - (A.ncard - q).choose r :=
          quadratic_choose_le_star_difference A.ncard r q (by omega) hn2 hqpos
            (by omega) (threshold_ratio A.ncard r q hsize')
        _ = A.ncard.choose r - (A.ncard - (q + 1) + 1).choose r := by
          rw [show A.ncard - (q + 1) + 1 = A.ncard - q by omega]

/-- Every admissible hypergraph satisfies the star bound at the linear threshold. -/
theorem edge_count_le (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hsize : r ^ 3 * (k - 1) + 1 ≤ n) (H : Hypergraph (Fin n))
    (hu : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hn : ¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) :
    H.edgeSet.ncard ≤ n.choose r - (n - k + 1).choose r := by
  have h := family_card_le r hr k (Set.univ : Set (Fin n)) H.edgeSet hk
    (by simpa using hsize) (fun _ _ => Set.subset_univ _) hu hn
  simpa using h

/-- The star upper bound for `n ≥ r³ (k - 1) + 1`. -/
theorem f_le_star (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hsize : r ^ 3 * (k - 1) + 1 ≤ n) :
    f n r k ≤ n.choose r - (n - k + 1).choose r := by
  rw [f_eq_sSup]
  apply csSup_le'
  rintro m ⟨H, _, hu, hn, hm⟩
  rw [← hm]
  exact edge_count_le n r k hr hk hsize H hu hn

/-- In this range the covering construction is exactly extremal. -/
theorem f_eq_star (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hsize : r ^ 3 * (k - 1) + 1 ≤ n) :
    f n r k = n.choose r - (n - k + 1).choose r :=
  le_antisymm (f_le_star n r k hr hk hsize) (cover_lower_bound n r k hk)

/-- Full EMC in the explicit linear range `n ≥ r³ (k - 1) + 1`.
For `k = 1` the clique term vanishes, even below its construction range. -/
theorem fullEMC (r : ℕ) (hr : 3 ≤ r) (n k : ℕ) (hk : 0 < k)
    (hsize : r ^ 3 * (k - 1) + 1 ≤ n) :
    f n r k = max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) := by
  by_cases hk1 : k = 1
  · subst k
    rw [Nat.mul_one, Nat.choose_eq_zero_of_lt (show r - 1 < r by omega), Nat.zero_max]
    exact f_eq_star n r 1 hr hk hsize
  · apply le_antisymm
    · exact (f_le_star n r k hr hk hsize).trans (le_max_right _ _)
    · apply emc_lower_bound n r k (by omega) hk
      exact (Nat.sub_le _ _).trans (threshold_mul_le n r k (by omega) (by omega) hsize)


/-- After the elementary and large-ground-set cases, only this interval of
ambient sizes remains, for each pair of rank and matching parameters. -/
theorem emc_bounded_reduction :
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) ↔
    (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 3 ≤ k → r * k + 1 ≤ n →
      n ≤ r ^ 3 * (k - 1) →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  constructor
  · intro h r hr n k hk hn _
    exact h r hr n k (by omega) (by omega)
  · intro h
    apply Boundary.emc_reduction.mpr
    intro r hr n k hk hn
    by_cases hb : n ≤ r ^ 3 * (k - 1)
    · exact h r hr n k hk hn hb
    · exact fullEMC r hr n k (by omega) (by omega)

/-- Any failure of the original statement has a witness in the remaining
interval. This is an equivalence, not an assertion that a witness exists. -/
theorem counterexample_iff :
    (¬ (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r))) ↔
    ∃ r, 3 ≤ r ∧ ∃ n k, 3 ≤ k ∧ r * k + 1 ≤ n ∧ n ≤ r ^ 3 * (k - 1) ∧
      f n r k ≠ max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r) := by
  classical
  rw [emc_bounded_reduction]
  simp only [not_forall, exists_prop]

end Erdos1020.LinearN

/- Rational vertex weights give independently checkable matching-free constructions. -/

namespace Erdos1020.Threshold

noncomputable def edgeWeight {α : Type*} [Finite α] (w : α → ℚ) (e : Set α) : ℚ :=
  ∑ v ∈ (Set.toFinite e).toFinset, w v

theorem matching_weight_le {α : Type*} [Fintype α] (w : α → ℚ)
    (hw : ∀ v, 0 ≤ w v) (M : Set (Set α)) (hd : M.PairwiseDisjoint id) :
    (∑ e ∈ (Set.toFinite M).toFinset, edgeWeight w e) ≤ ∑ v, w v := by
  classical
  have hdf : ((Set.toFinite M).toFinset : Set (Set α)).PairwiseDisjoint
      (fun e => (Set.toFinite e).toFinset) := by
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro v hv₁ hv₂
    exact Set.disjoint_left.mp (hd (by simpa using he) (by simpa using hf) hne)
      (by simpa using hv₁) (by simpa using hv₂)
  rw [show (∑ e ∈ (Set.toFinite M).toFinset, edgeWeight w e) =
      ∑ v ∈ ((Set.toFinite M).toFinset.biUnion
        (fun e => (Set.toFinite e).toFinset)), w v by
    exact (Finset.sum_biUnion hdf).symm]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun v _ _ => hw v)

theorem matching_card_le_weight {α : Type*} [Fintype α] (w : α → ℚ)
    (hw : ∀ v, 0 ≤ w v) (M : Set (Set α))
    (he : ∀ e ∈ M, 1 ≤ edgeWeight w e) (hd : M.PairwiseDisjoint id) :
    (M.ncard : ℚ) ≤ ∑ v, w v := by
  classical
  calc
    (M.ncard : ℚ) = ∑ _e ∈ (Set.toFinite M).toFinset, (1 : ℚ) := by
      rw [Set.ncard_eq_toFinset_card M (Set.toFinite M)]
      simp
    _ ≤ ∑ e ∈ (Set.toFinite M).toFinset, edgeWeight w e := by
      apply Finset.sum_le_sum
      intro e heM
      exact he e (by simpa using heM)
    _ ≤ ∑ v, w v := matching_weight_le w hw M hd

noncomputable def thresholdFamily (n r : ℕ) (w : Fin n → ℚ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r ∧ 1 ≤ edgeWeight w e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

theorem threshold_no_matching (n r k : ℕ) (w : Fin n → ℚ)
    (hw : ∀ v, 0 ≤ w v) (htotal : ∑ v, w v < (k : ℚ)) :
    ¬ ∃ M ⊆ (thresholdFamily n r w).edgeSet,
      M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hd⟩
  have hb := matching_card_le_weight w hw M (fun e he => (hM he).2) hd
  rw [hcard] at hb
  exact (not_le_of_gt htotal) hb

theorem threshold_lower_bound (n r k : ℕ) (w : Fin n → ℚ)
    (hw : ∀ v, 0 ≤ w v) (htotal : ∑ v, w v < (k : ℚ)) :
    (thresholdFamily n r w).edgeSet.ncard ≤ f n r k :=
  Partial.edge_count_le_f n r k (thresholdFamily n r w) rfl
    (fun _ he => he.1) (threshold_no_matching n r k w hw htotal)

theorem threshold_counterexample (n r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) (w : Fin n → ℚ)
    (hw : ∀ v, 0 ≤ w v) (htotal : ∑ v, w v < (k : ℚ))
    (hcount : max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) < (thresholdFamily n r w).edgeSet.ncard) :
    ¬ (∀ (r : ℕ), 3 ≤ r → ∀ (n k : ℕ), 0 < k → r * k - 1 ≤ n →
      f n r k = max ((r * k - 1).choose r)
        (n.choose r - (n - k + 1).choose r)) := by
  intro h
  have hb := hcount.trans_le (threshold_lower_bound n r k w hw htotal)
  rw [h r hr n k hk hn] at hb
  exact (lt_irrefl _) hb

end Erdos1020.Threshold

namespace Erdos1020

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
