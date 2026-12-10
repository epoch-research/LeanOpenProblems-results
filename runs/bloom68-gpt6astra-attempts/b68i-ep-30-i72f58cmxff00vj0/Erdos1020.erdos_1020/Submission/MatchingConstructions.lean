import FormalConjecturesUtil

/-!
# Lower constructions for the Erdős matching problem

This file constructs the two standard uniform hypergraphs on `Fin n` with no
matching of size `k`.  It is independent of the extremal function and of the
conjectured upper bound.

* All `r`-subsets of the first `r * k - 1` vertices give
  `(r * k - 1).choose r` edges.
* All `r`-subsets meeting the first `k - 1` vertices give
  `n.choose r - (n - (k - 1)).choose r` edges.  The latter expression is rewritten
  with `n - k + 1` only under `k ≤ n`.
-/

namespace Erdos1020.Constructions

/-- The first `m` vertices of `Fin n`. -/
def initialSegment (n m : ℕ) : Set (Fin n) := {v | v.val < m}

/-- An initial segment that fits in `Fin n` has the specified cardinality. -/
theorem initialSegment_ncard (n m : ℕ) (hm : m ≤ n) :
    (initialSegment n m).ncard = m := by
  simpa only [Fin.range_castLE, initialSegment, Nat.card_fin] using
    Set.ncard_range_of_injective (Fin.castLE_injective hm)

/-- A disjoint family of `r`-element subsets of `s` uses `r * M.ncard` vertices. -/
theorem matching_vertex_bound {n r : ℕ} {s : Set (Fin n)}
    {M : Set (Set (Fin n))}
    (hsub : ∀ e ∈ M, e ⊆ s) (hu : ∀ e ∈ M, e.ncard = r)
    (hd : M.PairwiseDisjoint id) : r * M.ncard ≤ s.ncard := by
  classical
  let : Fintype M := Fintype.ofFinite M
  have hd' : Pairwise (fun a b : M =>
      Disjoint (a : Set (Fin n)) (b : Set (Fin n))) := by
    intro a b hab
    exact hd a.property b.property (fun h => hab (Subtype.ext h))
  have hc : (⋃ e : M, (e : Set (Fin n))).ncard = M.ncard * r := by
    rw [Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) hd',
      finsum_eq_sum_of_fintype]
    simp only [hu _ (Subtype.property _), Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Set.fintypeCard_eq_ncard]
  calc
    r * M.ncard = (⋃ e : M, (e : Set (Fin n))).ncard := by
      rw [hc, Nat.mul_comm]
    _ ≤ s.ncard := Set.ncard_le_ncard (Set.iUnion_subset fun e => hsub e e.property)

/-- The hypergraph on all of `Fin n` whose edges are the `r`-subsets of `s`. -/
def cliqueOn {n : ℕ} (s : Set (Fin n)) (r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e ⊆ s ∧ e.ncard = r}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

@[simp]
theorem cliqueOn_vertexSet {n : ℕ} (s : Set (Fin n)) (r : ℕ) :
    (cliqueOn s r).vertexSet = Set.univ := rfl

@[simp]
theorem mem_cliqueOn_edgeSet {n : ℕ} (s : Set (Fin n)) (r : ℕ)
    (e : Set (Fin n)) :
    e ∈ (cliqueOn s r).edgeSet ↔ e ⊆ s ∧ e.ncard = r := Iff.rfl

/-- The complete uniform hypergraph on `s` has `s.ncard.choose r` edges. -/
theorem cliqueOn_edgeSet_ncard {n : ℕ} (s : Set (Fin n)) (r : ℕ) :
    (cliqueOn s r).edgeSet.ncard = s.ncard.choose r :=
  Set.ncard_powerset_ncard (Set.toFinite s) r

/-- Too few vertices in `s` rule out a matching of size `k` in `cliqueOn s r`. -/
theorem cliqueOn_no_matching {n : ℕ} (s : Set (Fin n)) (r k : ℕ)
    (hsk : s.ncard < r * k) :
    ¬ ∃ M ⊆ (cliqueOn s r).edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hMk, hd⟩
  have hle := matching_vertex_bound
    (fun e he => (hM he).1) (fun e he => (hM he).2) hd
  rw [hMk] at hle
  exact (Nat.not_lt_of_ge hle) hsk

/-- The first lower construction: all `r`-subsets of the first `r * k - 1` vertices. -/
theorem exists_clique (n r k : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = (r * k - 1).choose r := by
  refine ⟨cliqueOn (initialSegment n (r * k - 1)) r, rfl,
    (fun _ he => he.2), ?_, ?_⟩
  · apply cliqueOn_no_matching
    rw [initialSegment_ncard n (r * k - 1) hn]
    exact Nat.sub_lt (Nat.mul_pos hr hk) (by decide)
  · rw [cliqueOn_edgeSet_ncard, initialSegment_ncard n (r * k - 1) hn]

/-- A disjoint family whose every member meets `s` has at most `s.ncard` members. -/
theorem matching_hitting_bound {n : ℕ} {s : Set (Fin n)}
    {M : Set (Set (Fin n))}
    (hmeet : ∀ e ∈ M, (e ∩ s).Nonempty) (hd : M.PairwiseDisjoint id) :
    M.ncard ≤ s.ncard := by
  classical
  let pick : M → s := fun e =>
    ⟨(hmeet e e.property).choose, (hmeet e e.property).choose_spec.2⟩
  have hp (e : M) : (pick e : Fin n) ∈ (e : Set (Fin n)) :=
    (hmeet e e.property).choose_spec.1
  have hi : Function.Injective pick := by
    intro e f hef
    apply Subtype.ext
    by_contra hne
    have hmem : (pick e : Fin n) ∈ (f : Set (Fin n)) := by
      rw [hef]
      exact hp f
    exact Set.disjoint_left.mp (hd e.property f.property hne) (hp e) hmem
  simpa only [Nat.card_coe_set_eq] using Nat.card_le_card_of_injective pick hi

/-- The hypergraph on all of `Fin n` whose edges are the `r`-sets meeting `s`. -/
def hittingOn {n : ℕ} (s : Set (Fin n)) (r : ℕ) : Hypergraph (Fin n) where
  vertexSet := Set.univ
  edgeSet := {e | e.ncard = r ∧ (e ∩ s).Nonempty}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _

@[simp]
theorem hittingOn_vertexSet {n : ℕ} (s : Set (Fin n)) (r : ℕ) :
    (hittingOn s r).vertexSet = Set.univ := rfl

@[simp]
theorem mem_hittingOn_edgeSet {n : ℕ} (s : Set (Fin n)) (r : ℕ)
    (e : Set (Fin n)) :
    e ∈ (hittingOn s r).edgeSet ↔ e.ncard = r ∧ (e ∩ s).Nonempty := Iff.rfl

/-- Meeting `s` means not being contained in its complement. -/
theorem hittingOn_edgeSet_eq_sdiff {n : ℕ} (s : Set (Fin n)) (r : ℕ) :
    (hittingOn s r).edgeSet =
      (cliqueOn (Set.univ : Set (Fin n)) r).edgeSet \ (cliqueOn sᶜ r).edgeSet := by
  classical
  ext e
  change (e.ncard = r ∧ (e ∩ s).Nonempty) ↔
    ((e ⊆ Set.univ ∧ e.ncard = r) ∧ ¬ (e ⊆ sᶜ ∧ e.ncard = r))
  constructor
  · rintro ⟨he, x, hxe, hxs⟩
    exact ⟨⟨Set.subset_univ _, he⟩, fun h => (h.1 hxe) hxs⟩
  · rintro ⟨⟨_, he⟩, h⟩
    refine ⟨he, ?_⟩
    by_contra hnon
    apply h
    refine ⟨?_, he⟩
    intro x hx
    change x ∉ s
    intro hxs
    exact hnon ⟨x, hx, hxs⟩

/-- Count all `r`-sets and subtract those contained in the complement of `s`. -/
theorem hittingOn_edgeSet_ncard {n : ℕ} (s : Set (Fin n)) (r : ℕ) :
    (hittingOn s r).edgeSet.ncard = n.choose r - (n - s.ncard).choose r := by
  have hsub : (cliqueOn sᶜ r).edgeSet ⊆
      (cliqueOn (Set.univ : Set (Fin n)) r).edgeSet :=
    fun _ he => ⟨Set.subset_univ _, he.2⟩
  rw [hittingOn_edgeSet_eq_sdiff, Set.ncard_sdiff hsub,
    cliqueOn_edgeSet_ncard, cliqueOn_edgeSet_ncard, Set.ncard_compl]
  simp

/-- Every matching in `hittingOn s r` has at most `s.ncard` edges. -/
theorem hittingOn_no_matching {n : ℕ} (s : Set (Fin n)) (r k : ℕ)
    (hsk : s.ncard < k) :
    ¬ ∃ M ⊆ (hittingOn s r).edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hMk, hd⟩
  have hle := matching_hitting_bound (fun e he => (hM he).2) hd
  rw [hMk] at hle
  exact (Nat.not_lt_of_ge hle) hsk

/-- The second lower construction, using subtraction that is valid even when `n = k - 1`.
No positivity assumption on `r` is needed for this construction. -/
theorem exists_hitting (n r k : ℕ) (hk : 0 < k) (hn : k - 1 ≤ n) :
    ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = n.choose r - (n - (k - 1)).choose r := by
  refine ⟨hittingOn (initialSegment n (k - 1)) r, rfl,
    (fun _ he => he.1), ?_, ?_⟩
  · apply hittingOn_no_matching
    rw [initialSegment_ncard n (k - 1) hn]
    exact Nat.sub_lt hk (by decide)
  · rw [hittingOn_edgeSet_ncard, initialSegment_ncard n (k - 1) hn]

/-- The second lower construction in the `n - k + 1` notation, when `k ≤ n`. -/
theorem exists_hitting_of_le (n r k : ℕ) (hk : 0 < k) (hn : k ≤ n) :
    ∃ H : Hypergraph (Fin n),
      H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = n.choose r - (n - k + 1).choose r := by
  have hsub : n - (k - 1) = n - k + 1 := by omega
  simpa only [hsub] using exists_hitting n r k hk (by omega)

end Erdos1020.Constructions
