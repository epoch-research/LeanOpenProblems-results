import FormalConjecturesUtil

/-!
# Finite set-family groundwork for the Erdős matching problem

These lemmas count uniform families and the two standard construction families, and
bound the size of a pairwise disjoint subfamily. They do not assert the Erdős matching
conjecture. All matching statements use sets of edges, `Set.ncard`, and
`Set.PairwiseDisjoint id`.

The ambient type is `Fin n`, so every vertex set and every family of vertex sets is
finite, including when `n = 0`. Cardinality identities do not require positive `r` or
`k`. Any size assumptions needed for a construction are explicit.
-/

namespace EMCBasics

variable {n r k : ℕ}

/-- A uniform set-family has at most as many edges as the complete uniform layer. -/
theorem uniform_family_ncard_le (H : Set (Set (Fin n)))
    (huniform : ∀ e ∈ H, e.ncard = r) : H.ncard ≤ n.choose r := by
  calc
    H.ncard ≤ {e ⊆ (Set.univ : Set (Fin n)) | e.ncard = r}.ncard :=
      Set.ncard_le_ncard (fun e he ↦ ⟨Set.subset_univ e, huniform e he⟩)
    _ = n.choose r := by
      simpa using Set.ncard_powerset_ncard (Set.toFinite (Set.univ : Set (Fin n))) r

/-- The edge bound for hypergraphs; the vertex set need not be all of `Fin n`. -/
theorem uniform_hypergraph_edgeSet_ncard_le (H : Hypergraph (Fin n))
    (huniform : ∀ e ∈ H.edgeSet, e.ncard = r) : H.edgeSet.ncard ≤ n.choose r :=
  uniform_family_ncard_le H.edgeSet huniform

/-- A disjoint uniform family covers exactly `r` times its number of edges. -/
theorem ncard_biUnion_eq_mul (M : Set (Set (Fin n)))
    (huniform : ∀ e ∈ M, e.ncard = r) (hdisj : M.PairwiseDisjoint id) :
    (⋃ e ∈ M, e).ncard = r * M.ncard := by
  classical
  calc
    (⋃ e ∈ M, e).ncard = ∑ᶠ e ∈ M, e.ncard :=
      (Set.toFinite M).ncard_biUnion (fun e _ ↦ Set.toFinite e) hdisj
    _ = ∑ᶠ _ ∈ M, r := finsum_mem_congr rfl huniform
    _ = r * M.ncard := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M)]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
        ← Set.ncard_eq_toFinset_card, Nat.mul_comm]

/-- Disjoint `r`-sets contained in `S` use `r * M.ncard` distinct vertices of `S`. -/
theorem matching_mul_ncard_le_ncard (M : Set (Set (Fin n))) (S : Set (Fin n))
    (hsub : ∀ e ∈ M, e ⊆ S) (huniform : ∀ e ∈ M, e.ncard = r)
    (hdisj : M.PairwiseDisjoint id) : r * M.ncard ≤ S.ncard := by
  rw [← ncard_biUnion_eq_mul M huniform hdisj]
  exact Set.ncard_le_ncard (Set.iUnion₂_subset hsub)

/-- The preceding bound with an explicitly specified matching size. -/
theorem matching_mul_le_ncard (M : Set (Set (Fin n))) (S : Set (Fin n))
    (hsub : ∀ e ∈ M, e ⊆ S) (huniform : ∀ e ∈ M, e.ncard = r)
    (hcard : M.ncard = k) (hdisj : M.PairwiseDisjoint id) : r * k ≤ S.ncard := by
  simpa only [hcard] using matching_mul_ncard_le_ncard M S hsub huniform hdisj

/-- `k` pairwise disjoint `r`-sets in `Fin n` require `r * k ≤ n`. -/
theorem matching_mul_le (M : Set (Set (Fin n)))
    (huniform : ∀ e ∈ M, e.ncard = r) (hcard : M.ncard = k)
    (hdisj : M.PairwiseDisjoint id) : r * k ≤ n := by
  simpa using matching_mul_le_ncard M Set.univ (fun e _ ↦ Set.subset_univ e)
    huniform hcard hdisj

/-- In the range `n < r * k`, no uniform family can have a `k`-matching. -/
theorem uniform_family_no_matching_of_lt (H : Set (Set (Fin n)))
    (huniform : ∀ e ∈ H, e.ncard = r) (hn : n < r * k) :
    ¬ ∃ M ⊆ H, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hdisj⟩
  exact (Nat.not_le_of_lt hn)
    (matching_mul_le M (fun e he ↦ huniform e (hM he)) hcard hdisj)

/-- All `r`-element subsets of `S`, regarded as a family on the ambient `Fin n`. -/
def fullLayer (S : Set (Fin n)) (r : ℕ) : Set (Set (Fin n)) :=
  {e | e ⊆ S ∧ e.ncard = r}

@[simp] theorem mem_fullLayer (S e : Set (Fin n)) :
    e ∈ fullLayer S r ↔ e ⊆ S ∧ e.ncard = r := Iff.rfl

theorem fullLayer_uniform (S : Set (Fin n)) :
    ∀ e ∈ fullLayer S r, e.ncard = r := fun _ he ↦ he.2

/-- The full layer has the expected binomial cardinality, even for `r = 0` or `r > n`. -/
@[simp] theorem fullLayer_ncard (S : Set (Fin n)) (r : ℕ) :
    (fullLayer S r).ncard = S.ncard.choose r :=
  Set.ncard_powerset_ncard (Set.toFinite S) r

/-- A full layer supported on fewer than `r * k` vertices has no `k`-matching. -/
theorem fullLayer_no_matching (S : Set (Fin n)) (hS : S.ncard < r * k) :
    ¬ ∃ M ⊆ fullLayer S r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hdisj⟩
  exact (Nat.not_le_of_lt hS) (matching_mul_le_ncard M S
    (fun _ he ↦ (hM he).1) (fun _ he ↦ (hM he).2) hcard hdisj)

/-- All `r`-sets meeting `S`. In particular, the empty edge is never in this family. -/
def meetingLayer (S : Set (Fin n)) (r : ℕ) : Set (Set (Fin n)) :=
  {e | e.ncard = r ∧ (e ∩ S).Nonempty}

@[simp] theorem mem_meetingLayer (S e : Set (Fin n)) :
    e ∈ meetingLayer S r ↔ e.ncard = r ∧ (e ∩ S).Nonempty := Iff.rfl

theorem meetingLayer_uniform (S : Set (Fin n)) :
    ∀ e ∈ meetingLayer S r, e.ncard = r := fun _ he ↦ he.1

/-- Meeting `S` is equivalent to not lying in its complement. -/
theorem meetingLayer_eq_sdiff (S : Set (Fin n)) (r : ℕ) :
    meetingLayer S r = fullLayer Set.univ r \ fullLayer Sᶜ r := by
  classical
  ext e
  simp only [meetingLayer, fullLayer, Set.mem_ofPred_eq, Set.mem_sdiff,
    Set.subset_univ, true_and]
  constructor
  · rintro ⟨hr, x, hxe, hxS⟩
    exact ⟨hr, fun h ↦ (h.1 hxe) hxS⟩
  · rintro ⟨hr, h⟩
    refine ⟨hr, ?_⟩
    by_contra hn
    apply h
    refine ⟨?_, hr⟩
    intro x hxe hxS
    exact hn ⟨x, hxe, hxS⟩

/-- Count all `r`-sets and subtract those avoiding `S`; no range assumptions on `r`. -/
@[simp] theorem meetingLayer_ncard (S : Set (Fin n)) (r : ℕ) :
    (meetingLayer S r).ncard = n.choose r - (n - S.ncard).choose r := by
  have hsub : fullLayer Sᶜ r ⊆ fullLayer Set.univ r :=
    fun e he ↦ ⟨Set.subset_univ e, he.2⟩
  rw [meetingLayer_eq_sdiff, Set.ncard_sdiff hsub, fullLayer_ncard, fullLayer_ncard,
    Set.ncard_compl S]
  simp only [Set.ncard_univ, Nat.card_fin]

/-- Choosing a vertex in `e ∩ S` injects any disjoint family meeting `S` into `S`.
No uniformity or nonemptiness assumption on the ambient type is needed. -/
theorem matching_ncard_le_of_meets (M : Set (Set (Fin n))) (S : Set (Fin n))
    (hmeet : ∀ e ∈ M, (e ∩ S).Nonempty) (hdisj : M.PairwiseDisjoint id) :
    M.ncard ≤ S.ncard := by
  classical
  let f : M → Fin n := fun e ↦ (hmeet e e.property).choose
  have hfmem (e : M) : f e ∈ (e : Set (Fin n)) ∩ S :=
    (hmeet e e.property).choose_spec
  have hf : Function.Injective f := by
    intro e e' heq
    apply Subtype.ext
    apply Set.pairwiseDisjoint_iff.mp hdisj e.property e'.property
    refine ⟨f e, (hfmem e).1, ?_⟩
    rw [heq]
    exact (hfmem e').1
  have hle := Set.ncard_le_ncard_of_injOn f
    (s := Set.univ) (t := S) (fun e _ ↦ (hfmem e).2) hf.injOn
  simpa only [Set.ncard_coe] using hle

/-- Fewer than `k` covering vertices exclude a `k`-matching. This also holds for
`r = 0`, since the meeting layer then has no edges. -/
theorem meetingLayer_no_matching (S : Set (Fin n)) (hS : S.ncard < k) :
    ¬ ∃ M ⊆ meetingLayer S r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hcard, hdisj⟩
  have hle := matching_ncard_le_of_meets M S (fun _ he ↦ (hM he).2) hdisj
  rw [hcard] at hle
  exact (Nat.not_le_of_lt hS) hle

/-- Realize any set-family as a hypergraph with the entire ambient type as vertex set. -/
def hypergraphOfFamily {α : Type*} (H : Set (Set α)) : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := H
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp] theorem hypergraphOfFamily_vertexSet {α : Type*} (H : Set (Set α)) :
    (hypergraphOfFamily H).vertexSet = Set.univ := rfl

@[simp] theorem hypergraphOfFamily_edgeSet {α : Type*} (H : Set (Set α)) :
    (hypergraphOfFamily H).edgeSet = H := rfl

/-- The full-layer construction in the hypergraph format used by extremal edge counts. -/
theorem exists_fullLayer_hypergraph (S : Set (Fin n)) (hS : S.ncard < r * k) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = S.ncard.choose r :=
  ⟨hypergraphOfFamily (fullLayer S r), rfl, fullLayer_uniform S,
    fullLayer_no_matching S hS, fullLayer_ncard S r⟩

/-- The meeting-layer construction in the same hypergraph format. -/
theorem exists_meetingLayer_hypergraph (S : Set (Fin n)) (hS : S.ncard < k) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = n.choose r - (n - S.ncard).choose r :=
  ⟨hypergraphOfFamily (meetingLayer S r), rfl, meetingLayer_uniform S,
    meetingLayer_no_matching S hS, meetingLayer_ncard S r⟩

/-- A full-layer witness on `m` vertices. Both the embedding condition `m ≤ n` and
the obstruction `m < r * k` are explicit. -/
theorem exists_fullLayer_construction (m : ℕ) (hm : m ≤ n) (hmk : m < r * k) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = m.choose r := by
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (by simpa using hm)
  simpa only [hS] using exists_fullLayer_hypergraph S (by simpa only [hS] using hmk)

/-- A meeting-layer witness with a cover of size `s`. The hypothesis `s ≤ n` is
necessary to choose that cover; `s < k` excludes a matching of size `k`. -/
theorem exists_meetingLayer_construction (s : ℕ) (hs : s ≤ n) (hsk : s < k) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = n.choose r - (n - s).choose r := by
  obtain ⟨S, _, hS⟩ := Set.exists_subset_card_eq
    (s := (Set.univ : Set (Fin n))) (by simpa using hs)
  simpa only [hS] using exists_meetingLayer_hypergraph (r := r) S
    (by simpa only [hS] using hsk)

/-- The standard clique witness. Positivity ensures `r * k - 1 < r * k`, and
the ambient-size assumption ensures that its support exists. -/
theorem exists_clique_construction (hr : 0 < r) (hk : 0 < k)
    (hn : r * k - 1 ≤ n) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = (r * k - 1).choose r :=
  exists_fullLayer_construction (r * k - 1) hn
    (Nat.sub_lt (Nat.mul_pos hr hk) (by decide))

/-- The standard cover witness, in the `n - k + 1` notation. The explicit
hypothesis `k ≤ n` justifies rewriting `n - (k - 1)` with natural subtraction;
the more general `exists_meetingLayer_construction` avoids that rewriting. -/
theorem exists_cover_construction (hk : 0 < k) (hkn : k ≤ n) :
    ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      H.edgeSet.ncard = n.choose r - (n - k + 1).choose r := by
  have hsub : n - (k - 1) = n - k + 1 := by omega
  simpa only [hsub] using exists_meetingLayer_construction (r := r) (k - 1)
    ((Nat.sub_le k 1).trans hkn) (Nat.sub_lt hk (by decide))

end EMCBasics
