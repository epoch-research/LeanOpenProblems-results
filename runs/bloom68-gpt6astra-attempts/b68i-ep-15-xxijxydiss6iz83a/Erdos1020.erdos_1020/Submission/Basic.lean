import FormalConjecturesUtil

/-!
# Finite uniform families and the two standard matching-free constructions

All families in this file are sets of subsets of `Fin n`. A matching is a
subfamily `M` satisfying `M.PairwiseDisjoint id`, and its size is `M.ncard`.
The results include only elementary counting, matching-size bounds, and the
two standard constructions; no general extremal upper bound is asserted.

This file does not import `Submission.Spec` or define `Erdos1020.f`.
-/

namespace Erdos1020Aux

/-- The number of all `r`-element subsets of `Fin n`. -/
theorem uniform_count (n r : ℕ) :
    {e : Set (Fin n) | e.ncard = r}.ncard = n.choose r := by
  simpa using (Set.ncard_powerset_ncard (Set.finite_univ (α := Fin n)) r)

/-- Any `r`-uniform family is bounded by the family of all `r`-sets. -/
theorem uniform_bound {n r : ℕ} {E : Set (Set (Fin n))}
    (hu : ∀ e ∈ E, e.ncard = r) : E.ncard ≤ n.choose r := by
  rw [← uniform_count n r]
  exact Set.ncard_le_ncard (fun e he => hu e he)

/-- Pairwise disjointness has its usual intersection formulation. -/
theorem pairwise_iff {n : ℕ} (M : Set (Set (Fin n))) :
    M.PairwiseDisjoint id ↔
      ∀ e ∈ M, ∀ e' ∈ M, e ≠ e' → e ∩ e' = ∅ := by
  simp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, id_eq,
    Set.disjoint_iff_inter_eq_empty]

/-- Excluding an exact `k`-matching excludes every matching of size at least `k`. -/
theorem no_matching_iff {n k : ℕ} (E : Set (Set (Fin n))) :
    (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) ↔
      ∀ M ⊆ E, M.PairwiseDisjoint id → M.ncard < k := by
  constructor
  · intro h M hM hd
    by_contra hx
    have hle : k ≤ M.ncard := Nat.le_of_not_gt hx
    obtain ⟨T, hT, hc⟩ := Set.exists_subset_card_eq hle
    exact h ⟨T, hT.trans hM, hc, hd.subset hT⟩
  · rintro h ⟨M, hM, hc, hd⟩
    have hlt := h M hM hd
    omega

/-- The union of a disjoint `r`-uniform family has `r` times as many vertices
as the family has members. -/
theorem matching_union_ncard {n r : ℕ} {M : Set (Set (Fin n))}
    (hu : ∀ e ∈ M, e.ncard = r) (hd : M.PairwiseDisjoint id) :
    (⋃ e ∈ M, e).ncard = r * M.ncard := by
  calc
    _ = ∑ᶠ e ∈ M, e.ncard :=
      (Set.toFinite M).ncard_biUnion (fun e _ => Set.toFinite e) hd
    _ = ∑ᶠ e ∈ M, r := finsum_mem_congr rfl (fun e he => hu e he)
    _ = (Set.toFinite M).toFinset.card * r := by
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite M)]
      simp
    _ = r * M.ncard := by
      rw [Set.ncard_eq_toFinset_card M (Set.toFinite M), Nat.mul_comm]

/-- A matching supported on a vertex set `V` uses at most `V.ncard` vertices. -/
theorem matching_card_le_on {n r k : ℕ} {V : Set (Fin n)}
    {E M : Set (Set (Fin n))}
    (hV : ∀ e ∈ E, e ⊆ V) (hu : ∀ e ∈ E, e.ncard = r)
    (hME : M ⊆ E) (hc : M.ncard = k) (hd : M.PairwiseDisjoint id) :
    r * k ≤ V.ncard := by
  have hU : (⋃ e ∈ M, e) ⊆ V := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    exact hV e (hME he) hxe
  have hle := Set.ncard_le_ncard hU
  rw [matching_union_ncard (fun e he => hu e (hME he)) hd, hc] at hle
  exact hle

/-- In an `r`-uniform family on `Fin n`, a `k`-matching implies `r * k ≤ n`. -/
theorem matching_card_le {n r k : ℕ} {E M : Set (Set (Fin n))}
    (hu : ∀ e ∈ E, e.ncard = r) (hME : M ⊆ E)
    (hc : M.ncard = k) (hd : M.PairwiseDisjoint id) : r * k ≤ n := by
  simpa using matching_card_le_on (V := Set.univ)
    (fun e _ => Set.subset_univ e) hu hME hc hd

/-- There is a set of any prescribed number `m ≤ n` of vertices. -/
theorem exists_vertices_ncard {n m : ℕ} (hm : m ≤ n) :
    ∃ V : Set (Fin n), V.ncard = m := by
  have hm' : m ≤ (Set.univ : Set (Fin n)).ncard := by simpa using hm
  obtain ⟨V, _, hV⟩ := Set.exists_subset_card_eq hm'
  exact ⟨V, hV⟩

/- ## Complete uniform families on a chosen set of vertices -/

/-- All `r`-element subsets of the chosen vertex set `V`. -/
def completeFamily {n : ℕ} (V : Set (Fin n)) (r : ℕ) : Set (Set (Fin n)) :=
  {e | e ⊆ V ∧ e.ncard = r}

@[simp] theorem mem_completeFamily {n r : ℕ} {V e : Set (Fin n)} :
    e ∈ completeFamily V r ↔ e ⊆ V ∧ e.ncard = r := Iff.rfl

theorem completeFamily_uniform {n : ℕ} (V : Set (Fin n)) (r : ℕ) :
    ∀ e ∈ completeFamily V r, e.ncard = r := fun _ he => he.2

/-- The complete `r`-family on `V` has `V.ncard.choose r` members. -/
theorem completeFamily_ncard {n : ℕ} (V : Set (Fin n)) (r : ℕ) :
    (completeFamily V r).ncard = V.ncard.choose r :=
  Set.ncard_powerset_ncard (Set.toFinite V) r

theorem completeFamily_ncard_of_ncard_eq {n m r : ℕ} {V : Set (Fin n)}
    (hV : V.ncard = m) : (completeFamily V r).ncard = m.choose r := by
  rw [completeFamily_ncard, hV]

/-- If fewer than `r * k` vertices are available, the complete family has no
`k` pairwise disjoint members. -/
theorem completeFamily_no_matching {n r k : ℕ} {V : Set (Fin n)}
    (hV : V.ncard < r * k) :
    ¬ ∃ M ⊆ completeFamily V r, M.ncard = k ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  have hle := matching_card_le_on (fun _ he => he.1)
    (completeFamily_uniform V r) hM hc hd
  exact (not_le_of_gt hV) hle

/-- Choose `m ≤ n` vertices and form the complete `r`-family there. -/
theorem exists_completeFamily {n m r k : ℕ} (hm : m ≤ n) (hmk : m < r * k) :
    ∃ V : Set (Fin n), V.ncard = m ∧
      (∀ e ∈ completeFamily V r, e.ncard = r) ∧
      (completeFamily V r).ncard = m.choose r ∧
      (¬ ∃ M ⊆ completeFamily V r, M.ncard = k ∧ M.PairwiseDisjoint id) := by
  obtain ⟨V, hV⟩ := exists_vertices_ncard hm
  refine ⟨V, hV, completeFamily_uniform V r,
    completeFamily_ncard_of_ncard_eq hV, completeFamily_no_matching ?_⟩
  simpa [hV] using hmk

/- ## Uniform families meeting a fixed vertex set -/

/-- All `r`-element sets that meet the fixed set `S`. -/
def meetingFamily {n : ℕ} (S : Set (Fin n)) (r : ℕ) : Set (Set (Fin n)) :=
  {e | e.ncard = r ∧ (e ∩ S).Nonempty}

@[simp] theorem mem_meetingFamily {n r : ℕ} {S e : Set (Fin n)} :
    e ∈ meetingFamily S r ↔ e.ncard = r ∧ (e ∩ S).Nonempty := Iff.rfl

theorem meetingFamily_uniform {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    ∀ e ∈ meetingFamily S r, e.ncard = r := fun _ he => he.1

/-- Meeting `S` is equivalent to not lying entirely in its complement. -/
theorem meetingFamily_eq_sdiff {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    meetingFamily S r = {e : Set (Fin n) | e.ncard = r} \ completeFamily Sᶜ r := by
  classical
  ext e
  simp only [mem_meetingFamily, Set.mem_sdiff, Set.mem_ofPred_eq, mem_completeFamily]
  constructor
  · rintro ⟨he, x, hxe, hxS⟩
    refine ⟨he, ?_⟩
    rintro ⟨hc, _⟩
    exact (hc hxe) hxS
  · rintro ⟨he, hn⟩
    refine ⟨he, ?_⟩
    by_contra h
    apply hn
    refine ⟨?_, he⟩
    intro x hx hxS
    exact h ⟨x, hx, hxS⟩

/-- Count the meeting family by subtracting the complete family in the complement. -/
theorem meetingFamily_ncard {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    (meetingFamily S r).ncard = n.choose r - (n - S.ncard).choose r := by
  rw [meetingFamily_eq_sdiff,
    Set.ncard_sdiff (show completeFamily Sᶜ r ⊆ {e : Set (Fin n) | e.ncard = r}
      from fun _ he => he.2),
    uniform_count, completeFamily_ncard, Set.ncard_compl, Nat.card_fin]

theorem meetingFamily_ncard_of_ncard_eq {n s r : ℕ} {S : Set (Fin n)}
    (hS : S.ncard = s) :
    (meetingFamily S r).ncard = n.choose r - (n - s).choose r := by
  rw [meetingFamily_ncard, hS]

/-- A disjoint family whose every member meets `S` has at most `S.ncard` members.
Choosing a vertex in each intersection gives an injection into `S`. -/
theorem matching_card_le_of_meets {n : ℕ} {S : Set (Fin n)}
    {M : Set (Set (Fin n))} (hS : ∀ e ∈ M, (e ∩ S).Nonempty)
    (hd : M.PairwiseDisjoint id) : M.ncard ≤ S.ncard := by
  classical
  let f : M → S := fun e =>
    ⟨(hS e e.property).choose, (hS e e.property).choose_spec.2⟩
  have hf : Function.Injective f := by
    intro e e' heq
    apply Subtype.ext
    have hx : (f e : Fin n) = (f e' : Fin n) := congrArg Subtype.val heq
    apply hd.elim_set e.property e'.property (f e : Fin n)
    · exact (hS e e.property).choose_spec.1
    · rw [hx]
      exact (hS e' e'.property).choose_spec.1
  exact Nat.card_le_card_of_injective f hf

/-- Every matching in the meeting family has at most `S.ncard` members. -/
theorem meetingFamily_matching_card_le {n r : ℕ} {S : Set (Fin n)}
    {M : Set (Set (Fin n))} (hM : M ⊆ meetingFamily S r)
    (hd : M.PairwiseDisjoint id) : M.ncard ≤ S.ncard :=
  matching_card_le_of_meets (fun _ he => (hM he).2) hd

/-- The family meeting `S` has no matching of size `S.ncard + 1`. -/
theorem meetingFamily_no_matching {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    ¬ ∃ M ⊆ meetingFamily S r, M.ncard = S.ncard + 1 ∧ M.PairwiseDisjoint id := by
  rintro ⟨M, hM, hc, hd⟩
  have hle := meetingFamily_matching_card_le hM hd
  omega

/-- Choose `s ≤ n` vertices and take all `r`-sets meeting them. -/
theorem exists_meetingFamily {n s : ℕ} (r : ℕ) (hs : s ≤ n) :
    ∃ S : Set (Fin n), S.ncard = s ∧
      (∀ e ∈ meetingFamily S r, e.ncard = r) ∧
      (meetingFamily S r).ncard = n.choose r - (n - s).choose r ∧
      (¬ ∃ M ⊆ meetingFamily S r, M.ncard = s + 1 ∧ M.PairwiseDisjoint id) := by
  obtain ⟨S, hS⟩ := exists_vertices_ncard hs
  refine ⟨S, hS, meetingFamily_uniform S r, meetingFamily_ncard_of_ncard_eq hS, ?_⟩
  simpa [hS] using meetingFamily_no_matching S r

/- ## Attainable cardinalities (without defining an extremal function) -/

/-- Cardinalities of `r`-uniform families on `Fin n` having no `k`-matching. -/
def attainableCounts (n r k : ℕ) : Set ℕ :=
  {m | ∃ E : Set (Set (Fin n)), (∀ e ∈ E, e.ncard = r) ∧
    (¬ ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id) ∧ E.ncard = m}

/-- The family formulation is exactly equivalent to the full-vertex-set
hypergraph formulation. -/
theorem mem_attainableCounts_iff_hypergraph (n r k m : ℕ) :
    m ∈ attainableCounts n r k ↔
      ∃ H : Hypergraph (Fin n), H.vertexSet = Set.univ ∧
        (∀ e ∈ H.edgeSet, e.ncard = r) ∧
        (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
        H.edgeSet.ncard = m := by
  constructor
  · rintro ⟨E, hu, hm, hc⟩
    let H : Hypergraph (Fin n) :=
      { vertexSet := Set.univ
        edgeSet := E
        subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
    exact ⟨H, rfl, hu, hm, hc⟩
  · rintro ⟨H, _, hu, hm, hc⟩
    exact ⟨H.edgeSet, hu, hm, hc⟩

theorem attainableCounts_bddAbove (n r k : ℕ) :
    BddAbove (attainableCounts n r k) := by
  refine ⟨n.choose r, ?_⟩
  rintro m ⟨E, hu, _, hc⟩
  rw [← hc]
  exact uniform_bound hu

/-- The empty family is admissible whenever a forbidden matching has positive size. -/
theorem zero_mem_attainableCounts (n r k : ℕ) (hk : 0 < k) :
    0 ∈ attainableCounts n r k := by
  refine ⟨∅, ?_, ?_, Set.ncard_empty _⟩
  · simp
  · rintro ⟨M, hM, hc, _⟩
    have hMe : M = ∅ := Set.subset_empty_iff.mp hM
    subst M
    simp only [Set.ncard_empty] at hc
    omega

/-- The supremum of attainable counts is attained for positive `k`. -/
theorem attainableCounts_sSup_mem (n r k : ℕ) (hk : 0 < k) :
    sSup (attainableCounts n r k) ∈ attainableCounts n r k :=
  Nat.sSup_mem ⟨0, zero_mem_attainableCounts n r k hk⟩
    (attainableCounts_bddAbove n r k)

theorem sSup_attainableCounts_le_choose (n r k : ℕ) :
    sSup (attainableCounts n r k) ≤ n.choose r := by
  apply csSup_le'
  rintro m ⟨E, hu, _, hc⟩
  rw [← hc]
  exact uniform_bound hu

/-- The complete-family cardinality is attainable when `m ≤ n` and `m < r * k`. -/
theorem choose_mem_attainableCounts {n m r k : ℕ} (hm : m ≤ n) (hmk : m < r * k) :
    m.choose r ∈ attainableCounts n r k := by
  obtain ⟨V, _, hu, hc, hM⟩ := exists_completeFamily hm hmk
  exact ⟨completeFamily V r, hu, hM, hc⟩

/-- The meeting-family cardinality is attainable with forbidden matching size `s + 1`. -/
theorem choose_sub_choose_mem_attainableCounts {n s : ℕ} (r : ℕ) (hs : s ≤ n) :
    n.choose r - (n - s).choose r ∈ attainableCounts n r (s + 1) := by
  obtain ⟨S, _, hu, hc, hM⟩ := exists_meetingFamily r hs
  exact ⟨meetingFamily S r, hu, hM, hc⟩

end Erdos1020Aux
